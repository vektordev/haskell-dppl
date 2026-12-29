-- | The bounds of a cumulative query that a recovered variable meets by
-- construction, and the samples that leave them out.
--
-- Forward chaining inverts a binding's body step by step along the path from
-- its result to the variable's occurrence: through the field constructors to
-- one slot, then through the operations that compute this slot from the
-- variable. So the body, at the recovered value, has exactly the observed value
-- in that slot. Recomputed in floats it may come out a rounding error above it,
-- and an exact @<=@ then made the whole CDF 0 (task
-- cdf-body-factor-rounding-zeroes-the-cdf). Such a slot is met: whatever infers
-- the rest of the body is asked at a sample with a wildcard there, which bounds
-- nothing. A binding inside the body inverts the sample as observed, and passes
-- the waiver on to its own argument, whose value the slot is part of.
module SPLL.IRCompiler.MetBounds (
  SlotStep,
  SlotPath,
  WitnessOrigin,
  witnessOrigin,
  metSlots,
  waivedBelow,
  waivedInWitness,
  waiveBounds,
  projectSlot,
  setSlot,
  slotType,
  fieldDerivPaths
) where

import SPLL.IntermediateRepresentation
import SPLL.Lang.Types
import SPLL.Typing.RType
import SPLL.Typing.ForwardChaining (FieldDerivs(..), constructorSpine)
import Data.List (elemIndex, isPrefixOf, nub, stripPrefix)
import Data.Maybe (fromMaybe, listToMaybe, mapMaybe)
import qualified Data.Map.Strict as Map

-- | One projection on the way to a slot: of a built-in constructor, or a field
-- of a user ADT's.
data SlotStep = Project Accessor | ReadField String deriving (Eq, Show)

type SlotPath = [SlotStep]

-- | Where a value a point inverse computes comes from in the observation.
data WitnessOrigin
  = NotObserved
  | SlotItself SlotPath
    -- ^ The slot at this path, as observed.
  | ComputedFrom SlotPath
    -- ^ Computed from the slot at this path, and from no other one.
  | Built String [WitnessOrigin]
    -- ^ A construction, by its tag or constructor name ('constructions').
  | OriginUnknown
    -- ^ Read off several slots.
  deriving (Eq)

-- | Every constructor with fields: its name, the steps to them, and how to
-- build it.
constructions :: [ADTDecl] -> [(String, ([SlotStep], [IRExpr] -> IRExpr))]
constructions adtsDecls =
  [ (show t, (map Project as, IRConstruct t))
  | (t, as) <- [(TgTuple, [AcFst, AcSnd]), (TgCons, [AcHead, AcTail]), (TgLeft, [AcFromLeft]), (TgRight, [AcFromRight])] ]
  ++ [ (c, (map (ReadField . fst) fs, foldl IRApply (IRVar c))) | d <- adtsDecls, (c, fs) <- constructors d ]

-- | The constructor a step reads a field of, and which one. 'Nothing' for a
-- field name several constructors share.
ownerOf :: [ADTDecl] -> SlotStep -> Maybe (String, Int)
ownerOf adtsDecls st = case [ (c, i) | (c, (steps, _)) <- constructions adtsDecls, Just i <- [elemIndex st steps] ] of
  [o] -> Just o
  _ -> Nothing

-- | An expression as one step from another.
stepOf :: [ADTDecl] -> IRExpr -> Maybe (SlotStep, IRExpr)
stepOf adtsDecls e = case e of
  IRDestruct a x | Just _ <- ownerOf adtsDecls (Project a) -> Just (Project a, x)
  IRApply (IRVar f) x | Just _ <- ownerOf adtsDecls (ReadField f) -> Just (ReadField f, x)
  _ -> Nothing

project :: SlotStep -> IRExpr -> IRExpr
project (Project a) = IRDestruct a
project (ReadField f) = IRApply (IRVar f)

projectSlot :: SlotPath -> IRExpr -> IRExpr
projectSlot path e = foldl (flip project) e path

-- | The recovered fields of a value, by path, each with its derivative.
fieldDerivPaths :: [ADTDecl] -> FieldDerivs -> [(SlotPath, IRExpr)]
fieldDerivPaths adtsDecls ds = case ds of
  Unrecovered -> []
  DerivOf d -> [([], d)]
  DerivFields c fs -> [ (st : r, d) | (st, f) <- zip (maybe [] fst (lookup c (constructions adtsDecls))) fs, (r, d) <- fieldDerivPaths adtsDecls f ]

-- | The origin of a point inverse's value, whose free variable @seed@ is the
-- observation.
witnessOrigin :: [ADTDecl] -> String -> IRExpr -> WitnessOrigin
witnessOrigin adtsDecls seed = origin (Map.singleton seed (SlotItself []))
  where
    origin env e = case e of
      IRConst _ -> NotObserved
      IRVar n -> Map.findWithDefault NotObserved n env
      IRLetIn n v b -> origin (Map.insert n (origin env v) env) b
      IRLambda n b -> origin (Map.insert n NotObserved env) b
      IRConstruct t fs -> Built (show t) (map (origin env) fs)
      IRIf _ a b -> ifValue (origin env a) (origin env b)
      _ | Just (st, x) <- stepOf adtsDecls e -> case origin env x of
            SlotItself p -> SlotItself (p ++ [st])
            Built c os | Just (c', i) <- ownerOf adtsDecls st, c == c' -> os !! i
            NotObserved -> NotObserved
            _ -> OriginUnknown
        | Just (c, fs) <- constructorSpine e -> Built c (map (origin env) fs)
        | otherwise -> case nub (concatMap (slots . origin env) (getIRSubExprs e)) of
            [] -> NotObserved
            [Just p] -> ComputedFrom p
            _ -> OriginUnknown
    slots o = case o of
      NotObserved -> []
      SlotItself p -> [Just p]
      ComputedFrom p -> [Just p]
      Built _ os -> concatMap slots os
      OriginUnknown -> [Nothing]
    -- The value of an @if@: a hole's arm says nothing.
    ifValue a b
      | a == b = a
      | otherwise = case (a, b) of
          (NotObserved, _) -> b
          (_, NotObserved) -> a
          (Built c as, Built d bs) | c == d -> Built c (zipWith ifValue as bs)
          _ | [Just p] <- nub (slots a ++ slots b) -> ComputedFrom p
            | otherwise -> OriginUnknown

-- | The slots of a result of this type that the body meets at a witness of this
-- origin: the Float ones it was computed from by arithmetic. A slot handed on
-- as observed is not listed, its comparison being exact, as an Int slot's is.
-- Neither is one whose value was computed together with another slot's, where
-- only one of the two was inverted.
metSlots :: [ADTDecl] -> RType -> WitnessOrigin -> [SlotPath]
metSlots adtsDecls rt = nub . filter (isFloat rt) . computed
  where
    computed o = case o of
      ComputedFrom p -> [p]
      Built _ os -> concatMap computed os
      _ -> []
    isFloat t path = slotType adtsDecls t path == Just TFloat

-- | The type of the slot at this path of a value of a type.
slotType :: [ADTDecl] -> RType -> SlotPath -> Maybe RType
slotType adtsDecls t path = case (t, path) of
  (_, []) -> Just t
  (Tuple a _, Project AcFst : r) -> slotType adtsDecls a r
  (Tuple _ b, Project AcSnd : r) -> slotType adtsDecls b r
  (ListOf a, Project AcHead : r) -> slotType adtsDecls a r
  (ListOf _, Project AcTail : r) -> slotType adtsDecls t r
  (TEither a _, Project AcFromLeft : r) -> slotType adtsDecls a r
  (TEither _ b, Project AcFromRight : r) -> slotType adtsDecls b r
  (TADT d, ReadField f : r) -> listToMaybe
    [ ft' | decl <- adtsDecls, dataName decl == d, (_, fs) <- constructors decl, (f', ft) <- fs, f == f', Just ft' <- [slotType adtsDecls ft r] ]
  _ -> Nothing

-- | The waived slots of a sample, given those of the variables it may project.
waivedBelow :: [ADTDecl] -> [(Varname, [SlotPath])] -> IRExpr -> [SlotPath]
waivedBelow adtsDecls waived = go []
  where
    go path e = case e of
      IRVar n -> mapMaybe (relativeTo path) (fromMaybe [] (lookup n waived))
      _ | Just (st, x) <- stepOf adtsDecls e -> go (st : path) x
        | otherwise -> []

-- | A waived slot as seen from the value at a path: a part of it, or all of it.
relativeTo :: SlotPath -> SlotPath -> Maybe SlotPath
relativeTo path slot
  | slot `isPrefixOf` path = Just []
  | otherwise = stripPrefix path slot

-- | The parts of a witness that come from waived slots of the observation. Its
-- variable has exactly that value there, so they are met for its argument too.
waivedInWitness :: [ADTDecl] -> [SlotPath] -> WitnessOrigin -> [SlotPath]
waivedInWitness adtsDecls waived = go
  where
    go o = case o of
      SlotItself p -> mapMaybe (relativeTo p) waived
      ComputedFrom p -> [ [] | any (`isPrefixOf` p) waived ]
      Built c os | Just (steps, _) <- lookup c (constructions adtsDecls) -> [ st : r | (st, f) <- zip steps os, r <- go f ]
      _ -> []

-- | A sample with a wildcard in the slots at these paths. Read only where the
-- sample has the constructors on them, as it does inside the inverse's domain.
waiveBounds :: [ADTDecl] -> [SlotPath] -> IRExpr -> IRExpr
waiveBounds adtsDecls = setSlots adtsDecls (IRConst VAny)

-- | A sample with another value in one slot, read as in 'waiveBounds'.
setSlot :: [ADTDecl] -> SlotPath -> IRExpr -> IRExpr -> IRExpr
setSlot adtsDecls path v = setSlots adtsDecls v [path]

setSlots :: [ADTDecl] -> IRExpr -> [SlotPath] -> IRExpr -> IRExpr
setSlots adtsDecls v paths s
  | [] `elem` paths = v
  | (st : _) : _ <- paths
  , Just (c, _) <- ownerOf adtsDecls st
  , Just (steps, build) <- lookup c (constructions adtsDecls) =
      IRIf (IRUnaryOp OpIsAny s) s
        (build [ setSlots adtsDecls v [ r | st' : r <- paths, st' == f ] (project f s) | f <- steps ])
  | otherwise = s

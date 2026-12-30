{-# LANGUAGE PatternSynonyms, ViewPatterns #-}
-- | The worlds algebra and set-witness inversion: one 'World' type for both
-- witness engines and its measure ('measureWorlds'), guarded witness sets and
-- their intersection, and inverting a body into worlds ('invertToWorlds').
module SPLL.IRCompiler.Worlds (
  WBound(..),
  WFactor(..),
  World(..),
  Constraint(..),
  PLeafCon(..),
  PlanRaws,
  LeafReader,
  plcBase,
  leafCons,
  leafPairs,
  planRawRead,
  planRawReadAt,
  tolerateAny,
  intInRange,
  planReader,
  closedFormWorld,
  measureWorlds,
  planWorldMass,
  boundGuards,
  maxWBound,
  minWBound,
  subtreeHasOcc,
  setWitnessApply,
  planFactorExternals
) where

import SPLL.CompilerConfig
import SPLL.IntermediateRepresentation
import SPLL.IRUtil
import SPLL.Lang.Lang
import SPLL.Lang.Types
import SPLL.ReservedNames (normalName, uniformName)
import SPLL.Typing.RType
import PredefinedFunctions
import SPLL.Typing.PType
import Data.Maybe
import Data.List (find, inits, tails, nub)
import Data.Containers.ListUtils (nubOrd)
import Data.Functor ((<&>))
import SPLL.Typing.ForwardChaining
import SPLL.Typing.WitnessFold
import SPLL.Semiring
import Control.Monad (foldM, forM)
import qualified Data.Map.Strict as Map
import SPLL.IRCompiler.Monad
import SPLL.IRCompiler.Binding
import SPLL.IRCompiler.Gaussian

-- ===== Set-valued witnesses (design set-valued-witnesses) =====
--
-- When the bound variable of a probabilistic let cannot be point-recovered from
-- the observation ('toInvExprMaybe' = Nothing), the observation may still carve
-- out a measurable SET of its values: a comparison observed True confines it to
-- an interval, an if-then-else case-splits on its condition, and multiple
-- occurrences intersect their constraints. A "world" is a guarded constraint
-- set; p(sample) = sum over worlds of (product of guards) * mu_v(set), where a
-- point set is measured by v's density (with change-of-variables factor) and an
-- interval by a CDF difference (mass needs no change-of-variables correction).

data WBound = WNegInf | WPosInf | WFinite IRExpr
  deriving Eq

-- | A constraint set over the bound variable's (scalar) domain.
data WSet = WPoint IRExpr IRExpr     -- witness value, |d inverse / d observation|
          | WInterval WBound WBound
          | WFull
          | WEmpty
          -- | Runtime choice of constraint set: the Bool-valued IR condition
          -- picks the first set, else the second. Needed because whether a
          -- constraint is a point or an interval can depend on the query
          -- SAMPLE rather than on the program -- a marginal wildcard sitting
          -- in a constructor slot (@p(Right ANY)@) leaves the tag pinned but
          -- the payload unconstrained, which is an interval where a concrete
          -- payload would have been a point. Unlike the ANY that N6's
          -- 'irRuntimeContainsAny' handles (injected at compile time by a
          -- lossy inverse, hence syntactically visible in the witness
          -- template), this one has no static trace at all, so it cannot be
          -- resolved into a single 'WSet' at compile time.
          | WChoice IRExpr WSet WSet
          -- | A set with one point removed: every value of the first set
          -- other than the given one. What the False polarity of an @==@ (or
          -- of an ADT constructor test) says about its operand. It used to
          -- travel as a 'WPoint' holding the 'VAnyExcept' sentinel -- a point
          -- that was really a set -- and every consumer that treats a point's
          -- value as a value (a second comparison's membership guards, a
          -- point-point intersection's 'OpEq') applied raw arithmetic to the
          -- sentinel and crashed (task
          -- sampling-matches-pdf-continuous-equality-density). The excepted
          -- point may itself carry nested 'VAny' fields (a constructor test's
          -- @Foo ANY@): it then removes that whole constructor's values.
          --
          -- Measured as the set's measure minus the point's in the semiring's
          -- sense ('mixSubP'): a continuous point is a density and a mass
          -- minus a density is the mass, so removing one point from a
          -- continuous set leaves its measure unchanged; a discrete point's
          -- mass is subtracted. See 'measureSet'.
          | WExcept WSet IRExpr
  deriving Eq

-- | Mirrors an inverse-witness expression's structure to build a runtime Bool
-- expression that evaluates to True iff the value that expression produces
-- (under the SAME runtime branching) contains a placeholder VAny introduced by
-- a lossy inverse reconstruction -- e.g. isLeft's inverse (always: @if tag then
-- Left VAny else Right VAny@), the Nothing arm of fromLeft's total inverse
-- (@if isRight m then Left (fromRight m) else Right VAny@, only ANY-tainted on
-- one branch), or a tuple projection's inverse (fst's: @IRConstruct TgTuple [b, VAny]@, tainted
-- only in the second slot). A single static "is this any-tainted" flag can't
-- capture either of the latter two -- one depends on which branch is taken,
-- the other differs per field of a composite value -- so this produces a
-- same-shaped runtime expression instead of a compile-time Bool, queried fresh
-- per (sub)value by 'mergeWitnessValue' rather than computed once for a whole
-- witness. Recognises the specific shapes this module's inverse FDecls build
-- (IRConst/IRIf/IRConstruct TgLeft or TgRight/IRLetIn); anything else falls back to a
-- shallow runtime OpIsAny check on the whole subexpression (safe: OpIsAny only
-- misses ANY nested below the top level, under-approximating "any-tainted",
-- which only affects which side 'mergeWitnessValue' prefers -- its OpEq guard
-- independently catches a genuine structural mismatch either way).
irRuntimeContainsAny :: IRExpr -> IRExpr
irRuntimeContainsAny (IRConst v) = if valueContainsAny v then constTrueIR else IRConst (VBool False)
irRuntimeContainsAny (IRIf c t e) = IRIf c (irRuntimeContainsAny t) (irRuntimeContainsAny e)
irRuntimeContainsAny (IRConstruct TgLeft [a]) = irRuntimeContainsAny a
irRuntimeContainsAny (IRConstruct TgRight [a]) = irRuntimeContainsAny a
irRuntimeContainsAny (IRLetIn n v b) = IRLetIn n v (irRuntimeContainsAny b)
irRuntimeContainsAny e = IRUnaryOp OpIsAny e

-- | A world: a guarded conjunction of constraints, times independent factors.
-- p(sample) is the sum over a partition of the observation into worlds of
-- (guards hold) * (measure of the constraints) * (product of the factors);
-- 'measureWorlds' is the one measure. Both inversion engines build worlds:
--
-- * the set-valued witness engine ('invertToWorlds') constrains the bound
--   scalar draw, one 'OnDraw' set per world ('DrawWorld');
-- * plan-guided enumeration ('SPLL.IRCompiler.Plan') constrains leaf regions
--   of a neural network's partition plan ('OnLeaf') and pairs of its
--   continuous leaves ('Pair').
--
-- Guards are Bool-valued IR over the sample and deterministic scope; a world
-- contributes only when all guards hold. The factors are independent
-- probability results multiplied into the world's measure ('prodP': dims
-- and branch counts add) -- each one the residue of a subtree that
-- 'transportDirect' inverted through a field constructor, compiled with the
-- bound variable fixed at its witness (see 'residueFactor'), an x-free
-- subtree drawing fresh randomness (see 'worldFactorFree'), a plan-free
-- subtree of a plan body, or a value group's collapsed mass ('WMass'). They
-- are evaluated under the world's guards, never before them.
--
-- 'wBaked' and 'wClash' are the plan engine's bookkeeping, empty and False on
-- every set-witness world. 'wBaked' (task plan-flat-sum-over-product-exponential)
-- lists the leaf regions (by base offset) whose mass a value group has folded
-- into a 'WMass': they are no longer visible as constraints, so the world must
-- never meet another constraint on them -- that would count their mass twice.
-- 'wClash' records that it did ('intersectPlanW', 'addSpecCons'); a clashing
-- world's mass is wrong, and 'planWitnessApply' then redoes the traversal
-- without grouping.
data World = World { wGuards :: [IRExpr], wCons :: [Constraint], wFactors :: [WFactor], wBaked :: [Int], wClash :: Bool }

-- | One constraint of a world. 'OnDraw': the bound draw lies in a set (the
-- set-witness engine; measured by the reader's 'lrDraw'). 'OnLeaf': a plan
-- leaf region is constrained ('PLeafCon', keyed by its base offset). 'Pair'
-- @a b@: the continuous leaf at @a@ exceeds the one at @b@, measured in closed
-- form via the difference Gaussian. The plan leaf constraints are read off the
-- raw logit vectors ('lrRaws').
data Constraint = OnDraw WSet
                | OnLeaf PLeafCon
                | Pair Int Int

-- | A set-witness world: guards, the one constraint on the bound draw, and
-- factors. The view is total on set-witness worlds, which hold exactly one
-- 'OnDraw' ('intersectW' keeps it one); a plan constraint there is an
-- invariant violation.
pattern DrawWorld :: [IRExpr] -> WSet -> [WFactor] -> World
pattern DrawWorld gs s fs <- (drawView -> (gs, s, fs))
  where DrawWorld gs s fs = World gs [OnDraw s] fs [] False
{-# COMPLETE DrawWorld #-}

drawView :: World -> ([IRExpr], WSet, [WFactor])
drawView w = case wCons w of
  [OnDraw s] -> (wGuards w, s, wFactors w)
  -- Invariant, not a refusal: set-witness worlds are built by 'DrawWorld'.
  _ -> error "drawView: a set-witness world holds exactly one constraint on the draw"

-- | A world's plan leaf constraints, in order.
leafCons :: World -> [PLeafCon]
leafCons w = [ c | OnLeaf c <- wCons w ]

-- | A world's pairwise couplings of continuous plan leaves, in order.
leafPairs :: World -> [(Int, Int)]
leafPairs w = [ (a, b) | Pair a b <- wCons w ]

-- | Constraint on one leaf REGION of the plan, identified by the flat offset
-- of its first logit (regions are always constrained as a whole, so the base
-- offset is a unique key). 'PLeafCon' constrains a discrete region (a
-- Discretes region or an ADT constructor-flag region): allowed slots are
-- (relative index, guard) pairs; a slot contributes its logit's mass only
-- when its Bool-valued guard holds, and an empty slot list is an
-- unsatisfiable constraint (the world measures 0). Milestone 3 adds
-- constraints on Continuous leaves (mu = vec[base], sigma = vec[base+1]):
-- 'PLeafIvl' confines the leaf to an interval, measured as a Gaussian CDF
-- difference (mass, dim 0); 'PLeafPt' pins it to a point, measured as the
-- leaf's density times the |change-of-variables| factor (dim 1), under
-- membership guards accumulated from intersected intervals.
--
-- 'PLeafEq' (task per-value-neural-equality-unrolled-sum) is a 'PLeafCon' in
-- disguise: a discrete region over the contiguous Int domain @[lo .. hi]@
-- (slot @i@ holding value @lo + i@) constrained to equal (@True@) or differ
-- from (@False@) the run-time value @x@, a variable or an accessor chain over
-- one. Its last field is that same constraint spelled as per-slot guards,
-- which is what it becomes the moment it meets another constraint on its
-- region ('expandLeafEq'). Left alone it is measured as one indexed read
-- @raw[x - lo]@ under a range guard (or that read's complement) instead of a
-- V-term guarded sum: the difference between O(1) and O(V) per evaluation,
-- and O(V) against O(V^2) for a per-value query over the domain.
data PLeafCon = PLeafCon Int [(Int, IRExpr)]
              | PLeafIvl Int WBound WBound
              | PLeafPt  Int IRExpr IRExpr [IRExpr]
              | PLeafEq  Int Int Int IRExpr Bool [(Int, IRExpr)]

plcBase :: PLeafCon -> Int
plcBase (PLeafCon b _)    = b
plcBase (PLeafIvl b _ _)  = b
plcBase (PLeafPt b _ _ _) = b
plcBase (PLeafEq b _ _ _ _ _) = b


-- | The raw logit vectors a traversal reads, as (first flat offset, variable)
-- per neural read, ascending. Plan leaves are keyed by a flat offset
-- ('plcBase'), so several independent reads share one offset space by giving
-- each its own disjoint range; their joint is then the product of their
-- leaves' masses, which is exactly what a world's product already computes.
-- A single read is @[(0, nn_raw)]@, and reads exactly what it always did.
type PlanRaws = [(Int, String)]

-- | The logit at flat offset @k@: slot @k - start@ of the read whose range
-- holds it.
planRawRead :: PlanRaws -> Int -> IRExpr
planRawRead raws k = case [ r | r@(start, _) <- raws, start <= k ] of
  -- Invariant, not a refusal (task static-refusals-become-absent-variants): every plan offset lies in some opened read's range.
  [] -> error ("planRawRead: offset " ++ show k ++ " precedes every neural read's range " ++ show raws)
  rs -> let (start, v) = last rs in IRBuiltin BListIndex [IRVar v, IRConst (VInt (k - start))]

-- | The logit for the Int value @x@ of a region starting at flat offset
-- @base@ whose slot 0 holds the value @lo@: 'planRawRead' with a run-time
-- index, @raw[x - lo]@ within the region.
planRawReadAt :: PlanRaws -> Int -> Int -> IRExpr -> IRExpr
planRawReadAt raws base lo x = case [ r | r@(start, _) <- raws, start <= base ] of
  -- Invariant, as in 'planRawRead'.
  [] -> error ("planRawReadAt: offset " ++ show base ++ " precedes every neural read's range " ++ show raws)
  rs -> let (start, v) = last rs
            off = base - start - lo
        in IRBuiltin BListIndex [IRVar v, if off == 0 then x else IROp OpPlus x (IRConst (VInt off))]

-- | Bool IR: does the Int @x@ lie in @[lo .. hi]@?
intInRange :: Int -> Int -> IRExpr -> IRExpr
intInRange lo hi x = IROp OpAnd (IROp OpLessThan (IRConst (VInt (lo - 1))) x)
                              (IROp OpLessThan x (IRConst (VInt (hi + 1))))


-- | A world factor: a result, plus bindings its fields read. A residue
-- factor's block and an x-free factor's are each a whole sub-inference (the
-- latter often itself a set-witness world sum), so each is bound ONCE and its
-- fields project that variable ('unpackResult'): folding it into each of the
-- four fields copied it four times per nesting level, which made a nested
-- fresh draw's unoptimized IR grow 4^depth (23MB for a two-level fuzz program)
-- and its optimized compile 6x slower. 'measureWorlds' emits the bindings
-- under the world's guards.
--
-- A factor carried by several worlds ('intersectW', 'intersectPlanW',
-- 'planAddFactor') is still emitted once per world: binding it once above the
-- worlds would evaluate it outside their guards. What keeps the set-witness
-- engine's world list from doubling per nested @if@ is 'groupWorlds', which
-- merges same-set worlds into one carrying the mixture of their factors.
--
-- 'WMass' is the other kind of factor: a pre-measured dim-0 mass, already in
-- the ambient semiring, multiplied into the world's constraint mass with no
-- bookkeeping of its own (no dimension, no branch count, never impossible by
-- itself). It is what the plan engine's value grouping collapses a group of
-- same-value worlds into (see 'planGroupValues'); the set-witness engine
-- builds none.
data WFactor = WFactor (Open PResult)
             | WMass IRExpr

addGuard :: IRExpr -> World -> World
addGuard g w = w { wGuards = g : wGuards w }

intersectW :: CompilerMetadata -> World -> World -> World
intersectW meta (DrawWorld g1 s1 f1) (DrawWorld g2 s2 f2) =
  let ds = adtDecls meta
      (g3, s3) = fromMaybe (intersectSet ds s1 s2) (if openParts meta then intersectOpen ds s1 s2 else Nothing)
  in DrawWorld (g1 ++ g2 ++ g3) s3 (f1 ++ f2)

-- | Every world of one list met with every world of another.
meetWorlds :: CompilerMetadata -> [World] -> [World] -> [World]
meetWorlds meta as bs
  | openParts meta, any picks as, any picks bs = meet (concatMap apart as) (concatMap apart bs)
  | otherwise = meet as bs
  where
    meet xs ys = [ intersectW meta x y | x <- xs, y <- ys ]
    picks (DrawWorld _ s _) = isJust (casesOf s)
    apart w@(DrawWorld gs s fs) = case casesOf s of
      Just (whenOpen, c, a, b) -> [ DrawWorld (gs ++ [pickIR whenOpen constTrueIR c]) a fs
                                  , DrawWorld (gs ++ [pickIR whenOpen constTrueIR (notIR c)]) b fs ]
      Nothing -> [w]
    -- The set of a read that answers a @Maybe@, @px o@: everything where the
    -- answer is open, one constructor where it is a @Just@ and the others where
    -- it is @Nothing@. Everything is that constructor and the others, so it is a
    -- world for either. The worlds of k reads are then those that agree on the
    -- constructor, and not 3^k choices (task total-reads-compile-time).
    casesOf s = case s of
      WChoice whenOpen WFull (WChoice c a b)
        | Just a' <- opened whenOpen a, Just b' <- opened whenOpen b
        , exhausts (adtDecls meta) (patterns a ++ patterns b) || excepted a b || excepted b a -> Just (whenOpen, c, a', b')
      _ -> Nothing
    opened whenOpen s = case s of
      WPoint _ _ | Just (OpenPoint _ p c) <- openPoint s, Just (_, _, fs) <- constructionIR p, all (isNothing . constructionIR) fs ->
        -- Open, a construction whose fields are holes or read whole is any value of
        -- that constructor; one without fields is itself.
        Just (WPoint (if null fs then p else openedWhen whenOpen p) (pickIR whenOpen const1 c))
      WExcept WFull _ -> Just s
      _ -> Nothing
    pattern' s = case s of
      WPoint p _ | Just (build, _, fs) <- constructionIR (spreadBindings (exposeConstructIR p)) -> Just (build (map (const (IRConst VAny)) fs))
      _ -> Nothing
    patterns = maybeToList . pattern'
    excepted a b = case b of
      WExcept WFull q | Just p <- pattern' a -> covers p q && covers q p
      _ -> False

-- | A point that says nothing where a condition holds: the condition, the
-- point with a hole in every part there, and its change of variables. A read
-- of a slot the query may leave open witnesses one.
data OpenPoint = OpenPoint IRExpr IRExpr IRExpr

openPoint :: WSet -> Maybe OpenPoint
openPoint s = case s of
  WFull -> Just (OpenPoint constTrueIR (IRConst VAny) const1)
  WPoint p c | isAnyIR p' == constTrueIR -> openPoint WFull
             | knownThrough p' -> Just (OpenPoint constFalseIR p' c)
    where p' = spreadBindings (exposeConstructIR p)
  WChoice c WFull a -> do
    OpenPoint c' p cov <- openPoint a
    Just (OpenPoint (pickIR c constTrueIR c') (openedWhen c p) (pickIR c const1 cov))
  _ -> Nothing

-- | Whether a point is open only where it says so: constructions down to holes
-- and to parts that are read whole or not at all. A part picked by an @if@
-- between constructions knows different fields in either arm, and what it leaves
-- open is not seen from outside.
knownThrough :: IRExpr -> Bool
knownThrough p = case constructionIR p of
  Just (_, _, fs) -> all knownThrough fs
  _ -> p `elem` [IRConst VAny, IRConst (VList AnyList)] || part p
  where
    part e = case e of
      IRIf c a b -> plain c && part a && part b
      _ -> e == IRConst VAny || e == IRConst (VList AnyList) || plain e
    plain e = isNothing (constructionIR e) && not (letIn e) && all plain (getIRSubExprs e) && not (constHole e)
    letIn e = case e of { IRLetIn {} -> True; _ -> False }
    constHole e = case e of { IRConst v -> valueContainsAny v; _ -> False }

-- | The bindings a construction is made under, around the parts that read them.
spreadBindings :: IRExpr -> IRExpr
spreadBindings e = case splitPrefix e of
  ([], _) -> e
  (binds, core) -> go core
    where
      go x = case constructionIR x of
        Just (build, _, fs) -> build (map go fs)
        _ -> foldr bind x binds
      bind (n, v) x | not (freeInIR n x) = x
                    | readDirect v = substIRVar n v x
                    | otherwise = IRLetIn n v x
      readDirect v = case v of { IRVar _ -> True; IRConst _ -> True; IRDestruct _ x -> readDirect x; _ -> False }

closedPoint :: OpenPoint -> WSet
closedPoint (OpenPoint c p cov) = pickSet c WFull (WPoint p cov)

-- | A value with its parts open where a condition holds. What is open there by
-- itself, @s.a@ where @s.a@ is, stays as it is.
openedWhen :: IRExpr -> IRExpr -> IRExpr
openedWhen c p = openedTo (IRConst VAny) c p

openedTo :: IRExpr -> IRExpr -> IRExpr -> IRExpr
openedTo hole c p = case constructionIR p of
  _ | p == hole || c == constFalseIR -> p
  Just (build, t, [h, r]) | t == show TgCons -> build [openedWhen c h, openedTo (IRConst (VList AnyList)) c r]
  Just (build, _, fs@(_ : _)) -> build (map (openedWhen c) fs)
  _ | c == IRUnaryOp OpIsAny p -> p
    | otherwise -> pickIR c hole p

-- | Two points that may be open, met as one that may ('openParts'). Met side by
-- side ('distributeChoice'), k reads of a value left 2^k points, one for every
-- choice of the reads that are open; here every part is known where either
-- point knows it, and the reads' code adds up (task total-reads-compile-time).
-- Nothing where they are other sets, or of different constructors.
intersectOpen :: [ADTDecl] -> WSet -> WSet -> Maybe ([IRExpr], WSet)
intersectOpen ds s t = do
  a@(OpenPoint c p cov) <- openPoint s
  b@(OpenPoint c' p' cov') <- openPoint t
  if c == constTrueIR then Just ([], closedPoint b) else if c' == constTrueIR then Just ([], closedPoint a) else
    if c == constFalseIR && c' == constFalseIR && neverMeet p p' then Just ([], WEmpty) else do
      merged <- mergeParts ds (c /= constFalseIR) (c' /= constFalseIR) p p'
      let agree = foldStatic (tolerateAny p (tolerateAny p' (IROp OpEq p p')))
      Just ([ agree | agree /= constTrueIR ], closedPoint (OpenPoint (pickIR c c' constFalseIR) merged (IROp OpMult cov cov')))

-- | The value that knows what either of two agreeing ones does. Nothing where
-- they are built by different constructors, or where one of them has a
-- construction the other knows nothing of and may be open: 'openedWhen' opens
-- the parts of a construction, but it is still that construction.
mergeParts :: [ADTDecl] -> Bool -> Bool -> IRExpr -> IRExpr -> Maybe IRExpr
mergeParts ds aOpens bOpens a b
  | a == b = Just b
  | isHole a = if bOpens && built b then Nothing else Just b
  | isHole b = if aOpens && built a then Nothing else Just a
  | otherwise = case (constructionIR a, constructionIR b) of
      (Just (build, c, fs), Just (_, c', gs))
        | c == c', length fs == length gs -> build <$> sequence (zipWith (mergeParts ds aOpens bOpens) fs gs)
        | otherwise -> Nothing
      (Nothing, Nothing) ->
        -- The shorter one is read twice: what many reads make of a part stays
        -- as long as they are.
        let (short, long) = if irNodeCount a <= irNodeCount b then (a, b) else (b, a)
        in Just (pickIR (foldStatic (IRUnaryOp OpIsAny short)) long short)
      (Just _, _) | aOpens && built a -> Nothing
                  | otherwise -> withRead a b
      (_, Just _) | bOpens && built b -> Nothing
                  | otherwise -> withRead b a
  where
    -- A construction and a value read whole, which agree, so the value is that
    -- construction too, or a hole. Either may leave open what the other knows, a part
    -- of the construction that is read whole at run time.
    withRead c r
      | literal c = Just c
      | Just fs <- fieldsRead c r = do
          let (build, own) = maybe (const c, []) (\(mk, _, xs) -> (mk, xs)) (constructionIR c)
          merged <- if all isHole own then Just r else build <$> sequence (zipWith (mergeParts ds False False) own fs)
          Just (pickIR (foldStatic (IRUnaryOp OpIsAny r)) c merged)
      | otherwise = Nothing
    literal x = case x of
      IRConst v -> not (valueContainsAny v)
      _ -> maybe False (\(_, _, fs) -> all literal fs) (constructionIR x)
    fieldsRead c r = case constructionIR c of
      Just (_, t, _)
        | t == show TgTuple -> Just [IRDestruct AcFst r, IRDestruct AcSnd r]
        | t == show TgCons -> Just [IRDestruct AcHead r, IRDestruct AcTail r]
        | t == show TgLeft -> Just [IRDestruct AcFromLeft r]
        | t == show TgRight -> Just [IRDestruct AcFromRight r]
      _ -> do (_, built') <- fieldsAs ds c r
              (_, fs) <- ctorSpineIR built'
              Just fs
    isHole x = x `elem` [IRConst VAny, IRConst (VList AnyList)]
    built x = maybe False (\(_, _, fs) -> not (null fs)) (constructionIR x)

-- | Whether every part of a value is drawn by itself: constructions, choices
-- and draws, with no variable that two parts could share. A query may leave any
-- part of such a value open, and the compiled value tests for it.
partsApart :: CompilerMetadata -> Expr -> Bool
partsApart meta e = case e of
  Expr _ (Lambda _ _) -> False
  Expr _ (ReadNN _ _) -> False
  -- A declaration answers for its own parts ("SPLL.MaskVariants").
  Expr _ (Var n) -> n `elem` [normalName, uniformName] || pType (getTypeInfo e) == Deterministic
    || maybe False snd (lookup n (typeEnv meta))
  _ -> all (partsApart meta) (getSubExprs e)

-- Two constraints on the SAME draw. Point-point must agree: the compatibility
-- guard is a single 'OpEq' on the whole, undecomposed values -- deliberately
-- NOT computed field-by-field. 'OpEq' is already deep, VAny-wildcard-aware in
-- the interpreter, but only where VAny is *nested inside* a container
-- comparison (IRInterpreter.hs's cmp: 'VTuple'/'VEither' cases treat a nested
-- VAny as a wildcard); a *bare* top-level VAny compares False against
-- anything (the `(VAny, _) -> False` / `(_, VAny) -> False` fallback). Calling
-- OpEq on a decomposed leaf (e.g. comparing a recovered field directly against
-- a bare `IRConst VAny` placeholder) would hit that fallback and wrongly
-- reject an otherwise-valid world -- so the guard stays a single check at this
-- level, and only the VALUE selection ('mergeWitnessValue') recurses.
intersectSet :: [ADTDecl] -> WSet -> WSet -> ([IRExpr], WSet)
intersectSet _ WFull s = ([], s)
intersectSet _ s WFull = ([], s)
intersectSet _ WEmpty _ = ([], WEmpty)
intersectSet _ _ WEmpty = ([], WEmpty)
intersectSet ds (WChoice c a b) s = distributeChoice c (intersectSet ds a s) (intersectSet ds b s)
intersectSet ds s (WChoice c a b) = distributeChoice c (intersectSet ds s a) (intersectSet ds s b)
-- (s minus p) meet t is (s meet t) minus p: intersect first, then remove the
-- point from whatever came out ('exceptPoint').
intersectSet ds (WExcept s p) t = let (g1, st) = intersectSet ds s t
                                      (g2, r)  = exceptPoint ds p st
                                  in (g1 ++ g2, r)
intersectSet ds t (WExcept s p) = let (g1, ts) = intersectSet ds t s
                                      (g2, r)  = exceptPoint ds p ts
                                  in (g1 ++ g2, r)
-- A point that is the bare marginal wildcard at runtime (the witness recovered
-- from an ANY slot: @fromRight@ of @Right ANY@) constrains nothing, so the
-- other point alone survives ('mergeWitnessValue' already picks it); the bare
-- 'OpEq' answered False there and dropped the world, so
-- @draw x = .. in if x == 1 then right x else left ()@ at @Right ANY@ was
-- impossible (task materialization-budget-zero-observe-any-wrong).
intersectSet _ (WPoint p1 _) (WPoint p2 _) | neverMeet p1 p2 = ([], WEmpty)
intersectSet ds (WPoint p1 c1) (WPoint p2 c2) =
  ([tolerateAny p1 (tolerateAny p2 (IROp OpEq p1 p2))], WPoint (mergeWitnessValue ds p1 p2) (IROp OpMult c1 c2))
intersectSet _ (WPoint p c) (WInterval lo hi) = pointInInterval p c lo hi
intersectSet _ (WInterval lo hi) (WPoint p c) = pointInInterval p c lo hi
intersectSet _ (WInterval lo1 hi1) (WInterval lo2 hi2) =
  ([], WInterval (maxWBound lo1 lo2) (minWBound hi1 hi2))

-- | Remove the point @p@ from a set, simplifying where the result is again a
-- plain set. Removing a point from a point is a disequality guard on the
-- remaining one -- the same undecomposed 'OpEq' 'intersectSet' uses for two
-- points, and wildcard-aware for the same reason: a nested 'VAny' in @p@ (a
-- constructor test's @Foo ANY@) matches every value of that constructor, which
-- is exactly the set being removed. A marginal-wildcard remaining point
-- constrains nothing, so there the result is the point's full set minus @p@,
-- decided at runtime as in 'pointInInterval'. Everything else keeps the
-- 'WExcept' and leaves the subtraction to 'measureSet'.
exceptPoint :: [ADTDecl] -> IRExpr -> WSet -> ([IRExpr], WSet)
exceptPoint _ _ WEmpty = ([], WEmpty)
-- A remaining point that is itself only partly known -- a constructor test's
-- @C ANY@ -- is a set, not a point, and removing a point from it leaves the
-- rest of it: @C ANY@ minus @C 7@ is every @C@ but @C 7@. The disequality
-- guard read the two as equal and dropped the whole world (@if isC x then (if
-- d x == 7 then 1 else 0) else 0@ lost P(C 1) from p(0); found with
-- fuzz-admission-oracle-bugs item 9). That shape keeps the subtraction, of the
-- two points' meet, for 'measureSet', where they meet at all. Two that never
-- meet, @Obj ANY 0.5@ minus @Nil@, leave the first. Where the point taken away turns
-- out to hold all of it (@(1, (2, ANY))@ minus @(1, ANY)@, 'coversAt'), nothing is left,
-- which a mass minus itself does not say.
exceptPoint ds p (WPoint q c)
  | neverMeet q p = ([], WPoint q c)
  | covers p q = ([], WEmpty)
  | staticallyPartial (exposeConstructIR q) = partial
  -- A field read off the observation may be open too, in the query's @(Just ANY, 0.62)@:
  -- the @Con 0.62 ANY@ it makes is equal to @Con ANY End@ and yet not all of it.
  | open <- openedAt ds p q, open /= constFalseIR = distributeChoice open partial point
  | otherwise = point
  where
    partial = ([ notIR g | let g = coversAt ds p q, g /= constFalseIR ], WExcept (WPoint q c) p)
    point = ( [tolerateAny q (notIR (IROp OpEq q p))]
            , pickSet (isAnyIR q) (WExcept (WPoint q c) p) (WPoint q c) )
exceptPoint ds p (WChoice c a b) = distributeChoice c (exceptPoint ds p a) (exceptPoint ds p b)
-- Every constructor of the type taken away from the whole of it.
exceptPoint ds p s
  | Just ps <- takenFromAll s, exhausts ds (p : ps) = ([], WEmpty)
  | otherwise = ([], WExcept s p)
  where takenFromAll set = case set of
          WFull -> Just []
          WExcept s' q -> (q :) <$> takenFromAll s'
          _ -> Nothing

-- | Whether patterns of open fields leave nothing of their type: every constructor of it,
-- @Nil@ and @Obj ANY ANY@, or those of one of its fields, @(Nil, ANY)@ and
-- @(Obj ANY ANY, ANY)@.
exhausts :: [ADTDecl] -> [IRExpr] -> Bool
exhausts ds ps = any open ps || any (all covered) (nubOrd (mapMaybe (family . fst) built))
  where
    built = mapMaybe (named . snd . splitPrefix . exposeConstructIR) ps
    named e = case e of
      IRConst (VBool b) -> Just (show b, [])
      _ -> (\(_, c, fs) -> (c, fs)) <$> constructionIR e
    family c = find (c `elem`) ([ map fst (constructors d) | d <- ds ]
      ++ [["True", "False"], [show TgLeft, show TgRight], [show TgTuple], ["[]", show TgCons]])
    covered c = case [ fs | (c', fs) <- built, c' == c ] of
      [] -> False
      rows@(fs : _) -> null fs || or [ exhausts ds column
                                     | i <- [0 .. length fs - 1]
                                     , let column = [ r !! i | r <- rows, and [ open f | (j, f) <- zip [0 ..] r, j /= i ] ]
                                     , not (null column) ]
    open f = f `elem` [IRConst VAny, IRConst (VList AnyList)]

-- | A point constraint meeting an interval one. The point normally wins (it is
-- the strictly smaller set), guarded by membership -- but when the point is the
-- marginal wildcard at runtime it constrains nothing, and the intersection is
-- the interval alone: @p(Right ANY)@ on a truncated Normal must answer the
-- CDF mass of the truncation interval (dim 0), not a density at an unknown
-- point. Which of the two it is cannot be decided at compile time, hence the
-- 'WChoice'; the membership guards are made wildcard-tolerant to match, so the
-- comparison that would crash on a 'VAny' operand is never reached.
pointInInterval :: IRExpr -> IRExpr -> WBound -> WBound -> ([IRExpr], WSet)
pointInInterval p c lo hi =
  ( [tolerateAny p g | g <- boundGuards p lo hi]
  , WChoice (IRUnaryOp OpIsAny p) (WInterval lo hi) (WPoint p c) )

-- | @g@, but automatically satisfied when @p@ is the marginal wildcard.
-- Spelled as a nested 'IRIf', never 'orIR': both operands of an IR boolean op
-- are evaluated, and @g@ is exactly the comparison that errors on a 'VAny'
-- operand (the same rule 'equalityGuard' and 'impossibleWhen' follow).
tolerateAny :: IRExpr -> IRExpr -> IRExpr
tolerateAny p g = pickIR (isAnyIR p) constTrueIR g

pickSet :: IRExpr -> WSet -> WSet -> WSet
pickSet c a b = case c of
  IRConst (VBool t) -> if t then a else b
  _ -> WChoice c a b

-- | Lifts an intersection performed separately on each side of a 'WChoice'
-- back into one. The two sides' guard lists are conjoined branch-locally --
-- again as nested 'IRIf', so a guard still protects the ones after it, the
-- property 'guardP' relies on at the world level.
distributeChoice :: IRExpr -> ([IRExpr], WSet) -> ([IRExpr], WSet) -> ([IRExpr], WSet)
distributeChoice c (ga, sa) (gb, sb) = ([ g | not (null ga && null gb), let g = IRIf c (conjIR ga) (conjIR gb) ], WChoice c sa sb)
  where conjIR = foldr (\g acc -> IRIf g acc constFalseIR) constTrueIR

-- | Picks, field-by-field, whichever side of two witnesses for the same
-- variable is not ANY-tainted (checked fresh via 'irRuntimeContainsAny' at
-- each position, since informativeness can differ per field of a composite
-- witness -- e.g. one side recovers only a tuple's first field via fst's
-- inverse, the other only its second via snd's). Recurses through
-- @IRConstruct TgTuple@ so such complementary partial witnesses combine into
-- a single fully concrete value instead of one silently overriding the other
-- -- mirrors the equivalent merge already used on the ordinary, non-set-witness
-- point-inversion path, ForwardChaining.hs's 'mergeExpr2' @IRConstruct
-- TgTuple@/VAny cases.
-- Compatibility is 'intersectSet's job (a single guard on the whole value,
-- not per field -- see there for why); this function never rejects, only
-- chooses.
mergeWitnessValue :: [ADTDecl] -> IRExpr -> IRExpr -> IRExpr
mergeWitnessValue ds p1 p2 = mergeWitnessFields ds (exposeConstructIR p1) (exposeConstructIR p2)

-- | 'mergeWitnessValue' on witnesses whose tuples are syntactic. A witness
-- read through a structural wrapper (@fst (e, 0.0)@) is a projection of a
-- let-bound tuple instead, which the runtime pick below took whole over the
-- sibling's complementary field (task
-- fst-of-pair-wrapper-loses-structured-draw-constraint), hence
-- 'exposeConstructIR' first.
mergeWitnessFields :: [ADTDecl] -> IRExpr -> IRExpr -> IRExpr
mergeWitnessFields ds (IRConstruct TgTuple [a1, b1]) (IRConstruct TgTuple [a2, b2]) =
  IRConstruct TgTuple [mergeWitnessFields ds a1 a2, mergeWitnessFields ds b1 b2]
-- A list cell likewise: two reads of one list witness @h : ANY@ and @ANY : t@
-- (task test-of-drawn-list-tail-drops-head-density).
mergeWitnessFields ds (IRConstruct TgCons fs1) (IRConstruct TgCons fs2) =
  IRConstruct TgCons (zipWith merge fs1 fs2)
  where
    -- Without the runtime pick below, which names each side twice: a list
    -- pattern of n elements merges 2n reads n cells deep.
    merge (IRConst VAny) b = b
    merge a (IRConst VAny) = a
    merge a b = mergeWitnessFields ds a b
-- A side of an @Either@: two reads of the payload of one drawn @Maybe@.
mergeWitnessFields ds (IRConstruct t [a]) (IRConstruct t' [b]) | t == t', t `elem` [TgLeft, TgRight] =
  IRConstruct t [mergeWitnessFields ds a b]
-- A failed @isNull@ witnesses a constant cell, @ANY : ANY@.
mergeWitnessFields _ (IRConst (VList AnyList)) p2 = p2
mergeWitnessFields _ p1 (IRConst (VList AnyList)) = p1
mergeWitnessFields ds p1 p2
  | Just c1 <- constCell p1, isCell p2 = mergeWitnessFields ds c1 p2
  | Just c2 <- constCell p2, isCell p1 = mergeWitnessFields ds p1 c2
  where
    constCell (IRConst (VList (ListCont x xs))) = Just (IRConstruct TgCons [IRConst x, IRConst (VList xs)])
    constCell _ = Nothing
    isCell e = case e of { IRConstruct TgCons _ -> True; _ -> isJust (constCell e) }
-- A total read's witness picks the construction at run time: @head xs@
-- witnesses @h : ANY@ for @Just h@ and @[]@ for @Nothing@. Where the arms of
-- two such witnesses clash, 'intersectSet'\'s guard has dropped the world.
-- An arm that clashes is not merged: k reads of a list would leave 2^k arms.
mergeWitnessFields ds (IRIf c a b) p2 | constructs a, constructs b =
  if neverMeet a p2 then mergeWitnessFields ds b p2
  else if neverMeet b p2 then mergeWitnessFields ds a p2
  else IRIf c (mergeWitnessFields ds a p2) (mergeWitnessFields ds b p2)
mergeWitnessFields ds p1 (IRIf c a b) | constructs a, constructs b =
  if neverMeet p1 a then mergeWitnessFields ds p1 b
  else if neverMeet p1 b then mergeWitnessFields ds p1 a
  else IRIf c (mergeWitnessFields ds p1 a) (mergeWitnessFields ds p1 b)
-- A user-ADT constructor, field by field, as a tuple: @isDCons ds@ witnesses
-- @DCons ANY ANY@, @dig ds * 3 == 21@ witnesses @DCons 7 ANY@, and taking the
-- first whole (it is no wildcard at its root) answered P(DCons) with the digit
-- never constrained (fuzz-admission-oracle-bugs item 9). A witness built
-- under let-bindings (an inverse's own temporaries) is merged under them;
-- chain-named binders are unique, so nothing is captured.
mergeWitnessFields ds (IRLetIn n v b) p2 = IRLetIn n v (mergeWitnessFields ds b p2)
mergeWitnessFields ds p1 (IRLetIn n v b) = IRLetIn n v (mergeWitnessFields ds p1 b)
mergeWitnessFields ds p1 p2
  | Just (c1, fs1) <- ctorSpineIR p1, Just (c2, fs2) <- ctorSpineIR p2
  , c1 == c2, length fs1 == length fs2 =
  foldl IRApply (IRVar c1) (zipWith (mergeWitnessFields ds) fs1 fs2)
-- A tuple with a hole against a value read off the observation, which may hold an @ANY@ of
-- the query's in another field: @snd h == False@ beside @head y@ at @Just (1.651, False)@.
-- Taken whole, the first dropped the 1.651.
mergeWitnessFields ds p1@(IRConstruct TgTuple [_, _]) p2 | staticallyPartial p1, not (constructs p2) =
  IRIf (IRUnaryOp OpIsAny p2) p1 (mergeWitnessFields ds p1 (projections p2))
mergeWitnessFields ds p1 p2@(IRConstruct TgTuple [_, _]) | staticallyPartial p2, not (constructs p1) =
  IRIf (IRUnaryOp OpIsAny p1) p2 (mergeWitnessFields ds (projections p1) p2)
-- The same for a constructor among several: @l o == Just 0.8@ beside the whole of @o@,
-- @isJust (px v)@ in a @Just v@ beside the whole @Maybe@.
mergeWitnessFields ds p1 p2
  | staticallyPartial p1, not (constructs p2), Just (isIt, fields) <- fieldsAs ds p1 p2 =
      IRIf (IRUnaryOp OpIsAny p2) p1 (IRIf isIt (mergeWitnessFields ds (spelled p1) fields) p1)
  | staticallyPartial p2, not (constructs p1), Just (isIt, fields) <- fieldsAs ds p2 p1 =
      IRIf (IRUnaryOp OpIsAny p1) p2 (IRIf isIt (mergeWitnessFields ds fields (spelled p2)) p2)
  -- A constant one as the construction of its fields.
  where spelled p = maybe p (\(build, _, fs) -> build fs) (constructionIR p)
-- A bare wildcard on the second side is the least informative witness of all,
-- so the first wins even when it is only partly known: @isRight m@ witnesses
-- @Right ANY@, @right m@ at @Right ANY@ witnesses a bare @ANY@, and taking the
-- latter measured the draw at a sentinel (a type error in its @isLeft@).
mergeWitnessFields _ p1 p2 = pickIR (isAnyIR p2) p1 (pickIR (foldContainsAny (irRuntimeContainsAny p1)) p2 p1)
  where foldContainsAny e = if e == IRUnaryOp OpIsAny p1 then isAnyIR p1 else e

-- | Whether two witnesses are built by different constructors somewhere.
neverMeet :: IRExpr -> IRExpr -> Bool
neverMeet a b = case (built a, built b) of
  (Just (_, c, fs), Just (_, d, gs)) -> c /= d || or (zipWith neverMeet fs gs)
  _ -> False
  where built = constructionIR . snd . splitPrefix . exposeConstructIR

-- | Whether the first witness is a pattern of wildcards every value of the
-- second matches: @Obj ANY ANY@ covers @Obj Red ANY@.
covers :: IRExpr -> IRExpr -> Bool
covers p q = p == q || case (built p, built q) of
  (Just (_, c, fs), Just (_, d, gs)) -> c == d && and (zipWith fieldCovers fs gs)
  _ -> False
  where
    built = constructionIR . snd . splitPrefix . exposeConstructIR
    fieldCovers f g = case f of
      IRConst VAny -> True
      IRConst (VList AnyList) -> True
      _ -> covers f g

-- | Bool IR: 'covers', decided at run time where a field of the first is a literal or a
-- construction and the other's value is read off the observation. Two such reads are not
-- compared: an @ANY@ may be anywhere in them.
coversAt :: [ADTDecl] -> IRExpr -> IRExpr -> IRExpr
coversAt ds p q
  | covers p q = constTrueIR
  | otherwise = case (built p, built q) of
      (Just (_, c, fs), Just (_, d, gs))
        | c == d -> foldr both constTrueIR (zipWith field fs gs)
        | otherwise -> constFalseIR
      _ -> constFalseIR
  where
    -- The fields under the bindings they read.
    built e = let (binds, core) = splitPrefix (exposeConstructIR e)
                  under x = foldr (\(n, v) b -> if freeInIR n b then IRLetIn n v b else b) x binds
              in (\(_, c, fs) -> ((), c, map under fs)) <$> constructionIR core
    both a b = if constFalseIR `elem` [a, b] then constFalseIR else pickIR a b constFalseIR
    field f g
      | f `elem` [IRConst VAny, IRConst (VList AnyList)] = constTrueIR
      | scalar f || scalar g, IRConst VAny `notElem` [f, g] = known g (tolerateAny f (foldStatic (IROp OpEq f g)))
      | Just _ <- built f, Just _ <- built g = coversAt ds f g
      | Nothing <- built g, Just (isIt, fields) <- fieldsAs ds (snd (splitPrefix (exposeConstructIR f))) g =
          known g (both isIt (coversAt ds f fields))
      | otherwise = constFalseIR
    known g = pickIR (isAnyIR g) constFalseIR
    scalar e = case e of
      IRConst v -> case v of { VInt _ -> True; VBool _ -> True; VSymbol _ -> True; VFloat _ -> True; VUnit -> True; _ -> False }
      _ -> False

-- | Bool IR: whether a field of the second witness, a construction, is an @ANY@ where the
-- first asks for a value.
openedAt :: [ADTDecl] -> IRExpr -> IRExpr -> IRExpr
openedAt ds p q = case (built p, built q) of
  (Just (_, c, fs), Just (binds, d, gs)) | c == d ->
    let o = foldr (either_ . uncurry field) constFalseIR (zip fs gs)
    in foldr (\(n, v) b -> if freeInIR n b then IRLetIn n v b else b) o binds
  _ -> constFalseIR
  where
    built e = let (binds, core) = splitPrefix (exposeConstructIR e) in (\(_, c, fs) -> (binds, c, fs)) <$> constructionIR core
    either_ a b = if constTrueIR `elem` [a, b] then constTrueIR else pickIR a constTrueIR b
    field f g
      | f `elem` [IRConst VAny, IRConst (VList AnyList)] = constFalseIR
      | Just _ <- built g = openedAt ds f g
      | Just _ <- built f, Just (isIt, fields) <- fieldsAs ds (snd (splitPrefix (exposeConstructIR f))) g
      , below <- openedAt ds f fields, below /= constFalseIR =
          either_ (isAnyIR g) (pickIR isIt below constFalseIR)
      | otherwise = isAnyIR g

-- | A pair, spelled as the pair of its fields.
projections :: IRExpr -> IRExpr
projections e = IRConstruct TgTuple [IRDestruct AcFst e, IRDestruct AcSnd e]

-- | Whether a value has the constructor of a construction, and the value spelled
-- as that construction of its fields.
fieldsAs :: [ADTDecl] -> IRExpr -> IRExpr -> Maybe (IRExpr, IRExpr)
fieldsAs ds built e
  | Just (_, c, _ : _) <- constructionIR built, Just r <- lookup c
      [ (show TgLeft, (IRDestruct AcIsLeft e, IRConstruct TgLeft [IRDestruct AcFromLeft e]))
      , (show TgRight, (IRDestruct AcIsRight e, IRConstruct TgRight [IRDestruct AcFromRight e]))
      , (show TgCons, ( notIR (IROp OpEq e (IRConst (VList EmptyList)))
                      , IRConstruct TgCons [IRDestruct AcHead e, IRDestruct AcTail e])) ] = Just r
  | otherwise = do
      (_, c, _) <- constructionIR built
      fs <- listToMaybe [ map fst fs | d <- ds, (c', fs) <- constructors d, c' == c ]
      Just (IRApply (IRVar ("is" ++ c)) e, foldl IRApply (IRVar c) [ IRApply (IRVar f) e | f <- fs ])

-- | A construction or a constant, picked by an @if@ or not.
constructs :: IRExpr -> Bool
constructs e = case e of
  IRConstruct _ _ -> True
  IRConst _ -> True
  IRIf _ a b -> constructs a && constructs b
  IRLetIn _ _ b -> constructs b
  _ -> isUserConstruction e

-- | A witness built with a wildcard inside a constructor (not at its root):
-- statically a set of values rather than one.
staticallyPartial :: IRExpr -> Bool
staticallyPartial (IRLetIn _ _ b) = staticallyPartial b
staticallyPartial (IRIf _ a b) = staticallyPartial a || staticallyPartial b
staticallyPartial (IRConstruct _ fs) = any anyOrPartial fs
-- A failed @isNull@'s @ANY : ANY@. Taken for a point, it met the @Red : ANY@ that a
-- failed test of the head takes away, and the world was dropped.
staticallyPartial (IRConst v) = case v of
  VAny -> False
  VList AnyList -> False
  _ -> valueContainsAny v
staticallyPartial e | Just (_, fs) <- ctorSpineIR e = any anyOrPartial fs
staticallyPartial _ = False

anyOrPartial :: IRExpr -> Bool
anyOrPartial (IRConst VAny) = True
anyOrPartial (IRConst (VList AnyList)) = True
anyOrPartial e = staticallyPartial e

-- Membership guards of a point against interval bounds. Every interval is
-- closed, @[lo, hi]@: for a continuous variable strictness has measure zero,
-- and the closed form gives boundary queries like p(0) for |Normal| the
-- density instead of an arbitrary 0; a strict comparison on an Int is closed
-- by moving its bound one step inward ('comparisonWorlds'), and 'measureSet'
-- counts the atom at a closed lower end.
boundGuards :: IRExpr -> WBound -> WBound -> [IRExpr]
boundGuards p lo hi =
     [IRUnaryOp OpNot (IROp OpLessThan p e) | WFinite e <- [lo]]
  ++ [IRUnaryOp OpNot (IROp OpGreaterThan p e) | WFinite e <- [hi]]
  ++ [IRConst (VBool False) | WPosInf <- [lo]]
  ++ [IRConst (VBool False) | WNegInf <- [hi]]

maxWBound :: WBound -> WBound -> WBound
maxWBound WNegInf b = b
maxWBound b WNegInf = b
maxWBound WPosInf _ = WPosInf
maxWBound _ WPosInf = WPosInf
maxWBound (WFinite a) (WFinite b) = WFinite (IRIf (IROp OpGreaterThan a b) a b)

minWBound :: WBound -> WBound -> WBound
minWBound WPosInf b = b
minWBound b WPosInf = b
minWBound WNegInf _ = WNegInf
minWBound _ WNegInf = WNegInf
minWBound (WFinite a) (WFinite b) = WFinite (IRIf (IROp OpLessThan a b) a b)

-- | Bool-valued IR: is @val@ (a deterministic value) inside the target set?
-- The point case is the wildcard-aware 'equalityGuard', not the static one:
-- the point of a target set is a projection of the query sample, so a
-- marginal wildcard can sit in it at any depth (@p((ANY, 0.3))@ against an
-- x-free arm @(0.0, 0.0)@), where a static float comparison errors and a
-- static discrete one silently answers False; a wildcard slot constrains
-- nothing, so the membership holds there, as it does for the interval case
-- through 'tolerateAny'.
memberGuard :: RType -> IRExpr -> WSet -> IRExpr
memberGuard rt val (WPoint p _) = equalityGuard rt p val
memberGuard _ val (WInterval lo hi) = case boundGuards val lo hi of
  [] -> constTrueIR
  gs -> foldr1 (IROp OpAnd) gs
memberGuard _ _ WFull  = constTrueIR
memberGuard _ _ WEmpty = IRConst (VBool False)
memberGuard rt val (WChoice c a b) = IRIf c (memberGuard rt val a) (memberGuard rt val b)
-- Nested 'IRIf', not 'OpAnd', so the disequality is only reached once
-- membership of the underlying set has held; a wildcard @val@ constrains
-- nothing and is a member, as in the other cases.
memberGuard rt val (WExcept s p) =
  IRIf (memberGuard rt val s)
       (tolerateAny val (notIR (equalityGuard rt p val)))
       (IRConst (VBool False))

subtreeCNs :: Expr -> [ChainName]
subtreeCNs e = chainName (getTypeInfo e) : concatMap subtreeCNs (getSubExprs e)

subtreeHasOcc :: [ChainName] -> Expr -> Bool
subtreeHasOcc occs e = let cns = subtreeCNs e in any (`elem` cns) occs

-- | Entry point of the fallback, called from the probabilistic Apply arm after
-- 'toInvExprMaybe' failed. Builds the constraint worlds for the observation and
-- measures them against the bound distribution @v@.
setWitnessApply :: CompilerMetadata -> Bool -> RType -> Binding -> Maybe String -> IRExpr -> CompilerMonad PResult
setWitnessApply meta0 cumulative rt binding planDiag sample = do
  let sr = semiringOf meta0
  let Binding{bindHead = l, bindArg = v, bindLambda = lResolvedCN} = binding
  let userVar = case l of Expr _ (Lambda n _) -> n; _ -> bindVar binding
  let refuseSW why = refuse lResolvedCN $ init $ unlines $
        [ "set-valued witness construction failed for the binding of '" ++ userVar ++ "' (lambda at " ++ lResolvedCN ++ "):"
        , why
        , "No occurrence of the bound variable is point-invertible either (forward"
        , "chaining found no inversion path). See design set-valued-witnesses." ]
        ++ maybe [] (\d ->
             [ "Plan-guided lazy enumeration was applicable but could not compile the body:"
             , d
             , "(design plan-guided-lazy-enumeration)" ]) planDiag
  case rt of
    TArrow _ _ -> refuseSW "the body returns a function."
    _ -> return ()
  -- The worlds are built over the resolved lambda's own body, so it has to
  -- mean in this scope what it means in the callee ('bindScope').
  entered <- enterBindingScope meta0 binding
  (meta, bodyExpr) <- case entered of
    Just e -> return e
    Nothing -> refuseSW ("the lambda's body reads a variable this call site does not bind"
      ++ " (a leading parameter of the callee whose argument is random, or a variable of"
      ++ " a scope the lambda closes over).")
  let occs = bindOccs binding
  let target = if cumulative
        then WInterval WNegInf (WFinite sample)
        else WPoint sample const1
  -- Attempted in its own scope: a failed inversion's bindings are
  -- dropped, and a successful one's are re-emitted unchanged, in order.
  -- A sub-compile inside the inversion that refuses is a refusal of the
  -- inversion as a whole.
  -- An interval is a set of SCALARS: a cumulative query of a structured value
  -- (a list, an Either, an ADT) has no interval to transport, and the
  -- membership guards compared structured values with @<@ -- @head (draw v0 =
  -- Normal in if v0 < -0.575 then [-2] else [4]) < -5@ reached here through
  -- @head@'s inverse as the interval @(-inf, -5 : ANY]@ on the list, and the
  -- constant folder crashed on @[-2] > -5 : ANY@ (task
  -- optimizer-folds-comparison-on-lists). Such a query takes the
  -- no-inverse path below: the cumulative refusal.
  let intervalTarget = case rt of
        TFloat -> True
        TInt   -> True
        TBool  -> True
        _      -> False
  worldsM <- if cumulative && not intervalTarget then return Nothing else
    scoped (invertToWorlds meta { boundMayHaveAtoms = not (atomlessFloat v), openParts = partsApart meta v } occs bodyExpr target) >>= inlineIfJust
  case worldsM of
    -- A cumulative query the engine cannot invert (e.g. the multivariate CDF of
    -- a correlated tuple) is refused like any other shape: only the integrate
    -- variant goes, so the probability variant of the same program is
    -- unaffected (it used to be a runtime IRError for exactly that reason,
    -- before a static refusal was an absent variant rather than a crash).
    Nothing | cumulative -> refuseSW ("the observation has no set-valued inverse in cumulative mode"
          ++ " (e.g. the multivariate CDF of a correlated tuple).")
    Nothing -> refuseSW ("the observation cannot be propagated onto the bound variable: the body"
      ++ " contains a node that is neither point-invertible, a comparison against a"
      ++ " deterministic bound, an if-then-else case split, a tuple of such parts, nor"
      ++ " deterministic given scope (e.g. it draws fresh randomness).")
    Just worlds -> do
      shared <- sharePoints meta v [ s | w <- worlds, OnDraw s <- wCons w ]
      summed <- measureWorlds sr (drawReader meta { sharedPoints = shared ++ sharedPoints meta } v) worlds
      -- Full-ANY marginal short-circuit: guards and transported bounds are not
      -- ANY-aware, but the marginal of the whole observation is simply 1.
      if cumulative
        then return summed
        else return (zipResult (\anyVal e -> IRIf (IRUnaryOp OpIsAny sample) anyVal e)
                       (mass (srOne sr)) summed)

-- | How a world's constraints are read. 'lrDraw' measures a set of the bound
-- draw's values (the set-witness engine: 'measureSet' against the bound
-- distribution); 'lrRaws' says where the plan leaves' logit vectors live (the
-- plan engine).
data LeafReader = LeafReader { lrDraw :: WSet -> CompilerMonad PResult, lrRaws :: PlanRaws }

-- | The set-witness reader: sets of the bound draw are measured against its
-- distribution @v@.
drawReader :: CompilerMetadata -> Expr -> LeafReader
drawReader meta v = LeafReader (measureSet meta v) []

-- | The plan reader: leaves are read off the logit vectors at @raws@.
planReader :: PlanRaws -> LeafReader
-- Invariant, not a refusal: plan worlds are built from leaf constraints only.
planReader = LeafReader (const (error "planReader: a plan world constrains no draw"))

-- | Whether a world's measure is a closed-form mass: it constrains plan leaves
-- only, none of them at a point (so it is dim 0), and carries no
-- sub-inference factor. Its mass is then one expression ('planWorldMass'),
-- guards included.
closedFormWorld :: World -> Bool
closedFormWorld w = all onLeaves (wCons w) && null [ () | WFactor _ <- wFactors w ] && planWorldDim w == 0
  where onLeaves OnDraw{} = False
        onLeaves _        = True

-- | The measure of a set of worlds that partition the observation: the
-- mixture ('mixP') of each world's measure, in the ambient semiring. No
-- worlds is an impossible observation.
--
-- * A world's measure is its constraints' measure times its factors
--   ('prodP'), under its guards: a world whose guards fail is not part of the
--   observation at all, and nothing it binds is evaluated before they hold.
-- * A constraint on the draw is measured by the reader ('lrDraw'), in the
--   world's own scope. The plan leaf constraints of a world are together one
--   closed-form mass ('planWorldMass'), read off the logit vectors, which
--   absorbs the guards. At dim 0 its impossibility is an exact zero
--   ('opaqueMass'); a density (one point constraint per dimension) may be
--   arbitrarily small while possible, so it is impossible exactly when a
--   structural guard fails (the world's own, or a point's membership and
--   image guards: an observation outside a peeled step's image, @exp leaf ==
--   -1.0@).
-- * When every world is closed form ('closedFormWorld'), the masses sum
--   directly in one 'opaqueMass', guards inside each mass: a dim-0 mass needs
--   no mixture's dimension test, and an exact zero sum is an impossible event.
-- * Branch counts (@-c@): every world counts its own, its factors' included,
--   and the mixture sums them.
measureWorlds :: Semiring -> LeafReader -> [World] -> CompilerMonad PResult
measureWorlds sr _ [] = return (impossibleP sr)
measureWorlds sr rd worlds
  | all closedFormWorld worlds =
      opaqueMass sr (sumAllSR sr (map (planWorldMass sr (lrRaws rd)) worlds))
                 (foldr1 (IROp OpPlus) (map guardedOne worlds))
  | otherwise = do
      measured <- mapM measureWorld worlds
      foldM (\a b -> mixP sr (IROp OpPlus (rBranches a) (rBranches b)) a b)
            (head measured) (tail measured)
  where
    guardedOne w = foldr (\g acc -> IRIf g acc const0) const1 (wGuards w)
    factorsOf w = [ o | WFactor o <- wFactors w ]
    measureWorld w = case [ s | OnDraw s <- wCons w ] of
      -- Plan leaves only: one closed-form mass, read off the logits. It
      -- absorbs the world's guards (nothing in it needs to wait on them).
      [] -> do
        let d = planWorldDim w
            m = planWorldMass sr (lrRaws rd) w
            leafDensity bc' v = mkPResult (sealP (planWorldMass sr (lrRaws rd) v)) (IRConst (VInt d)) bc' (guardsFail v)
            -- With factors, 'guardedResult' below guards the count.
            bc = if null (factorsOf w) then guardedOne w else const1
        -- A density's flag reads a carried mass again. It is bound under the world's
        -- guards for both: ahead of them, every world's would be evaluated.
        carried <- if d == 0 then return [] else sequence [ mkVariable "leaf_mass" <&> \v -> (v, x) | WMass x <- wFactors w ]
        let bound = w { wGuards = [], wFactors = [ WMass (IRVar v) | (v, _) <- carried ] ++ map WFactor (factorsOf w) }
        base <- if d == 0 then opaqueMass sr m bc else return (leafDensity bc w)
        -- A factor is a whole compiled block that must not be evaluated
        -- when the guards fail, so the product is re-guarded (a no-op on the
        -- numbers, which the mass has already zeroed) and the factors'
        -- blocks are bound once, under those guards ('guardedResult').
        case carried of
          [] | null (factorsOf w) -> return base
             | otherwise -> guardedResult sr "plan_world" (wGuards w) (foldl (prodP sr) base <$> sequenceA (factorsOf w))
          _ -> guardedResult sr "plan_world" (wGuards w)
                 (foldl (prodP sr) <$> openWith carried (leafDensity const1 bound) <*> sequenceA (factorsOf w))
      draws
        -- Invariant, not a refusal: the two engines build disjoint kinds.
        | not (null (leafCons w) && null (leafPairs w)) ->
            error "measureWorlds: a world constrains both the bound draw and plan leaves"
        | otherwise -> do
            -- The sets' measure is compiled in its own scope and kept under
            -- the world's guards, so bindings whose evaluation is only valid
            -- when the guards hold are not hoisted past them.
            setO <- scoped (foldl1 (prodP sr) <$> mapM (lrDraw rd) draws)
            let masses = [ m | WMass m <- wFactors w ]
                world = foldl (prodP sr) <$> (onProb (\p -> foldl (srTimes sr) p masses) <$> setO)
                                         <*> sequenceA (factorsOf w)
            if all openIsEmpty (factorsOf w)
              -- The set measure's own bindings, under the guards: inline in
              -- the one field that reads them, else bound once
              -- ('guardedResult'). Re-wrapped around every field, they were
              -- copied up to four times per world.
              then guardedResult sr "world" (wGuards w) world
              -- Factor bindings are read by several fields, so the world's
              -- result is packed and bound once, under the guards
              -- ('closeResult'), rather than copying the bindings into each
              -- field. The set measure's own bindings join them there.
              else closeResult sr "world" (wGuards w) world
    -- A density's flag: one of its structural guards fails.
    -- All guards are evaluated, in the form the mass has them, which shares them. They
    -- are total: what they read off an open slot is a wildcard ('planOpenOr').
    guardsFail w = foldr orIR
      (notIR (foldr andIR constTrueIR (wGuards w ++ concat [ gs | PLeafPt _ _ _ gs <- leafCons w ])))
      (concatMap noMass (leafCons w) ++ [ IROp OpEq m (srZero sr) | WMass m <- wFactors w ])
    -- What leaves a discrete leaf or an interval without mass: no slot is allowed.
    noMass c = case c of
      PLeafCon _ slots | any ((== constTrueIR) . foldStatic . snd) slots -> []
                       | otherwise -> [notIR (foldr (orIR . snd) constFalseIR slots)]
      PLeafEq _ lo hi x True _ -> [notIR (intInRange lo hi x)]
      PLeafIvl _ (WFinite l) (WFinite h) -> [notIR (IROp OpGreaterThan h l)]
      _ -> []

-- | Dimensionality of a world's PLAN-LEAF mass: one per point constraint (a
-- univariate density); discrete slots, CDF intervals, pairwise couplings and
-- the carried scalar mass factor are all dim 0. Independent sub-inference
-- factors are NOT counted here -- their dimension is a runtime
-- 'IRExpr' and is added by 'prodP' in 'measureWorlds'.
planWorldDim :: World -> Int
planWorldDim w = length [ () | PLeafPt {} <- leafCons w ]

-- | The mass a world contributes: (guards -> the carried factor times the
-- product of constrained leaf masses), read from the raw logit vectors in
-- @raws@ ('planRawRead'). A discrete leaf's mass is the sum of its allowed slots' logits (each
-- under its own guard), an interval-constrained continuous leaf's is a Gaussian
-- CDF difference over its (mu, sigma) slice, a pairwise coupling's is the
-- closed-form difference Gaussian, and a point-constrained continuous leaf's is
-- its density times |change-of-variables| (the only dim-1 measure). Shared
-- between 'measureWorlds' and the milestone-4 value grouping so a collapsed
-- group's factor measures exactly as the worlds it replaced.
planWorldMass :: Semiring -> PlanRaws -> World -> IRExpr
planWorldMass sr raws w =
    foldr (\g acc -> IRIf g acc (srZero sr))
          (withMasses [ m | WMass m <- wFactors w ] (prodMass (leafCons w) (leafPairs w)))
          (wGuards w)
  where
    -- carried group masses first, left-nested, then the constraint product;
    -- identities dropped
    withMasses [] p = p
    withMasses ms p = let f = foldl1 (srTimes sr) ms in if p == srOne sr then f else srTimes sr f p
    prodMass []  []  = srOne sr
    prodMass cs prs = foldr1 (srTimes sr) (map leafMass cs ++ map pairMass prs)
    -- A slot's logit is a softmax probability, i.e. a linear quantity with no
    -- native log form: summed linearly, then carried into the semiring.
    leafMass (PLeafCon _ [])       = srZero sr
    leafMass (PLeafCon base slots) = fromLinearSR sr (foldr1 (IROp OpPlus) (map (slotRead base) slots))
    -- One indexed read in place of the guarded sum ('PLeafEq'). The region is
    -- a softmax, so the mass of every slot but @x@'s is the complement of
    -- @x@'s, as an unconstrained leaf's mass is the semiring one. The read is
    -- a raw logit, not a compiled (possibly pruned) result, so the complement
    -- has no lower bound to flip.
    leafMass (PLeafEq base lo hi x pol _) =
      let point = fromLinearSR sr (planRawReadAt raws base lo x)
      in if pol then IRIf (intInRange lo hi x) point (srZero sr)
                else IRIf (intInRange lo hi x) (srComplement sr point) (srOne sr)
    leafMass (PLeafIvl base lo hi) = case (lo, hi) of
      -- one-sided intervals cannot go negative; only a runtime-empty
      -- two-sided intersection needs the clamp (mirrors measureSet). The log
      -- difference is only defined for a non-empty interval, so there the
      -- test reads the bounds themselves (the CDF is increasing).
      (WFinite l, WFinite h)
        | srLogSpace sr ->
            IRIf (IROp OpGreaterThan h l) (measureDiffSR sr (cdfAt base hi) (cdfAt base lo)) (srZero sr)
        | otherwise ->
            let diff = measureDiffSR sr (cdfAt base hi) (cdfAt base lo)
            in IRIf (IROp OpGreaterThan diff const0) diff const0
      -- P(leaf > l) is Phi(-z): the upper tail read directly rather than as a
      -- complement, which in log space would lose the tail to 1 - exp(x)
      (WFinite l, WPosInf) | srLogSpace sr ->
        distCumulative sr IRNormal (IROp OpSub const0 (zScore base l))
      _ -> measureDiffSR sr (cdfAt base hi) (cdfAt base lo)
    leafMass (PLeafPt base v cov gs) =
      let dens = scaledNormalDensity sr (zScore base v) [vecRead (base + 1)]
          scaled = if cov == const1 then dens else srTimes sr dens (fromLinearSR sr (IRUnaryOp OpAbs cov))
      in foldr (\g acc -> IRIf g acc (srZero sr)) scaled gs
    -- P(leaf@a > leaf@b) for independent Gaussians: Phi((mu_a - mu_b) / sqrt(s_a^2 + s_b^2))
    pairMass (a, b) =
      let num = IROp OpSub (vecRead a) (vecRead b)
          sq x = IROp OpMult x x
          var = IROp OpPlus (sq (vecRead (a + 1))) (sq (vecRead (b + 1)))
          -- sqrt spelled as exp(log/2): the IR has no sqrt primitive
          sd = IRUnaryOp OpExp (IROp OpMult (IRConst (VFloat 0.5)) (IRUnaryOp OpLog var))
      in distCumulative sr IRNormal (IROp OpDiv num sd)
    cdfAt _ WNegInf = srZero sr
    cdfAt _ WPosInf = srOne sr
    cdfAt base (WFinite e) = distCumulative sr IRNormal (zScore base e)
    zScore base e = IROp OpDiv (IROp OpSub e (vecRead base)) (vecRead (base + 1))
    slotRead base (i, g)
      | g == constTrueIR = vecRead (base + i)
      | otherwise        = IRIf g (vecRead (base + i)) const0
    vecRead = planRawRead raws


measureSet :: CompilerMetadata -> Expr -> WSet -> CompilerMonad PResult
measureSet meta v (WPoint p cov) = do
  -- change-of-variables correction only for continuous results, mirroring the
  -- point-witness path
  scaleCoV (semiringOf meta) False cov <$> measurePoint meta v p
-- The interval is closed, @[lo, hi]@, as 'boundGuards' tests membership. For a
-- continuous variable that is @CDF(hi) - CDF(lo)@, below. An Int variable has
-- an atom at @lo@ that belongs to the set: 'measureIntInterval'.
measureSet meta v (WInterval lo hi)
  | rType (getTypeInfo v) == TInt = measureIntInterval meta v (\e -> toIRInference (unpruned meta) True v (IROp OpSub e (IRConst (VInt 1)))) lo hi
-- A Float variable whose 'DiscreteValues' tag is a finite set of atoms has an
-- atom at @lo@ just as an Int has: the mass below @lo@ is the CDF at the
-- largest atom under it ('atomBelow'), not at @lo@ (task
-- set-witness-discrete-float-strict-comparison-at-atom).
  | Just ds <- discreteFloatAtoms v = measureIntInterval meta v (\e -> atomBelow ds e >>= cdfStrictlyAt) lo hi
-- A Float variable that may carry atoms the tags do not list (a recursive
-- call's result is left untagged, 'Analysis.applyTags') has an atom at a
-- finite @lo@ that belongs to the closed set too: the mass strictly below
-- @lo@ is @CDF(lo) - P(v = lo)@, the point's measure subtracted by 'mixSubP',
-- so a density there leaves the CDF alone (task
-- float-max-over-random-recursive-call-wrong-point-mass).
  | rType (getTypeInfo v) == TFloat, WFinite _ <- lo, not (atomlessFloat v) =
      measureIntInterval meta v strictlyBelow lo hi
  where
    cdfStrictlyAt e = toIRInference (unpruned meta) True v e
    strictlyBelow e = do
      let metaSub = unpruned meta
      cdfRes <- toIRInference metaSub True v e
      ptRes <- toIRInference metaSub False v e
      mixSubP (semiringOf meta) (rBranches cdfRes) cdfRes ptRes
measureSet meta v (WInterval lo hi) = do
  let sr = semiringOf meta
  (cdfHi, bcHi) <- cdfAtBound meta v hi
  (cdfLo, bcLo) <- cdfAtBound meta v lo
  -- The CDF difference, let-bound because both the measure and its
  -- impossibility flag read it, and it is two full inference compiles. An
  -- empty runtime intersection shows up as a non-positive linear difference.
  -- In log space the difference ('measureDiffSR') is only defined for a
  -- non-empty interval -- the log of a negative number is not a probability,
  -- and Python's math.log raises on it -- so there the emptiness test reads
  -- the two (let-bound) CDF values instead, and the difference is taken only
  -- under it.
  diffVar <- mkVariable "ivl_mass"
  nonEmpty <- if srLogSpace sr
    then do
      hiVar <- mkVariable "cdf_hi"
      loVar <- mkVariable "cdf_lo"
      let nonEmpty = IROp OpGreaterThan (IRVar hiVar) (IRVar loVar)
      setVariables [ (hiVar, cdfHi), (loVar, cdfLo)
                   , (diffVar, IRIf nonEmpty (measureDiffSR sr (IRVar hiVar) (IRVar loVar)) (srZero sr)) ]
      return nonEmpty
    else do
      setVariables [(diffVar, measureDiffSR sr cdfHi cdfLo)]
      return (IROp OpGreaterThan (IRVar diffVar) (srZero sr))
  let diff = IRVar diffVar
  let clamped = IRIf nonEmpty diff (srZero sr)
  let bc = case (hi, lo) of
        (WFinite _, _) -> bcHi
        (_, WFinite _) -> bcLo
        _              -> const1
  -- An interval that came out empty at runtime carries no possibility.
  return (impossibleWhen (notIR nonEmpty)
            (mkPResult (sealP clamped) dim0 bc constFalseIR))
measureSet meta _ WFull  = return (mass (srOne (semiringOf meta)))
measureSet meta _ WEmpty = return (impossibleP (semiringOf meta))
-- The set's measure minus the removed point's, where the point lies in the
-- set at all (otherwise nothing was removed: the subtrahend is impossible and
-- 'mixWith' drops it). The subtraction is 'mixSubP''s, so dimensions decide
-- it: a continuous set is a mass and the point a density, and the mass wins
-- untouched -- a single point of a continuous variable has measure zero; a
-- discrete point is a mass at the same dim and is subtracted. This is the one
-- rule the InjF 'hasAnyExcept' combinator and the 'IfThenElse' complement also
-- follow, so the letfree and let-bound spellings of a program agree. The
-- point is measured with no change-of-variables factor: when it matters (a
-- density), 'mixWith' discards it anyway. Both operands are compiled in their
-- own scope, the point's under its membership guard, which is what
-- keeps a density at a point outside an interval from being evaluated.
--
-- Both operands of the subtraction are compiled 'unpruned' (see there: a
-- pruned subtrahend inflates the difference). The complement of a point in the
-- whole domain -- the only shape the 'VAnyExcept' sentinel used to express --
-- is measured exactly as that sentinel was ('toIRInference''s
-- marginal-minus-point split). A proper subset minus a point subtracts the
-- point's measure from the set's, both in the ambient semiring like every
-- other world measure.
--
-- The split is 'exceptMeasure''s, which also knows the one complement that is
-- empty (a one-constructor pattern).
measureSet meta v (WExcept WFull p) = do
  let metaSub = unpruned meta
  exceptMeasure meta p (anyMarginal metaSub False v)
    (if isAnyIR p == constFalseIR then measurePoint metaSub v p else toIRInferenceSave metaSub False v p)
-- An interval of an atomless Float minus a point is the interval's measure:
-- the point is a null set, so its density is not compiled at all.
measureSet meta v (WExcept s@(WInterval _ _) _)
  | rType (getTypeInfo v) == TFloat, atomlessFloat v = measureSet meta v s
-- The point may lie in the set in part only. Of a partly known point (@Obj ANY 0.5@
-- minus @Obj Red ANY@) it takes away what they have in common, and of two excepted
-- patterns (@(B ANY, ANY)@ and @(ANY, B ANY)@, a field of each component observed
-- 'Nothing') the second takes away what the first left of it.
measureSet meta v (WExcept s p) | takesPart s = do
  let metaSub = unpruned meta
      (guards, left) = intersectSet (adtDecls meta) s (WPoint p const1)
  sRes <- scopedMeasureSet metaSub v s
  ptO <- scoped (measureSet metaSub v left)
  ptRes <- guardedResult (semiringOf meta) "except_pt" guards ptO
  remainder (semiringOf meta) sRes ptRes
  where takesPart set = case set of
          WPoint _ _ -> True
          WExcept _ _ -> staticallyPartial p
          _ -> False
measureSet meta v (WExcept s p) = do
  let metaSub = unpruned meta
  sRes <- scopedMeasureSet metaSub v s
  let rt = rType (getTypeInfo v)
  ptO <- scoped (measureSet metaSub v (WPoint p const1))
  -- A point that is one of the interval's own bounds (the strict half of a
  -- comparison, 'comparisonWorlds') is a member by construction. Testing it
  -- (@not (p > p)@) put the point's compile under a branch batched mode
  -- cannot split, which refuses a recursive callee there.
  let isOwnBound = case s of
        WInterval lo hi -> any (\b -> b == WFinite p) [lo, hi]
        _ -> False
      guards = [memberGuard rt p s | not isOwnBound]
  ptRes <- guardedResult (semiringOf meta) "except_pt" guards ptO
  remainder (semiringOf meta) sRes ptRes
-- Each side is measured in its own scope and keeps its own bindings, so
-- the untaken side's work sits under the selecting 'IRIf' rather than being
-- hoisted in front of it -- the same reason 'measureWorlds' scopes a world's
-- measure under its guards. It matters here: the point side evaluates a
-- density at the witness value, which is precisely the 'VAny' this choice
-- exists to avoid touching.
--
-- Where a side's bindings are read by more than one field, the choice is bound
-- once as a packed result instead of folding them into every field: a side
-- that is itself a set-witness compile (the x-free factor of
-- @draw x = Normal in if x < 0.0 then (draw y = ...) else 2.0@ measures the
-- inner draw on its point side) was copied four times per nesting level, and
-- the -O0 IR grew ~9x per level (task slow-fuzz-seed-findings-2026-10-06,
-- SharedDrawInvariants seed 825059). The binding still selects with the same
-- 'IRIf', so only the taken side is evaluated; it lands in the caller's
-- scope, which every caller keeps under its own guards.
-- The bound closure ('closeNullExcept') decides only whether a point query at
-- the bound is a member; the set's measure is the interval minus the point's,
-- which is the interval's own for a continuous point. Measuring it once, from
-- the excepted side, keeps one CDF difference rather than two.
measureSet meta v s@(WChoice _ _ b) | isBoundClosure s = measureSet meta v b
measureSet meta v (WChoice c a b) = do
  oa <- scoped (measureSet meta v a)
  ob <- scoped (measureSet meta v b)
  let readers o = length (filter (openReads o) (resultFields (openValue o)))
  -- At most one reading field per side: each side's block goes inline into
  -- the one field that reads it, which copies nothing.
  if readers oa <= 1 && readers ob <= 1
    -- unsafeDistributeBlock: each side's block has at most one reader, so it
    -- is placed once, not copied.
    then return (zipResult (IRIf c) (unsafeDistributeBlock oa) (unsafeDistributeBlock ob))
    else do
      w <- mkVariable "choice"
      setVariables [(w, IRIf c (closeExpr oa packResult) (closeExpr ob packResult))]
      return (unpackResult w)
  where resultFields r = [unP (rProb r), rDim r, rBranches r, rImposs r]

-- | The drawn value's density at a point: a call of the function
-- 'sharePoints' bound for points of its shape, else compiled in place.
measurePoint :: CompilerMetadata -> Expr -> IRExpr -> CompilerMonad PResult
measurePoint meta v p = case [ (f, unpacked, args) | Just (shape, args) <- [pointShape p]
                                                   , SharedPoint cn u shape' f unpacked <- sharedPoints meta
                                                   , cn == chainName (getTypeInfo v), u == isUnpruned meta, shape == shape' ] of
  (f, unpacked, args) : _ -> do
    r <- mkVariable "at_point"
    setVariables [(r, foldl IRApply (IRVar f) (if null args then [const0] else args))]
    return (unpacked r)
  [] -> case pointShape p of
    -- A long part is read at every constructor and branch of the value.
    Just (shape, args) | not (batched (compilerConfig meta)), any ((> maxPathNodes) . irNodeCount) args -> do
      names <- mapM (const (mkVariable "point")) args
      setVariables (zip names args)
      toIRInference meta False v (fillShape shape names)
    _ -> toIRInference meta False v p

-- | Binds the drawn value's density as a function, for every shape of point it
-- would be compiled at again and again (task total-reads-compile-time).
--
-- Every read of a list, an @Either@ or an object of several constructors
-- splits the drawn value into cases, and the cases of all reads meet in a tree
-- of points, each measured by compiling the value at it. Two scenes of two
-- objects compiled a value of 30 nodes 200 times. The points differ in what
-- they read off the observation, not in what they are: a cell of a known head
-- and an open tail, a red object. A compile looks at a point's constructions,
-- wildcards and literals, so those stay as they are ('pointShape'), and one
-- function of the rest serves all points of a shape.
--
-- The functions are bound ahead of the worlds. Nothing of a density is
-- evaluated before a world whose guards hold calls it.
sharePoints :: CompilerMetadata -> Expr -> [WSet] -> CompilerMonad [SharedPoint]
sharePoints meta v sets
  | batched (compilerConfig meta) = return []
  | otherwise = catMaybes <$> mapM bind (nub shapes)
  where
    shapes = [ (u, shape, length args) | (u, p) <- concatMap (measured (isUnpruned meta)) sets, Just (shape, args) <- [pointShape p] ]
    bind key@(u, shape, n)
      | (length (filter (== key) shapes) - 1) * size v < maxCopiedNodes = return Nothing
      | otherwise = do
          args <- mapM (const (mkVariable "point")) [1 .. max 1 n]
          o <- scoped (toIRInference (if u then unpruned meta else meta) False v
                         (fillShape shape (take n args)))
          f <- mkVariable "density"
          setVariables [(f, foldr IRLambda (closeExpr o packResult) args)]
          return (Just (SharedPoint (chainName (getTypeInfo v)) u shape f (unpacked (openValue o))))
    -- A field that is a constant stays one where the function is called.
    unpacked res r = (unpackResult r) { rDim = keep (rDim res) (rDim (unpackResult r)), rImposs = keep (rImposs res) (rImposs (unpackResult r)) }
    keep a b = case a of { IRConst _ -> a; _ -> b }
    size e = 1 + sum (map size (getSubExprs e)) :: Int
    -- The points 'measureSet' compiles the value at, and whether unpruned.
    measured u s = case s of
      WPoint p _ -> [(u, p)]
      WChoice _ _ b | isBoundClosure s -> measured u b
      WChoice _ a b -> measured u a ++ measured u b
      WExcept WFull p -> [(True, p)]
      WExcept (WInterval _ _) _ -> []
      WExcept a p -> (True, p) : measured True a
      _ -> []

-- | Whether densities are compiled whole here, for want of a cutoff or because
-- they are subtracted ('unpruned').
isUnpruned :: CompilerMetadata -> Bool
isUnpruned meta = not (prunes meta) || accProb meta == accProb (unpruned meta)

-- | The longest part of a point that is copied to its uses: a path into the
-- observation, not a choice of several.
maxPathNodes :: Int
maxPathNodes = 12

-- | How many nodes of a drawn value 'sharePoints' leaves copied.
maxCopiedNodes :: Int
maxCopiedNodes = 64

-- | A point as its constructions, wildcards and literals, with placeholders for
-- whatever is read at run time, and those parts in order. Nothing for a set of
-- values in the guise of a point ('VAnyExcept').
pointShape :: IRExpr -> Maybe (IRExpr, [IRExpr])
pointShape point
  | hasAnyExceptExpr point = Nothing
  | otherwise = Just (shape, map under parts)
  where
    (binds, core) = splitPrefix (exposeConstructIR point)
    (shape, parts) = go 0 core
    go i e = case e of
      IRConst _ -> (e, [])
      _ | Just (build, _, fs) <- constructionIR e ->
            let step (n, ss, ps) f = let (s, p) = go n f in (n + length p, ss ++ [s], ps ++ p)
                (_, shapes, inside) = foldl step (i, [], []) fs
            in (build shapes, inside)
      _ -> (IRVar (placeholder i), [e])
    under e = foldr (\(n, b) x -> if freeInIR n x then IRLetIn n b x else x) e binds

-- | A point of a shape, its parts read from variables.
fillShape :: IRExpr -> [Varname] -> IRExpr
fillShape shape names = foldr (\(i, a) -> substIRVar (placeholder i) (IRVar a)) shape (zip [0 ..] names)

placeholder :: Int -> String
placeholder i = "#" ++ show i

-- | A set's measure less that of what is taken out of it ('mixSubP'). Of two measures of
-- one dimension nothing is left where the first is not the greater, and that is
-- impossible, as an empty interval is: the set held nothing else that the draw can be.
-- Two densities of zero say nothing, a tail being possible where it underflows.
remainder :: Semiring -> PResult -> PResult -> CompilerMonad PResult
remainder sr sRes ptRes = do
  whole <- mkVariable "set_mass"
  taken <- mkVariable "taken_mass"
  setVariables [(whole, unP (rProb sRes)), (taken, unP (rProb ptRes))]
  let greater x y = IROp OpGreaterThan x y
      someMass = if rDim sRes == dim0 then constTrueIR
                 else pickIR (foldStatic (IROp OpEq (rDim sRes) dim0)) constTrueIR (greater (IRVar whole) (srZero sr))
      sameDim = if rDim sRes == rDim ptRes then constTrueIR else foldStatic (IROp OpEq (rDim sRes) (rDim ptRes))
      nothingLeft = foldr (\g acc -> pickIR (foldStatic g) acc constFalseIR) (notIR (greater (IRVar whole) (IRVar taken)))
                      [notIR (rImposs ptRes), sameDim, someMass]
  impossibleWhen nothingLeft <$>
    mixSubP sr (rBranches sRes) sRes { rProb = sealP (IRVar whole) } ptRes { rProb = sealP (IRVar taken) }

-- | 'measureSet' in its own scope, its bindings re-attached to the
-- result: inline in the one field that reads them, else bound once
-- ('guardedResult' with no guards) rather than copied into every field.
scopedMeasureSet :: CompilerMetadata -> Expr -> WSet -> CompilerMonad PResult
scopedMeasureSet meta v s = do
  o <- scoped (measureSet meta v s)
  guardedResult (semiringOf meta) "scoped_set" [] o

cdfAtBound :: CompilerMetadata -> Expr -> WBound -> CompilerMonad (IRExpr, IRExpr)
cdfAtBound meta _ WNegInf = return (srZero (semiringOf meta), const1)
cdfAtBound meta _ WPosInf = return (srOne (semiringOf meta), const1)
cdfAtBound meta v (WFinite e) = do
  -- An interval's mass is a CDF difference, so both bounds are 'unpruned'.
  res <- toIRInference (unpruned meta) True v e
  return (unP (rProb res), rBranches res)

-- | The measure of the closed interval @[lo, hi]@ of an Int variable: @P(v <=
-- hi)@ minus @P(v <= lo - 1)@, the endpoints being integers
-- ('comparisonWorlds'). Measuring @CDF(hi) - CDF(lo)@ as the continuous case
-- does is @(lo, hi]@ and drops the atom at @lo@ (task
-- set-witness-int-comparison-boundary-non-strict).
--
-- The two CDFs are whole results, subtracted by 'mixSubP', not raw numbers.
-- An Int variable can hold an atom whose weight is a density: @if x == 0.0
-- then 0 else 2@ with @x@ a Normal, where @x == 0.0@ answers the density at
-- 0 at dim 1. Its CDF at 1 is that density, at dim 1, and @[2, inf]@ is
-- the mass 1 minus a density, which is the mass. The raw difference read the
-- density as a mass and answered 0.601 there. An unbounded end contributes
-- the certain mass (above) or nothing (below; 'mixWith' drops an impossible
-- subtrahend).
--
-- As in the continuous case, an empty interval is impossible: statically for
-- an infinite end on the wrong side, by a bounds test when both ends are
-- finite (the CDFs are evaluated only under it, so log space never takes the
-- log of a negative difference), and when the measure comes out a zero mass.
--
-- @below@ maps the lower end to the mass strictly below it: the CDF at @lo -
-- 1@ for an Int, at the next atom down for a discrete Float ('atomBelow'),
-- and @CDF(lo) - P(v = lo)@ for a Float that may hold atoms nobody listed.
measureIntInterval :: CompilerMetadata -> Expr -> (IRExpr -> CompilerMonad PResult) -> WBound -> WBound -> CompilerMonad PResult
measureIntInterval meta _ _ WPosInf _ = return (impossibleP (semiringOf meta))
measureIntInterval meta _ _ _ WNegInf = return (impossibleP (semiringOf meta))
measureIntInterval meta v below lo hi = do
  let sr = semiringOf meta
  let cdfAt e = toIRInference (unpruned meta) True v e
  o <- scoped $ do
    hiRes <- case hi of
      WFinite e -> cdfAt e
      _         -> return (mass (srOne sr))
    loRes <- case lo of
      WFinite e -> below e
      _         -> return (impossibleP sr)
    let bc = case (hi, lo) of
          (WFinite _, _) -> rBranches hiRes
          (_, WFinite _) -> rBranches loRes
          _              -> const1
    diff <- mixSubP sr bc hiRes loRes
    pVar <- mkVariable "ivl_mass"
    dVar <- mkVariable "ivl_dim"
    setVariables [(pVar, unP (rProb diff)), (dVar, rDim diff)]
    let zeroMass = IRIf (IROp OpEq (IRVar dVar) dim0)
                        (notIR (IROp OpGreaterThan (IRVar pVar) (srZero sr)))
                        constFalseIR
    return (impossibleWhen zeroMass diff { rProb = sealP (IRVar pVar), rDim = IRVar dVar })
  let nonEmpty = [notIR (IROp OpGreaterThan l h) | WFinite l <- [lo], WFinite h <- [hi]]
  closeResult sr "int_ivl" nonEmpty o

-- | Invert the observation @body ∈ target@ into constraint worlds on the bound
-- variable (occurrences @occs@). Nothing when some node on the way is not
-- supported — the caller refuses with a diagnostic.
--
-- Every world it returns is closed under the null-set convention of a
-- continuous variable ('closeNullExcept').
invertToWorlds :: CompilerMetadata -> [ChainName] -> Expr -> WSet -> CompilerMonad (Maybe [World])
invertToWorlds meta occs exprBody target = do
  ws <- invertToWorldsStep meta occs exprBody target
  let closed = case occurrenceType occs exprBody of
        Just TFloat -> map closeWorld <$> ws
        _           -> ws
  traverse (fmap (joinOpenWorlds meta) . groupWorlds meta) closed
  where closeWorld (DrawWorld gs s fs) = DrawWorld gs (closeNullExcept s) fs

-- | Merge the worlds that constrain the bound draw to the same set under the
-- same guards (task budget-zero-exponential-in-nested-enum-ifs). Such worlds
-- differ only in their x-free factors, and measure as
-- @sum_i mu(S) * prod F_i = mu(S) * sum_i prod F_i@: one world whose factor is
-- the mixture ('mixP') of the group's factor products. The set-witness twin of
-- the plan engine's value grouping ('planGroupValues').
--
-- Without it, an @if@ whose condition is a noisy read of the bound draw (@if
-- (if Uniform < 0.1 then not b else b) then .. else ..@) intersects every
-- world of its condition with every world of its arm, and nesting N of them
-- left 2^N worlds over a Boolean @b@ that has only two distinct sets.
--
-- Guards and sets are first folded where they are literal ('foldStatic'): an
-- intersection of two literal points leaves a compatibility guard that is
-- statically True or False. A statically False world is dropped, a
-- statically True guard is dropped; worlds then compare by structure.
--
-- The merged factor is one binding (as 'worldFactorFree''s is), emitted by
-- 'measureWorlds' under the shared guards; a world of one is left alone.
groupWorlds :: CompilerMetadata -> [World] -> CompilerMonad [World]
groupWorlds meta ws = mapM merge (collect (mapMaybe normWorld ws))
  where
    normWorld w@(DrawWorld gs s _)
      | any (== constFalseIR) gs' || s' == WEmpty = Nothing
      | otherwise = Just w { wGuards = gs', wCons = [OnDraw s'] }
      where (gs0, known) = foldl guardGiven ([], []) gs
            s0 = foldSet known s
            gs' = gs0 ++ [ g | let g = heldBy s0, g /= constTrueIR ]
            s' = withoutEmpty s0
    -- Where a choice leaves nothing is a guard of the world.
    heldBy s = case s of
      WEmpty -> constFalseIR
      WChoice c a b -> pickIR c (heldBy a) (heldBy b)
      _ -> constTrueIR
    withoutEmpty s = case s of
      WChoice c a b -> case (withoutEmpty a, withoutEmpty b) of
        (WEmpty, b') -> b'
        (a', WEmpty) -> a'
        (a', b') | a' == b' -> a'
                 | openParts meta, WFull `notElem` [a', b'], Just j <- choosePoint c a' b' -> j
                 | otherwise -> WChoice c a' b'
      _ -> s
    -- Each guard is evaluated where the ones before it hold.
    guardGiven (done, known) g = let g' = foldGiven known g in (done ++ [ g' | g' /= constTrueIR ], known ++ assume g' True)
    groupable w = and [ True | WFactor _ <- wFactors w ] && null [ () | WMass _ <- wFactors w ]
    key (DrawWorld gs s _) = (gs, s)
    -- Grouping in order of first occurrence, so a world list that has nothing
    -- to merge comes back unchanged.
    collect [] = []
    collect (w : rest)
      | groupable w = let (same, others) = span' (\x -> groupable x && key x == key w) rest
                      in (w : same) : collect others
      | otherwise = [w] : collect rest
    span' p xs = (filter p xs, filter (not . p) xs)
    merge [w] = return w
    merge grp@(DrawWorld gs s _ : _) = do
      block <- scoped (do
        prods <- mapM (inline . worldProduct) grp
        foldM (\a b -> mixP sr (IROp OpPlus (rBranches a) (rBranches b)) a b) (head prods) (tail prods))
      fv <- mkVariable "world_group"
      return (DrawWorld gs s [WFactor (openWith [(fv, generateLetInBlock meta block)] (unpackResult fv))])
    merge [] = error "groupWorlds: empty group"
    sr = semiringOf meta
    worldProduct w = case [ o | WFactor o <- wFactors w ] of
      [] -> pure (mass (srOne sr))
      os -> foldl1 (prodP sr) <$> sequenceA os

-- | Two worlds of which one holds where a condition does and the other where it
-- does not, as one world, where their sets are points that may be open
-- ('intersectOpen'). A read of a slot the query may leave open has one world
-- for either case, and k reads would have 2^k (task total-reads-compile-time).
joinOpenWorlds :: CompilerMetadata -> [World] -> [World]
joinOpenWorlds meta
  | openParts meta = go
  | otherwise = id
  where
    go [] = []
    go (w : ws) = case [ (j, before ++ after) | (before, x : after) <- zip (inits ws) (tails ws), Just j <- [joined w x] ] of
      (j, rest) : _ -> go (j : rest)
      [] -> w : go ws
    joined (DrawWorld gs s []) (DrawWorld hs t []) = listToMaybe
      [ DrawWorld (common ++ [ g' | g' <- [pickIR g (conj (filter (/= g) (rest gs))) (conj (filter (/= notIR g) (rest hs)))], g' /= constTrueIR ]) set []
      | g <- gs, notIR g `elem` hs
      , let shared = filter (`elem` hs) gs
            -- A guard may only be safe to evaluate under those before it, so one
            -- that follows a guard the other world lacks stays behind it.
            common = if all (inFront shared) [gs, hs] then shared else map fst (takeWhile (uncurry (==)) (zip gs hs))
            rest = filter (`notElem` common)
      , Just set <- [choosePoint g s t] ]
    joined _ _ = Nothing
    inFront shared gs = take (length shared) gs == shared
    conj = foldr (\g acc -> pickIR g acc constFalseIR) constTrueIR

-- | A choice of two points that may be open as one point, its parts chosen one
-- by one. Nothing where they are of different constructors.
choosePoint :: IRExpr -> WSet -> WSet -> Maybe WSet
choosePoint g s t = do
  OpenPoint c p cov <- openPoint s
  OpenPoint c' p' cov' <- openPoint t
  p'' <- if c == constTrueIR then Just (openedWhen g p') else if c' == constTrueIR then Just (openedWhen (notIR g) p) else choose p p'
  Just (closedPoint (OpenPoint (pickIR g c c') p'' (pickIR g cov cov')))
  where
    choose p p'
      | p == p' = Just p
      | p `elem` holes, isNothing (constructionIR p') = Just (openedTo p g p')
      | p' `elem` holes, isNothing (constructionIR p) = Just (openedTo p' (notIR g) p)
      | otherwise = case (constructionIR p, constructionIR p') of
          (Just (build, c, fs), Just (_, c', fs')) | c == c', length fs == length fs' -> build <$> sequence (zipWith choose fs fs')
          (Nothing, Nothing) -> Just (pickIR g p p')
          _ -> Nothing
    holes = [IRConst VAny, IRConst (VList AnyList)]

-- | 'foldGiven' over a set, each side of a choice under the choice's outcome.
foldSet :: Known -> WSet -> WSet
foldSet known set = case set of
  -- A bound closure is measured from its excepted side whatever its condition says,
  -- so the condition is not decided.
  WChoice _ ivl (WExcept _ p) | isBoundClosure set -> closeNullExcept (WExcept (foldSet known ivl) (foldGiven known p))
  WPoint p c -> WPoint (foldGiven known p) (foldGiven known c)
  WChoice c a b -> case foldGiven known c of
    IRConst (VBool holds) -> foldSet known (if holds then a else b)
    c' -> case (foldSet (assume c' True ++ known) a, foldSet (assume c' False ++ known) b) of
      (a', b') | a' == b' -> a'
               | otherwise -> WChoice c' a' b'
  WExcept s p -> case foldSet known s of
    WEmpty -> WEmpty
    s' -> WExcept s' (foldGiven known p)
  WInterval lo hi -> WInterval (bound lo) (bound hi)
  _ -> set
  where bound b = case b of { WFinite e -> WFinite (foldGiven known e); _ -> b }

-- | The type of the bound variable, read off one of its occurrences.
occurrenceType :: [ChainName] -> Expr -> Maybe RType
occurrenceType occs e = case e of
  Expr ti (Var _) | chainName ti `elem` occs -> Just (rType ti)
  _ -> listToMaybe (mapMaybe (occurrenceType occs) (getSubExprs e))

-- | The null-set convention of a continuous (Float) variable, applied to a
-- constraint set: an interval with one of its own bounds taken out is the
-- interval. Every interval is closed at its bounds ('boundGuards') so that a
-- boundary query answers the density, and removing the bound point is only
-- another spelling of the strict side of the same comparison: @v > 1.0@ is
-- @[1, inf]@ and answers the density at 1, but its negated spelling
-- @not ((v < 1.0) || (v == 1.0))@ came out as @[1, inf]@ minus the point 1
-- and answered impossible there (task
-- null-set-conventions-not-preserved-under-negation). The convention only
-- decides a point query's membership: 'measureSet' measures the closed shape
-- from its excepted side, which for a continuous point is the interval's
-- mass ('mixSubP'). Whether the point is a bound is decided at run time, as a
-- 'WChoice': a bound may be a transported or intersected expression. Like
-- 'boundGuards' it does not ask whether the bound is an atom of a mixed
-- Float variable (@if flip then 1.0 else Normal@), where a closed bound is
-- not a null set (task set-witness-null-set-boundary-conventions).
--
-- A point removed from the inside of an interval, or from the whole domain,
-- stays removed: there it is an event of its own, and @x == 0.0@ meeting the
-- complement of @x == 0.0@ is empty (set-witness/setWitnessContinuousEqualsTwice).
-- Float only: a removed point of a discrete variable is an atom, and a
-- removed point of a composite one may be a whole constructor
-- ('exceptPoint').
--
-- Idempotent: 'invertToWorlds' applies it at every level, so an already
-- closed set is recognised and left alone.
closeNullExcept :: WSet -> WSet
closeNullExcept s | isBoundClosure s = s
closeNullExcept (WExcept s p) = case closeNullExcept s of
  -- A bound closure minus another point: @ivl@ minus @q@ (unless @q@ is a
  -- bound) minus @p@ is @ivl@ minus @p@, closed, minus @q@ under the same
  -- choice. Distributing @p@ over both sides as below re-closed the inner
  -- @ivl@ minus @q@ into the very closure it came from, without end (two
  -- strict comparisons on one Float, task
  -- float-max-over-random-recursive-call-wrong-point-mass).
  bc@(WChoice c a (WExcept _ q)) | isBoundClosure bc ->
    let a' = closeNullExcept (WExcept a p) in WChoice c a' (WExcept a' q)
  WChoice c a b -> WChoice c (closeNullExcept (WExcept a p)) (closeNullExcept (WExcept b p))
  ivl@(WInterval lo hi) | Just c <- boundTest p lo hi -> WChoice c ivl (WExcept ivl p)
  s' -> WExcept s' p
closeNullExcept (WChoice c a b) = WChoice c (closeNullExcept a) (closeNullExcept b)
closeNullExcept s = s

-- | The shape 'closeNullExcept' builds: an interval, or that interval minus
-- the point @p@ unless @p@ is one of its bounds.
isBoundClosure :: WSet -> Bool
isBoundClosure (WChoice c ivl@(WInterval lo hi) (WExcept ivl' p)) =
  ivl `sameIntervalAs` ivl' && Just c == boundTest p lo hi
isBoundClosure _ = False

-- | Is @p@ one of the interval's finite bounds? Nothing when it has none.
boundTest :: IRExpr -> WBound -> WBound -> Maybe IRExpr
boundTest p lo hi = case [IROp OpEq p e | WFinite e <- [lo, hi]] of
  [] -> Nothing
  ts -> Just (foldr1 (IROp OpOr) ts)

sameIntervalAs :: WSet -> WSet -> Bool
sameIntervalAs (WInterval lo1 hi1) (WInterval lo2 hi2) = sameBound lo1 lo2 && sameBound hi1 hi2
  where sameBound WNegInf WNegInf = True
        sameBound WPosInf WPosInf = True
        sameBound (WFinite a) (WFinite b) = a == b
        sameBound _ _ = False
sameIntervalAs _ _ = False

invertToWorldsStep :: CompilerMetadata -> [ChainName] -> Expr -> WSet -> CompilerMonad (Maybe [World])
invertToWorldsStep meta occs exprBody target
  -- x-free subtree: deterministic given scope reduces to a membership test of
  -- its value against the target; anything else draws fresh randomness, which
  -- is independent of the bound draw and so becomes a factor of the world
  -- ('worldFactorFree', task world-residual-factor-delegation).
  | not (subtreeHasOcc occs exprBody) =
      if pType (getTypeInfo exprBody) == Deterministic
        then do
          bIR <- toIRGenerate meta exprBody
          return (Just [DrawWorld [memberGuard (rType (getTypeInfo exprBody)) bIR target] WFull []])
        else worldFactorFree meta exprBody target
-- A continuous or discrete @==@ whose bound-variable operand is not the bare
-- occurrence itself (@exp x == 1.0@, @x + 1.0 == 1.0@) is split here, before
-- 'transportDirect' can see it. The point transport would seed forward
-- chaining at the @==@ node, whose inverse on the False polarity is the
-- 'VAnyExcept' sentinel ("any value other than c") -- and every further
-- inverse step on the way down to the bound variable then applies its own
-- arithmetic and applicability guard to that sentinel (@log@, @b > 0@,
-- @b - 1.0@), which is undefined on a set and crashed both the optimizer and
-- the interpreter (task set-witness-exp-equality-guard-vanyexcept-crash).
-- The bare @x == c@ shape needs no inverse step below the sentinel, so it is
-- left on the path it already answers correctly.
invertToWorldsStep meta occs (Expr _ (InjF (Named "eq") [lop, rop])) target@(WPoint _ _)
  | Just (side, other) <- eqOperands
  , not (isBareOcc side) = equalityWorlds meta occs side other target
  where
    eqOperands
      | subtreeHasOcc occs lop && not (subtreeHasOcc occs rop) && pType (getTypeInfo rop) == Deterministic = Just (lop, rop)
      | subtreeHasOcc occs rop && not (subtreeHasOcc occs lop) && pType (getTypeInfo lop) == Deterministic = Just (rop, lop)
      | otherwise = Nothing
    isBareOcc (Expr ti (Var _)) = chainName ti `elem` occs
    isBareOcc _ = False
-- A constructor test @isC e@ whose operand reaches the bound variable through
-- further inverse steps (@isRed (col (head scene))@) is split the same way, and
-- for the same reason: its inverse on the False polarity is the 'VAnyExcept'
-- sentinel "any value but @C _ ..@", and the steps below it (a field accessor
-- building @Obj sentinel@, @head@ building a list around that) bury it inside a
-- structure no set reads back out. Observed True it is @e@ at the point @C@
-- with every field the wildcard -- the inverse's own True arm -- and observed
-- False the complement of that point ('complementWorlds'). A bare occurrence
-- (@isC x@) keeps the path that already answers it ('witnessSet').
invertToWorldsStep meta occs (Expr _ (InjF (Named name) [side])) target@(WPoint _ _)
  | isConstructorTest (adtDecls meta) name, hasAnyExcept (adtDecls meta) name
  , subtreeHasOcc occs side, not (isBareOcc side)
  , FPair _ [FDecl {body = IRIf _ pos (IRConst (VAnyExcept _))}] <- lookupFPair (adtDecls meta) name =
      complementWorlds meta occs side pos target
  where
    isBareOcc (Expr ti (Var _)) = chainName ti `elem` occs
    isBareOcc _ = False
-- A total field read (@a t@) whose 'Nothing' is a failed test in the same way,
-- the type having several other constructors. At @Just x@ it is @side@ at the
-- point @A x@, at 'Nothing' the complement of @A ANY@.
invertToWorldsStep meta occs (Expr _ (InjF (Named name) [side])) (WPoint s c)
  | isJust (partialRead (adtDecls meta) name)
  , subtreeHasOcc occs side, not (isBareOcc side)
  , FPair _ [FDecl {inputVars = [m], body = IRIf _ pos (IRConst (VAnyExcept [none]))}] <- lookupFPair (adtDecls meta) name = do
      found <- invertToWorlds meta occs side (WPoint (substIRVar m s pos) c)
      other <- complementWorlds meta occs side none (WPoint (IRConst (VBool False)) const1)
      let isAny = IRUnaryOp OpIsAny s
          answered yes = IRIf isAny constFalseIR (if yes then IRDestruct AcIsRight s else notIR (IRDestruct AcIsRight s))
      return $ (\ws ws' -> DrawWorld [isAny] WFull [] : map (addGuard (answered True)) ws ++ map (addGuard (answered False)) ws') <$> found <*> other
  where
    isBareOcc (Expr ti (Var _)) = chainName ti `elem` occs
    isBareOcc _ = False
invertToWorldsStep meta occs exprBody target = do
  direct <- transportDirect meta occs exprBody target
  case direct of
    Just ws -> return (Just ws)
    Nothing -> case exprBody of
      Expr _ (IfThenElse c t e)
        | not (subtreeHasOcc occs c) && pType (getTypeInfo c) == Deterministic -> do
            g <- toIRGenerate meta c
            wsT <- invertToWorlds meta occs t target
            wsE <- invertToWorlds meta occs e target
            case (wsT, wsE) of
              (Just ts, Just es) -> return (Just (map (addGuard g) ts ++ map (addGuard (IRUnaryOp OpNot g)) es))
              _ -> return Nothing
        | otherwise -> do
            -- the condition constrains the same draw: case split and intersect.
            -- An x-free condition that draws fresh randomness takes the same
            -- split: each polarity inverts through the x-free clause into one
            -- unconstrained world carrying P(c = polarity) as its factor
            -- ('worldFactorFree'), so the arms are weighted by the condition's
            -- two masses -- the set-witness twin of 'planFactorBool'.
            cT <- invertToWorlds meta occs c (WPoint constTrueIR const1)
            cF <- invertToWorlds meta occs c (WPoint (IRConst (VBool False)) const1)
            wsT <- invertToWorlds meta occs t target
            wsE <- invertToWorlds meta occs e target
            case (cT, cF, wsT, wsE) of
              (Just cts, Just cfs, Just ts, Just es) ->
                return (Just (meetWorlds meta cts ts
                           ++ meetWorlds meta cfs es))
              _ -> return Nothing
      Expr _ (InjF (Named "lt") [lop, rop]) -> comparisonWorlds meta occs False lop rop target
      Expr _ (InjF (Named "gt") [lop, rop]) -> comparisonWorlds meta occs True lop rop target
      -- Boolean connectives: invert each leaf at both canonical polarities
      -- (via 'invertBoolToWorlds', which is exactly the device the
      -- IfThenElse condition case above already uses on itself), then
      -- recombine. 'and'/'or' observed at their "natural" polarity (and+True,
      -- or+False) are a plain intersection; the other polarity needs the
      -- disjoint decomposition from the task sketch --
      -- not(a&&b) = not(a) or (a&&not(b)), a||b = a or (not(a)&&b) -- so the
      -- two (generally overlapping) sets of worlds are never both measured.
      -- 'not' just swaps which list is which. Mirrors 'planInvert's
      -- "not"/"and"/"or" cases, the plan-guided engine's analogous fold over
      -- (True-worlds, False-worlds) pairs.
      Expr _ (InjF (Named "not") [a]) -> do
        ab <- invertBoolToWorlds meta occs a
        return (case ab of
          Just (at, af) -> Just (boolWorlds target af at)
          Nothing       -> Nothing)
      Expr _ (InjF (Named "and") [a, b]) -> do
        ab <- invertBoolToWorlds meta occs a
        bb <- invertBoolToWorlds meta occs b
        case (ab, bb) of
          (Just (at, af), Just (bt, bf)) ->
            let tw = meetWorlds meta at bt
                fw = af ++ meetWorlds meta at bf
            in return (Just (boolWorlds target tw fw))
          _ -> return Nothing
      Expr _ (InjF (Named "or") [a, b]) -> do
        ab <- invertBoolToWorlds meta occs a
        bb <- invertBoolToWorlds meta occs b
        case (ab, bb) of
          (Just (at, af), Just (bt, bf)) ->
            let tw = at ++ meetWorlds meta af bt
                fw = meetWorlds meta af bf
            in return (Just (boolWorlds target tw fw))
          _ -> return Nothing
      Expr _ (InjF (Named "TCons") [pa, pb]) -> case target of
        WPoint s _ -> do
          wsA <- invertToWorlds meta occs pa (WPoint (IRDestruct AcFst s) const1)
          wsB <- invertToWorlds meta occs pb (WPoint (IRDestruct AcSnd s) const1)
          case (wsA, wsB) of
            (Just as, Just bs) -> return (Just (meetWorlds meta as bs))
            _ -> return Nothing
        -- a multivariate CDF over correlated components is not defined here
        _ -> return Nothing
      -- Nested let (`let y = e in b`, which the parser desugars to this Apply
      -- of a literal lambda): invert in two stages (task
      -- set-witness-nested-let-classifier). Every structural case above only
      -- fires when it sits DIRECTLY under the bound let, so an intermediate
      -- named binding between the random source and the comparison that
      -- constrains it -- `let x = Normal in let y = x + 1.0 in if y > 0.0 ...`,
      -- even the trivial rename `let y = x in ...` -- used to fall to the
      -- catch-all. The occurrence of x sits in `e`, so `e` is never x-free and
      -- the deterministic-given-scope admission cannot apply; the fix is to
      -- invert THROUGH the binding rather than to look past it.
      -- An inner binding the body reads once, not under a function value
      -- ('readOnceInPlace'), where x is in the body (with or without `e`):
      -- the read has the value's own law, so the body is inverted with the
      -- value in place, as 'worldsShape' walks it (task
      -- dispatch-on-law-certificates). The two-stage inversion below keeps
      -- the case of x in `e` alone.
      Expr _ (Apply (Expr _ (Lambda y b)) e)
        | subtreeHasOcc occs b, entersInPlace isValue y e b ->
            invertToWorlds meta occs (enterInPlace isValue exprBody) target
      Expr _ (Apply (Expr lamTI (Lambda y b)) e)
        -- x in `e` only. With x in `b` as well, x-sets from `e` and y-sets
        -- from `b` would have to be mixed in one intersection, and with x in
        -- `b` alone the worlds on `b` would reference the inner binding's
        -- value, which is not in scope where the worlds are measured; both
        -- keep today's refusal.
        | subtreeHasOcc occs e && not (subtreeHasOcc occs b) -> do
            -- The lambda is literal, so its own chain name is the key (no
            -- 'equivalentLambda' resolution of a Var to a top-level function
            -- is involved).
            let occsY = fromMaybe [] (Map.lookup (chainName lamTI) (lambdaVarOccurrences (fcData meta)))
            twoStage <- invertThroughBinding meta occs occsY b e target
            -- Where the two stages do not invert (a body projecting the
            -- bound pair, @draw v = (x, 0.0) in fst v@), a binding read in
            -- place is entered in place, as 'worldsShape' falls back to.
            case twoStage of
              Nothing | entersInPlace isValue y e b -> invertToWorlds meta occs (enterInPlace isValue exprBody) target
              _ -> return twoStage
      -- A call -- of a named function, a function parameter, a let-bound
      -- lambda -- is the same binding as a @let@ (task
      -- binding-resolver-one-application-rule): the observation is inverted
      -- through the callee's body onto its parameter, then through the
      -- argument onto x. 'callBindingAt' resolves which parameter x reaches
      -- and binds the others.
      Expr _ (Apply _ _) -> do
        cb <- callBindingAt meta occs exprBody
        case cb of
          Nothing -> return Nothing
          Just (meta', occsY, b, e) -> invertThroughBinding meta' occs occsY b e target
      -- A projection of a literal pair is that field, in distribution: the
      -- other field's value is discarded, so its randomness marginalises to
      -- one and its reads of x constrain nothing. Reached only where the
      -- whole subtree did not transport ('transportDirect' has no interval
      -- step through @fst@, and none for several occurrences). An inner
      -- binding read in place that holds the pair is entered first
      -- ('enterInPlace'), as 'worldsShape' does.
      Expr _ (InjF (Named "fst") [p])
        | Expr _ (InjF (Named "TCons") [a, _]) <- enterInPlace isValue p -> invertToWorlds meta occs a target
      Expr _ (InjF (Named "snd") [p])
        | Expr _ (InjF (Named "TCons") [_, b]) <- enterInPlace isValue p -> invertToWorlds meta occs b target
      Expr _ (InjF (Named op) args)
        | op `notElem` structuralInjFs, not (isFieldConstructor (adtDecls meta) op)
        , [a] <- filter (subtreeHasOcc occs) args
        , all (\o -> subtreeHasOcc occs o || pType (getTypeInfo o) == Deterministic) args
        -> invertThroughStep meta occs exprBody a target
      _ -> return Nothing
  where
    -- The variables an inner binding may alias and be entered in place at
    -- every read, as 'worldsShape' enters it ('entersInPlace').
    isValue = valueVar (WorldsCtx (fcData meta) (adtDecls meta) (functions (compilingProgram meta)) permissiveDet)

-- | The InjFs 'invertToWorldsStep' and 'worldsShape' invert structurally
-- rather than as one step of a transport.
structuralInjFs :: [String]
structuralInjFs = ["eq", "lt", "gt", "not", "and", "or", "TCons"]

-- | One InjF step @f (.., a, ..)@ whose operand @a@ alone reads x (@occs@)
-- but does not transport as a whole -- an @if@-mixture, several occurrences
-- -- wrapped in an invertible step: @(if x < 0.0 then 0.0 - x else x) +
-- 0.0@. The step is the binding @let y = a in f (.., y, ..)@ without the
-- @let@: the observation is transported through the step alone, seeded at
-- the node and stopping at @a@ ('transportDirect' with @a@ in the variable's
-- role, so a point picks up the step's change of variables and an interval
-- the step's direction), and each resulting set is the target for inverting
-- @a@ onto x ('invertOntoValue'). Field constructors are not steps here: their
-- inverse consults no sibling field, which a residue factor at a bare
-- occurrence makes up for ('residueFactor'), not at an operand.
invertThroughStep :: CompilerMetadata -> [ChainName] -> Expr -> Expr -> WSet -> CompilerMonad (Maybe [World])
invertThroughStep meta occs stepNode a target = do
  ws <- transportDirect meta [chainName (getTypeInfo a)] stepNode target
  maybe (return Nothing) (invertOntoValue meta occs a) ws

-- | The two-stage inversion through one binding of @y@ to @e@ over body @b@,
-- with x (@occs@) in @e@ only (task set-witness-nested-let-classifier): the
-- observation is inverted onto y's occurrences @occsY@ in @b@, and each
-- resulting y-set is the target for inverting @e@ onto x.
invertThroughBinding :: CompilerMetadata -> [ChainName] -> [ChainName] -> Expr -> Expr -> WSet -> CompilerMonad (Maybe [World])
invertThroughBinding meta occs occsY b e target = do
            -- Stage 1: invert the body onto y, using y's own occurrence list
            -- exactly as 'setWitnessApply' does for the outer variable. Every
            -- structural case -- if-splits, comparisons,
            -- connectives, tuples, multiple occurrences of y -- works here
            -- unchanged; a dead y makes `b` y-free and reduces to the
            -- membership test of a deterministic body.
            wsY <- invertToWorlds meta occsY b target
            maybe (return Nothing) (invertOntoValue meta occs e) wsY

-- | Stage 2 of 'invertThroughBinding': each world's set on the value of @e@
-- (the bound value of an inner binding, or the operand of an 'InjF' step,
-- 'invertThroughStep') becomes the target for inverting @e@ onto x
-- (@occs@).
invertOntoValue :: CompilerMetadata -> [ChainName] -> Expr -> [World] -> CompilerMonad (Maybe [World])
invertOntoValue meta occs e ys = do
                -- Stage 2: each y-set is the target for inverting `e` onto x.
                -- 'invertToWorlds' takes an arbitrary target set, so an
                -- interval on y becomes an interval on x through
                -- 'transportDirect''s existing monotone transport (decreasing
                -- case included) and a point on y through its point transport,
                -- whose change-of-variables factor composes with the one the
                -- y-world already carries (chain rule). Stage-1 guards only
                -- arise from y-free deterministic subtrees or the target, so
                -- they never mention y's value and need no rebinding.
                -- A 'WFull'/'WEmpty' y-set says nothing about y's value, hence
                -- nothing about x's, and `e` is not consulted at all
                -- ('transportDirect' has no case for those targets). A
                -- fresh-randomness `e` is refused where a single let refuses
                -- it: 'transportDirect' finds no seeded inverse through the
                -- extra draw.
                let through gY fY setY = case setY of
                      WFull  -> return (Just [DrawWorld gY WFull fY])
                      WEmpty -> return (Just [DrawWorld gY WEmpty fY])
                      -- A runtime choice of y-set -- what every point
                      -- constraint meeting an interval constraint produces
                      -- ('pointInInterval'), i.e. the `if y > 0.0 then right
                      -- y else left ()` shape -- transports side by side.
                      -- Since a LIST of worlds is returned here, the choice
                      -- becomes two mutually exclusive guard groups rather
                      -- than a 'WChoice' on x: a side may transport to
                      -- several worlds, and there is no single 'WSet' to put
                      -- those into. 'guardP' nests a world's guards in list
                      -- order, so this measures the same as 'measureSet''s
                      -- 'IRIf c' over the two sides -- provided the choice
                      -- condition sits AFTER the y-guards (it reads the
                      -- witness value, e.g. @isAny (fromRight s)@, which is
                      -- only safe to evaluate once the applicability guard
                      -- @isRight s@ among them has held) and BEFORE the
                      -- x-guards (whose transport of that same value is only
                      -- meaningful on the chosen side).
                      -- A bound closure ('closeNullExcept') is one set
                      -- whose choice only decides a point query's
                      -- membership; it is measured from its excepted side.
                      -- Split like any choice, its closed side carried a
                      -- strict comparison's bound atom onto x as a member
                      -- (task float-max-over-random-recursive-call-wrong-point-mass).
                      -- The excepted side transports, and x's own inversion
                      -- closes it again.
                      WChoice _ _ sb | isBoundClosure setY -> through gY fY sb
                      WChoice c sa sb -> do
                        wa <- through (gY ++ [c]) fY sa
                        wb <- through (gY ++ [notIR c]) fY sb
                        return ((++) <$> wa <*> wb)
                      -- An alias, @y = x@: the y-set is the x-set, whatever
                      -- its shape (a point transport has no case for an
                      -- exclusion set, which an @==@ observed False makes).
                      _ | Expr eTI (Var _) <- e, chainName eTI `elem` occs ->
                            return (Just [DrawWorld gY setY fY])
                      -- Any value of @s@ but the point: @case col o of { Just x ->
                      -- isRed x; .. }@ observed False leaves @Just ANY@ minus @Just Red@.
                      WExcept s p | notInterval s -> do
                        whole <- onto gY fY setY
                        case whole of
                          Just _ -> return whole
                          Nothing -> do
                            inside <- through gY fY s
                            other <- complementWorlds meta occs e p (WPoint constFalseIR const1)
                            return (meetWorlds meta <$> inside <*> other)
                      _ -> onto gY fY setY
                    onto gY fY setY = do
                        wsX <- invertToWorlds meta occs e setY
                        -- A y-world's residue factors read y at its observed
                        -- value, a function of the sample alone, so they
                        -- carry over to the x-worlds unchanged.
                        return (map (\(DrawWorld gX setX fX) -> DrawWorld (gY ++ gX) setX (fY ++ fX)) <$> wsX)
                    notInterval s = case s of { WInterval _ _ -> False; _ -> True }
                xs <- forM ys $ \(DrawWorld gY setY fY) -> through gY fY setY
                -- The y-worlds partition the observation and each one's
                -- x-worlds partition that y-set's preimage, so the result is
                -- their union with guards concatenated -- the same rule the
                -- 'TCons' and if-condition cases use.
                return (concat <$> sequence xs)

-- | The binding a set-witness traversal enters at a call node @node@ whose
-- value x (@occs@) reaches through exactly one argument: the metadata with
-- every other parameter bound (each renamed to a fresh variable let-bound to
-- its argument, which must be deterministic given scope, or unread), the bound
-- parameter's occurrences, the callee body, and the argument x flows through.
--
-- A saturated call of a top-level function binds whichever parameter x
-- reaches, in any position. A recursive callee is declined: entering its body
-- would meet the call again, and the traversal would not terminate. Any other
-- callee is resolved as one application ('resolveBinding') and taken when its
-- body is meaningful in this scope and x is in the argument only.
callBindingAt :: CompilerMetadata -> [ChainName] -> Expr -> CompilerMonad (Maybe (CompilerMetadata, [ChainName], Expr, Expr))
callBindingAt meta occs callNode
  | (Expr _ (Var f), args@(_:_)) <- flattenApplySpine callNode
  , Just decl <- lookup f fs
  , let lams = lambdaSpine decl
  , length lams == length args
  , not (isRecursiveFunction (compilingProgram meta) f)
  , [k] <- [ i | (i, a) <- zip [0 :: Int ..] args, subtreeHasOcc occs a ]
  -- An argument the callee never reads says nothing, whatever it draws.
  , let isRead i = snd (lams !! i) `elem` freeVarsExpr (finalBody decl)
  , and [ pType (getTypeInfo a) == Deterministic | (i, a) <- zip [0..] args, i /= k, isRead i ]
  = do
      let calleeBody = finalBody decl
          (lamK, pK) = lams !! k
          others = [ (p, a) | (i, (_, p), a) <- zip3 [0..] lams args, i /= k, isRead i ]
      renames <- forM others $ \(p, a) -> do
        fresh <- mkVariable p
        aIR <- toIRGenerate meta a
        setVariables [(fresh, aIR)]
        return (p, fresh, rType (getTypeInfo a))
      let meta' = enteredScope calleeBody [ (p, fresh) | (p, fresh, _) <- renames ]
                    (bindRenamed meta [ (fresh, rty, a) | ((_, a), (_, fresh, rty)) <- zip others renames ])
          freshNames = [ fresh | (_, fresh, _) <- renames ]
          calleeBody' = reinferRecovered meta' freshNames
                    (foldr (\(p, fresh, _) -> renameFreeVar p fresh) calleeBody renames)
          occsK = fromMaybe [] (Map.lookup lamK (lambdaVarOccurrences (fcData meta)))
      -- A later parameter of the same name shadows this one in the body.
      if pK `elem` [ p | (_, p) <- drop (k + 1) lams ] then return Nothing
        else return (Just (meta', occsK, calleeBody', args !! k))
  -- A function parameter bound to a lambda this compile can see.
  | Expr _ (Apply (Expr _ (Var g)) e) <- callNode
  , Just (Expr lamTI (Lambda y lamBody)) <- lookup g (boundLambdas meta)
  , readsOnlyScope meta [y] lamBody
  = return (Just (meta, fromMaybe [] (Map.lookup (chainName lamTI) (lambdaVarOccurrences (fcData meta))), lamBody, e))
  | Expr _ (Apply l e) <- callNode
  , isJust (Map.lookup (chainName (getTypeInfo l)) (chainNameInfo (fcData meta)))
  , Just (_, LambdaInfo{}, _) <- findEquivalentExpression (fcData meta) (chainName (getTypeInfo l))
  , not (subtreeHasOcc occs l)
  , let b = resolveBinding meta l e
  , bindInline b
  = return (Just (meta, bindOccs b, bindBody b, e))
  | otherwise = return Nothing
  where
    fs = functions (compilingProgram meta)
    lambdaSpine (Expr ti (Lambda p b)) = (chainName ti, p) : lambdaSpine b
    lambdaSpine _ = []
    finalBody (Expr _ (Lambda _ b)) = finalBody b
    finalBody e = e

-- | Point/interval transport of a whole subtree onto its single occurrence of
-- the bound variable, via forward chaining seeded at the subtree root. Only
-- fires for exactly one occurrence: with several, a point inversion through
-- one of them would silently drop the others' constraints — the structural
-- cases above split those instead.
--
-- One occurrence is not enough for the transport to carry the whole
-- observation, though. Every step of the inverse path consumes its sibling
-- operands as premises (`x + c` is inverted as `s - c`), EXCEPT a field
-- constructor's: the deconstructing inverse of `(x, e)` is `fst s`, and `e`
-- is never looked at -- so `(x, 1.0)` observed at `(0.7, 0.0)` transported
-- to `x = 0.7` with full density, and `(s, Normal)` lost the sibling's
-- density altogether (task set-witness-transport-drops-sibling-field-
-- constraint). A spine that crosses a field constructor therefore also
-- carries the subtree's residue as a world factor: the subtree compiled
-- against the same target with the bound variable fixed at its witness
-- ('residueFactor'), which is the point-witness path's body-factor fold
-- applied per world. For a residue that is deterministic given the witness
-- that factor is the missing consistency indicator (dim 0); for one that
-- draws fresh randomness it is the sibling's own density (dims add). The
-- factor is omitted where no field constructor (or call, 'isNamedCallNode')
-- is crossed, because there
-- the inverse path already consumed every sibling and the indicator would
-- be an always-true tautology on every transported subtree in the corpus.
transportDirect :: CompilerMetadata -> [ChainName] -> Expr -> WSet -> CompilerMonad (Maybe [World])
transportDirect meta occs exprBody target = case filter (`elem` occs) (subtreeCNs exprBody) of
  -- Listed as often as it is read: a binding entered in place ('enterInPlace') puts one
  -- occurrence, under one name, at each of its reads.
  [occ] -> case target of
    WPoint s c0 -> case toMergedSeededInvExpr (fcData meta) (adtDecls meta) bodyCN [ v | isJust (lookup (occRType occ) anyScalar), v <- boundValuesOn occ ] occ of
      Nothing -> return Nothing
      -- One occurrence, but in the value of an alias or in a helper's argument, which
      -- is read more than once there: the binding is entered instead
      -- ('invertThroughBinding'), which intersects its reads.
      Just _ | any (missesARead (fcData meta) (adtDecls meta) bodyCN) (boundValuesOn occ) -> return Nothing
      Just InvChain{invValue = g0, invCoV = cov0, invGuard = guard0, invReadsAny = ra0, invFree = free0} -> do
        g     <- pruneDeadLetIns <$> materializeAnchors meta g0
        cov   <- pruneDeadLetIns <$> materializeAnchors meta cov0
        let (plainGuard, singular0) = splitGuard guard0
        guard <- pruneDeadLetIns <$> materializeAnchors meta plainGuard
        singular <- mapM (fmap pruneDeadLetIns . materializeAnchors meta) singular0
        ra    <- pruneDeadLetIns <$> materializeAnchors meta ra0
        let applyTo e arg = IRApply (IRLambda bodyCN e) arg
        -- A step of the chain reading a marginal wildcard ('invReadsAny'):
        -- @x + 0.0@ observed at ANY. The step has no value to compute -- its
        -- arithmetic on the wildcard was a raw type error (@Minus (VAny, 0.0)@,
        -- or the comparison of a condition evaluated at the witness) -- and
        -- the observation says nothing about the bound variable through this
        -- occurrence: the set is 'WFull', as the bare @x@ in the same slot
        -- recovers the wildcard itself, and no guard, value or change of
        -- variables of the chain is evaluated on that side. The world's
        -- domain guard holds there, as the point-witness fold's does
        -- ('pointInvert'). Task any-slot-through-injf-inverse-reaches-condition.
        -- Decided statically where the target is a literal (an if's
        -- canonical True/False target): no wildcard there, and the set keeps
        -- the shape its consumers match on.
        let readsAny = case foldWildcardTest (substIRVar bodyCN s ra) of
              IRConst (VBool False) -> Nothing
              r -> Just r
            unlessAny e = maybe e (\r -> IRIf r constTrueIR e) readsAny
            wildcardSide set = maybe set (\r -> WChoice r WFull set) readsAny
            wildValue rt v = maybe v (\r -> IRIf r (IRConst (anyOfType rt)) v) readsAny
        -- Nor does the observation say anything through a product with a zero
        -- factor ('invFree'): the set is everything there too, and the residue
        -- is the same at any value.
        free1 <- pruneDeadLetIns <$> materializeAnchors meta free0
        let free = case (lookup (occRType occ) anyScalar, free1) of
              (Just w, f) | f /= constFalseIR -> Just (w, applyTo f s)
              _ -> Nothing
            whereFree e e' = maybe e' (\(w, f) -> IRIf f (e w) e') free
        -- The inversion may pass through a deconstructing InjF (e.g.
        -- fromLeft/fromRight) only applicable on one arm; fold that as an
        -- extra world guard so measureWorlds zeroes this world instead of
        -- evaluating the (crashing on the wrong arm) point value -- see
        -- observe-partials-umbrella N1b.
        -- Substitute eagerly (rather than leaving an IRApply/IRLambda shell
        -- for the interpreter to beta-reduce at runtime) so the witness value
        -- is a genuinely literal expression -- e.g. @IRConstruct TgTuple
        -- [IRDestruct AcFst sample, IRConst VAny]@ rather than that same tree hidden behind an
        -- application -- for 'mergeWitnessValue' (see 'intersectSet') to
        -- pattern-match on directly when this witness is later intersected
        -- with another occurrence's.
        -- Undetermined for want of a factor other than zero ('splitGuard'),
        -- the value is the refusal, and the world stands for it to be read.
        let undetermined e e' = maybe e' (\t -> IRIf (applyTo t s) e e') singular
            point = undetermined singularError (substIRVar bodyCN s g)
            value = whereFree id point
        factors <- case pathToCN occ exprBody of
          Just spine@(_:_)
            | any (\n -> isFieldCtorNode meta n || isNamedCallNode n || letHidesField meta n) (init spine)
            , Expr occTI (Var boundName) <- last spine -> do
                f <- residueFactor meta exprBody boundName (rType occTI) (wildValue (rType occTI) value) s
                return [f]
          _ -> return []
        -- A path through an '==' (or constructor test) observed False
        -- recovers "any value but this one" as a 'VAnyExcept' sentinel.
        -- 'witnessSet' turns the shapes it recognises into an exclusion set;
        -- one it does not stays a point world, which measured the sentinel as
        -- a point (@w@ through @draw v = w in v == 1@ at False answered 0).
        -- That transport is declined: the structural cases invert through
        -- the binding instead.
        --
        -- The residue factor is the subtree compiled with the bound variable
        -- fixed at 'value', so it, too, is only defined where the witness is
        -- a point. With an exclusion set on the other side, it bound the
        -- variable to the sentinel itself, which no backend can render
        -- (@draw v = Normal in if True then (0.0, v == 1.0) else (0.0, True)@;
        -- task slow-fuzz-seed-findings-2026-10-06, BackendsAgree seed 801831).
        -- Measuring the set against a residue would take the complement of a
        -- product, which 'equalityWorlds' declines for the same reason.
        case witnessSet point (IROp OpMult c0 (applyTo cov s)) of
          WPoint v _ | hasAnyExceptExpr v -> return Nothing
          _ | not (null factors), hasAnyExceptExpr value -> return Nothing
          set -> return (Just [DrawWorld [unlessAny (whereFree (const constTrueIR) (undetermined constTrueIR (applyTo guard s)))]
                                         (wildcardSide (maybe set (\(_, f) -> WChoice f WFull set) free)) factors])
    WInterval lo hi -> transportInterval occ lo hi (const id)
    -- The strict half of a comparison on a Float side ('comparisonWorlds'):
    -- an interval minus its own bound. The removed point is transported by
    -- the same monotone inverse as the bound, so it stays that interval's
    -- bound.
    WExcept (WInterval lo hi) p -> transportInterval occ lo hi (\g s' -> WExcept s' (IRApply (IRLambda bodyCN g) p))
    _ -> return Nothing
  _ -> return Nothing
  where
    bodyCN = chainName (getTypeInfo exprBody)
    occRType occ = maybe TUnit (rType . getTypeInfo . last) (pathToCN occ exprBody)
    -- The arguments of the applications on the way to the occurrence, where it is in them.
    boundValuesOn occ = case pathToCN occ exprBody of
      Just spine -> [ chainName (getTypeInfo arg) | (Expr _ (Apply _ arg), next) <- zip spine (drop 1 spine), chainName (getTypeInfo arg) == chainName (getTypeInfo next) ]
      Nothing -> []
    transportInterval occ lo hi wrap = case toSeededMonotoneInvExpr (fcData meta) (adtDecls meta) bodyCN occ of
      Nothing -> return Nothing
      Just (g0, dir) -> do
        g <- pruneDeadLetIns <$> materializeAnchors meta g0
        let tr (WFinite e) = WFinite (IRApply (IRLambda bodyCN g) e)
            tr b = b
        -- a decreasing inverse swaps the endpoints, infinities included
        let flipInf WNegInf = WPosInf
            flipInf WPosInf = WNegInf
            flipInf b = b
        let (lo', hi') = case dir of
              MonInc -> (tr lo, tr hi)
              MonDec -> (flipInf (tr hi), flipInf (tr lo))
        -- No residue factor: the monotone table has no field-constructor
        -- step, so an interval never transports through one.
        return (Just [DrawWorld [] (wrap g (WInterval lo' hi')) []])

-- | Folds a wildcard test ('invReadsAny' applied to a target) as far as its
-- literals decide it: 'OpIsAny' of a constant, a negated literal, a projection of a constant
-- tuple, an 'IRIf' on a constant, a let of a constant.
foldWildcardTest :: IRExpr -> IRExpr
foldWildcardTest = pruneDeadLetIns . irMap step
  where
    step e = case e of
      IRUnaryOp OpIsAny (IRConst v) -> IRConst (VBool (isHole v))
      IRDestruct AcFst (IRConst (VTuple a _)) -> IRConst a
      IRDestruct AcSnd (IRConst (VTuple _ b)) -> IRConst b
      IRDestruct AcFst (IRConstruct TgTuple [a, _]) -> a
      IRDestruct AcSnd (IRConstruct TgTuple [_, b]) -> b
      IRUnaryOp OpNot (IRConst (VBool b)) -> IRConst (VBool (not b))
      IRIf (IRConst (VBool b)) t f -> if b then t else f
      IRLetIn n _ b@(IRConst _) | not (freeInIR n b) -> b
      -- A constant side operand (@==@'s compared value) is let-bound.
      IRLetIn n c b | literalTree c -> foldWildcardTest (substIRVar n c b)
      _ -> e
    literalTree e = case e of
      IRConst _ -> True
      IRConstruct TgTuple fs -> all literalTree fs
      _ -> False
    isHole VAny = True
    isHole (VList AnyList) = True
    isHole _ = False

-- | The nodes from @e@'s root down to (and including) the node carrying chain
-- name @cn@, root first; Nothing when no node in @e@ carries it.
pathToCN :: ChainName -> Expr -> Maybe [Expr]
pathToCN cn e
  | chainName (getTypeInfo e) == cn = Just [e]
  | otherwise = listToMaybe (mapMaybe (fmap (e :) . pathToCN cn) (getSubExprs e))

-- | Is this node a multi-field constructor application (tuple, cons, user
-- ADT constructor)? These are the InjFs whose inverse for one field is
-- deconstructing -- it reads the sample's projection and consults no sibling
-- field -- so they are exactly the steps a point transport can pass through
-- while dropping constraints ('transportDirect').
isFieldCtorNode :: CompilerMetadata -> Expr -> Bool
isFieldCtorNode meta (Expr _ (InjF (Named n) _)) = isFieldConstructor (adtDecls meta) n
isFieldCtorNode _ _ = False

-- | A @let@ (an application of a lambda in place) whose bound variable reaches a
-- field constructor in its body. A spine down to an occurrence in the bound
-- value is inverted through that body by forward chaining, which crosses its
-- field constructors just as a syntactic one would: @draw y = x in (y, y +
-- 1.0)@ is inverted onto @x@ as @fst s@, and the second field was dropped
-- (found once a named helper with such a body reached this engine, task
-- binding-resolver-one-application-rule).
letHidesField :: CompilerMetadata -> Expr -> Bool
letHidesField meta (Expr _ (Apply (Expr _ (Lambda y b)) _)) =
  occursUnderFieldCtor (adtDecls meta) y b || any isNamedCallNode (universeExpr b)
  where universeExpr e = e : concatMap universeExpr (getSubExprs e)
letHidesField _ _ = False

-- | An application whose callee is not a literal lambda: a call of a named (or
-- otherwise resolved) function. Forward chaining inverts through such a call
-- by a per-invocation tagged copy of the callee's body, which crosses that
-- body's field constructors just as a syntactic one would -- `h x` with
-- `h x = (x, 1.0)` is inverted as `fst s` -- so a spine through one carries
-- the same residue factor (task named-function-list-head-witness-not-recovered).
isNamedCallNode :: Expr -> Bool
isNamedCallNode (Expr _ (Apply (Expr _ (Lambda {})) _)) = False
isNamedCallNode (Expr _ (Apply _ _)) = True
isNamedCallNode _ = False

-- | The residue factor of a transported subtree: @subtree@ compiled as an
-- ordinary point observation against @target@, with the bound variable
-- @boundName@ fixed at its transported witness @value@. The variable is
-- re-typed 'Deterministic' for dispatch ('reinferRecovered', as the
-- point-witness fold does for the recovered variable) and bound by an
-- 'IRLetIn' around the compiled block, so the block is self-contained: its
-- floated bindings stay under that binding (they may read it, and evaluation
-- is strict), and the result can be multiplied into a world's measure
-- anywhere under the world's guards. The block is the factor's one binding
-- and its fields project that variable, like 'worldFactorFree''s factor:
-- 'measureWorlds' emits it once, under the world's guards. Unpacked inline, each
-- of the four fields carried its own copy of the block, which compounds through
-- a residue whose subtree holds another field constructor of a witnessed let
-- (task presult-unbound-block-copied-per-field).
residueFactor :: CompilerMetadata -> Expr -> String -> RType -> IRExpr -> IRExpr -> CompilerMonad WFactor
residueFactor meta subtree boundName boundRT value target = do
  let recovered = boundName : recoveredVars meta
  let retyped = reinferRecovered meta recovered subtree
  let fMeta = recoverVars [boundName] meta { typeEnv = (boundName, (boundRT, False)) : typeEnv meta }
  block <- scoped (toIRInference fMeta False retyped target) <&> generateLetInBlock fMeta
  fv <- mkVariable "residue_factor"
  return (WFactor (openWith [(fv, IRLetIn boundName value block)] (unpackResult fv)))

-- | An x-free subtree that draws fresh randomness, measured as a factor of an
-- otherwise unconstrained world (task world-residual-factor-delegation). It
-- mentions no occurrence of the bound variable, and every random draw in SPLL
-- is a syntactic leaf, so it is independent of the bound draw: inside a world
-- it contributes an independent factor, the product rule the point-witness
-- body-factor fold and 'residueFactor' already apply ('measureWorlds' folds it
-- in with 'prodP'; dims and branch counts add).
--
-- "Measure the subtree against the target set" is exactly what 'measureSet'
-- does for the bound distribution, so it is reused with the subtree in that
-- role: a point is the subtree's density or mass there (with the target's
-- change-of-variables factor, which is not 1 when the target is a nested
-- let's transported y-point), an interval its CDF difference (both bounds
-- unpruned), 'WFull' certainty and a 'WChoice' either side at runtime. It
-- runs in its own scope folded into a self-contained block, so the
-- factor is evaluated under the world's guards and never hoisted past them.
--
-- Two refusals, both answering Nothing (the caller's refusal, or the runtime
-- 'IRError' of a cumulative query):
--
-- * An interval target on a non-scalar subtree: its CDF would be a
--   multivariate one, which nothing provides.
-- * A subtree reading a random local of the ambient scope -- an enclosing
--   eager @draw@ is ONE draw shared by every use, so the subtree would not be
--   independent of the bound draw's other readers. The same local,
--   conservative check the plan engine's factors make ('planFactorExternals').
worldFactorFree :: CompilerMetadata -> Expr -> WSet -> CompilerMonad (Maybe [World])
worldFactorFree meta sub target
  | not (null (planFactorExternals (typeEnv meta) (recoveredVars meta) sub)) = return Nothing
  | hasInterval target && not (isScalar (rType (getTypeInfo sub))) = return Nothing
  | otherwise = do
      block <- scoped (measureSet meta sub (wildcardTolerant target)) <&> generateLetInBlock meta
      fv <- mkVariable "xfree_factor"
      return (Just [DrawWorld [] WFull [WFactor (openWith [(fv, block)] (unpackResult fv))]])
  where
    hasInterval (WInterval _ _) = True
    hasInterval (WChoice _ a b) = hasInterval a || hasInterval b
    hasInterval (WExcept s _) = hasInterval s
    hasInterval _ = False
    -- A point target is a projection of the query sample, so it can be the
    -- marginal wildcard at runtime (the @ANY@ of @p((-2.0, ANY))@ reaching the
    -- x-free @exp Uniform@ of @(h1, exp Uniform)@). The subtree is measured by
    -- 'toIRInference', whose inverse steps apply arithmetic to their sample
    -- and are not wildcard-safe below the top level ('toIRInferenceSave'
    -- guards only there), so a wildcard point would reach @log ANY@. A
    -- wildcard constrains nothing: the factor is the subtree's marginal, a
    -- certain world ('WFull'). The runtime choice keeps the density side under
    -- its own 'IRIf' ('measureSet''s 'WChoice' scopes each side), which is
    -- also what keeps batched mode, whose world guards are eager selects,
    -- from evaluating it on an @ANY@ bucket.
    wildcardTolerant (WPoint p c) = WChoice (IRUnaryOp OpIsAny p) WFull (WPoint p c)
    wildcardTolerant s = s
    isScalar TFloat = True
    isScalar TInt = True
    isScalar _ = False

-- | Combine the canonical (outcome-True, outcome-False) worlds of a
-- Bool-valued node against the actual target: True-worlds apply when the
-- target requires True, False-worlds when it requires False -- exactly
-- 'comparisonWorlds's original inline construction, now shared with the
-- boolean-connective cases of 'invertToWorlds'.
--
-- A literal polarity target -- the canonical targets 'invertBoolToWorlds'
-- inverts an @if@'s condition at -- selects its side statically. The other
-- side's worlds used to be kept behind a guard that is always False, and
-- they were still compiled: every arm factor of an @if@ nested under a draw
-- was built twice per level (task slow-fuzz-seed-findings-2026-10-06).
boolWorlds :: WSet -> [World] -> [World] -> [World]
boolWorlds (WPoint (IRConst (VBool b)) _) ts fs = if b then ts else fs
boolWorlds target ts fs =
     map (addGuard (memberGuard TBool constTrueIR target)) ts
  ++ map (addGuard (memberGuard TBool (IRConst (VBool False)) target)) fs

-- | (worlds where @e@ observes True, worlds where it observes False), for a
-- Bool-valued node reached while inverting a boolean connective. Reuses
-- 'invertToWorlds' itself at each canonical polarity target -- the same
-- device the 'IfThenElse' case above already uses to invert its own
-- condition.
invertBoolToWorlds :: CompilerMetadata -> [ChainName] -> Expr -> CompilerMonad (Maybe ([World], [World]))
invertBoolToWorlds meta occs e = do
  wsT <- invertToWorlds meta occs e (WPoint constTrueIR const1)
  wsF <- invertToWorlds meta occs e (WPoint (IRConst (VBool False)) const1)
  return ((,) <$> wsT <*> wsF)

-- | Worlds of a comparison node: the side carrying the bound variable is
-- confined to a half-line whose direction depends on the observed boolean;
-- the other side must be deterministic.
comparisonWorlds :: CompilerMetadata -> [ChainName] -> Bool -> Expr -> Expr -> WSet -> CompilerMonad (Maybe [World])
comparisonWorlds meta occs isGT lop rop target
  | subtreeHasOcc occs lop && not (subtreeHasOcc occs rop) && pType (getTypeInfo rop) == Deterministic = do
      b <- toIRGenerate meta rop
      splitOn lop b False
  | subtreeHasOcc occs rop && not (subtreeHasOcc occs lop) && pType (getTypeInfo lop) == Deterministic = do
      b <- toIRGenerate meta lop
      splitOn rop b True
  | otherwise = return Nothing
  where
    -- With the bound-variable side on the LEFT of `<`, True means side < bound;
    -- each of `>` and the side being on the right flips the direction.
    --
    -- Every interval is closed, @[lo, hi]@ (see 'boundGuards' and
    -- 'measureSet'), so a strict comparison on an Int side moves its bound one
    -- step inward: @side < b@ True is @[-inf, b - 1]@ and False @[b, inf]@,
    -- @side > b@ True is @[b + 1, inf]@ and False @[-inf, b]@. The bound has
    -- the side's type (@lt@/@gt@ are @a -> a -> Bool@), and the monotone
    -- transport onto the bound variable keeps an Int side Int with integer
    -- endpoints (its Int steps are @plusI@/@negI@ only). A continuous side
    -- keeps @b@ on both halves: the boundary point has measure zero, and the
    -- non-strict guards answer a boundary query with the density (task
    -- set-witness-int-comparison-boundary-non-strict).
    --
    -- A Float side with a finite set of atoms ('discreteFloatAtoms') steps
    -- the same way, to the neighbouring atom: @side < b@ True is @[-inf,
    -- atomBelow b]@ and @side > b@ True @[atomAbove b, inf]@. Keeping @b@
    -- there counted an atom at @b@ on both halves (task
    -- set-witness-discrete-float-strict-comparison-at-atom).
    splitOn side b flipped = do
      let sideType = rType (getTypeInfo side)
      (below, above) <- case sideType of
            TInt -> return (IROp OpSub b (IRConst (VInt 1)), IROp OpPlus b (IRConst (VInt 1)))
            _ | Just ds <- discreteFloatAtoms side -> (,) <$> atomBelow ds b <*> atomAbove ds b
            _ -> return (b, b)
      let -- A Float side with no known atoms may still have one at @b@: a
          -- recursive call's result is left untagged ('Analysis.applyTags'),
          -- whatever it enumerates over. Unless the bound variable is
          -- certainly atomless ('boundMayHaveAtoms'), the strict half is then
          -- the closed interval minus the point @b@, measured as the
          -- interval's mass minus @P(side = b)@ ('measureSet', 'mixSubP'): an
          -- atom's mass is subtracted, a density leaves the mass untouched (task
          -- float-max-over-random-recursive-call-wrong-point-mass).
          strict s
            | sideType == TFloat, boundMayHaveAtoms meta, isNothing (discreteFloatAtoms side) = WExcept s b
            | otherwise = s
          -- (side below b, side at or above b) and (side at or below b, side above b)
          ltT = strict (WInterval WNegInf (WFinite below))
          ltF = WInterval (WFinite b) WPosInf
          gtT = strict (WInterval (WFinite above) WPosInf)
          gtF = WInterval WNegInf (WFinite b)
      let (setT, setF) = if isGT /= flipped then (gtT, gtF) else (ltT, ltF)
      wsT <- invertToWorlds meta occs side setT
      wsF <- invertToWorlds meta occs side setF
      return (boolWorlds target <$> wsT <*> wsF)

-- | The constraint set a transported witness value stands for. Normally the
-- point itself; but a seeded @==@ or constructor-test inverse observed on its
-- False polarity yields the 'VAnyExcept' sentinel -- bare, or still inside the
-- 'IRIf' on the observed Bool that selects it ('anyExceptSampleShape') -- and
-- that is the complement of a point, not a point, so it becomes a 'WExcept'
-- (a runtime 'WChoice' where the polarity is still an 'IRIf'). Its peeled
-- bindings are re-wrapped around every piece that may read them. The inverse of a
-- helper's test read at a known answer picks its side by a let-bound literal:
-- folded, the witness is the construction it is (@Right ANY@) and 'exceptPoint'
-- sees what it leaves open.
witnessSet :: IRExpr -> IRExpr -> WSet
witnessSet value cov = case anyExceptSampleShape value of
  Nothing -> choicesOf (if hasSentinel value then value else foldWildcardTest value)
  Just (binds, shape) ->
    let wrap = generateLetInExpr binds
    in case shape of
      Left ex -> WExcept WFull (wrap ex)
      Right (IRConst (VBool b), isPosAny, non, ex)
        | b == isPosAny -> WExcept WFull (wrap ex)
        | otherwise     -> WPoint (wrap non) cov
      -- The polarity is the observed Bool, which a marginal query can leave
      -- as the wildcard: it then constrains nothing, and branching on it was
      -- the interpreter's "Condition is not a boolean: VAny" (@draw v =
      -- Normal in if Uniform < 0.5 then (0.0, v == 1.0) else (1.0, True)@ at
      -- @(0.0, ANY)@; task slow-fuzz-seed-findings-2026-10-06).
      Right (cond, isPosAny, non, ex) ->
        let exceptSide = WExcept WFull (wrap ex)
            pointSide  = WPoint (wrap non) cov
            byPolarity = if isPosAny then WChoice (wrap cond) exceptSide pointSide
                                     else WChoice (wrap cond) pointSide exceptSide
        in WChoice (IRUnaryOp OpIsAny (wrap cond)) WFull byPolarity
  where
    -- The point a sentinel excepts is an expression inside a constant, which the
    -- folding's substitutions don't reach.
    hasSentinel e = case e of
      IRConst (VAnyExcept _) -> True
      _ -> any hasSentinel (getIRSubExprs e)
    -- What a total field read recovers depends on its answer: @Obj ANY x@ for
    -- @px o@ at @Just x@, @Nil@ at 'Nothing'. As a choice of points rather than a
    -- point that is an @if@, each of them meets the other reads' constraints as
    -- the construction it is ('mergeWitnessFields', 'exceptPoint').
    choicesOf v = case splitConstructionIR (exposeConstructIR v) of
      Just (c, a, b) -> WChoice c (choicesOf a) (choicesOf b)
      Nothing -> WPoint v cov

-- | The first @if@ of a witness that picks between constructions of a user ADT,
-- at the root or in a field, as its condition and the witness with either arm.
splitConstructionIR :: IRExpr -> Maybe (IRExpr, IRExpr, IRExpr)
splitConstructionIR e = case e of
  IRLetIn n v b -> under (bound n v) <$> splitConstructionIR b
  IRIf c a b | picked a, picked b -> Just (c, a, b)
  IRConstruct t fs -> inField (IRConstruct t) fs
  _ | Just (c, fs) <- ctorSpineIR e -> inField (foldl IRApply (IRVar c)) fs
  _ -> Nothing
  where
    under f (c, a, b) = (f c, f a, f b)
    -- Each part keeps the bindings it reads, and reads a path directly.
    bound n v x
      | not (freeInIR n x) = x
      | isPath v = substIRVar n v x
      | otherwise = IRLetIn n v x
    isPath v = case v of { IRVar _ -> True; IRConst _ -> True; IRDestruct _ x -> isPath x; _ -> False }
    picked x = case x of
      IRLetIn _ _ b -> picked b
      IRIf _ a b -> picked a && picked b
      _ -> isUserConstruction x
    inField build fs = listToMaybe
      [ (c, build (before ++ a : after), build (before ++ b : after))
      | (before, f : after) <- zip (inits fs) (tails fs), Just (c, a, b) <- [splitConstructionIR f] ]

-- | Worlds of an @==@ node against a deterministic operand @other@ (value
-- @b@), the bound variable reaching @side@ through at least one inverse step.
-- The True outcome is @side@ observed at the point @b@, inverted onto the
-- bound variable like any point target -- the witness @x_b@, its
-- applicability guard @g@ (is @b@ in @side@'s image at all?) and its
-- change-of-variables factor. The False outcome is the complement of that
-- point, transported as a complement rather than as a point: where @g@ holds
-- it is "any value but @x_b@" -- @'WExcept' 'WFull' x_b@ on the bound variable
-- itself, measured as the marginal minus the excepted point (so a continuous
-- variable answers mass 1, a discrete one @1 - p(x_b)@) -- and where @g@
-- fails no value of the bound variable produces @b@, so the False outcome is
-- certain ('WFull'). The complement therefore never meets a forward
-- function's inverse. Mirrors the
-- plan engine's 'contEqWorlds', whose False outcome is likewise the full
-- world minus the point.
--
-- The complement is only taken of a single plain point world: a residue
-- factor or a split into several worlds would need the complement of a
-- product or a union, which this does not attempt (answering Nothing, the
-- engine's refusal, rather than a wrong number).
equalityWorlds :: CompilerMetadata -> [ChainName] -> Expr -> Expr -> WSet -> CompilerMonad (Maybe [World])
equalityWorlds meta occs side other target = do
  b <- toIRGenerate meta other
  complementWorlds meta occs side b target

-- | The worlds of a test "@side@ is the point @b@" observed at @target@: the
-- True outcome inverts @side@ at @b@, the False one is that point world's
-- complement ('equalityWorlds', which states the rule). @b@ may hold field
-- wildcards (a constructor test's @C ANY ..@), and the excepted mass is then
-- the marginal mass of the pattern.
complementWorlds :: CompilerMetadata -> [ChainName] -> Expr -> IRExpr -> WSet -> CompilerMonad (Maybe [World])
complementWorlds meta occs side b target = do
  wsT <- invertToWorlds meta occs side (WPoint b const1)
  return $ case wsT of
    -- A transport that may read a wildcard target ('transportDirect') wraps
    -- its point in that runtime choice; @b@ is a deterministic value, not a
    -- query's wildcard, so the point is what it constrains.
    Just ts@[DrawWorld gs set []] | Just others <- complementOf set ->
      -- nested 'IRIf', not 'OpAnd': a guard protects the ones after it
      let g = foldr (\gd acc -> IRIf gd acc constFalseIR) constTrueIR gs
          fs = [ DrawWorld [g] others []
               , DrawWorld [notIR g] WFull [] ]
      in Just (boolWorlds target ts fs)
    _ -> Nothing
  where
    complementOf set = case set of
      WPoint xb _ -> Just (WExcept WFull xb)
      WChoice _ WFull s -> complementOf s
      WChoice c s s' -> WChoice c <$> complementOf s <*> complementOf s'
      _ -> Nothing

-- | The free variables of a subtree that name an ENCLOSING random binding --
-- the one way the factorization's independence assumption can be violated,
-- and the reason this check exists rather than a comment asserting it cannot
-- happen.
--
-- 'subtreeHasOcc' establishes that a subtree does not mention the plan-bound
-- variable. That makes it independent of the PLAN, whose randomness is the
-- neural net's alone. It does not by itself make two such subtrees
-- independent of EACH OTHER, and the world measure multiplies their factors.
-- Fresh 'Normal'/'Uniform' leaves and calls to top-level stochastic functions
-- are per-occurrence draws, so two occurrences never share; the only shared
-- random source reachable from inside the traversal is a variable bound by an
-- enclosing @let@, which SPLL's @let@ makes a single draw shared by every
-- occurrence (design let-binding-semantics: the existing @let@ is the eager
-- form, @Apply (Lambda x body) expr@). The traversal cannot descend INTO such
-- a let itself -- 'planResolveApply's 'collectApply' declines a Lambda callee,
-- and 'classifyArg' declines a non-deterministic argument -- but a let
-- enclosing the whole plan-bound binding puts its variable in scope here.
--
-- A variable is flagged when it is a local binding of the ambient scope
-- (@typeEnv@ marks top-level functions with True; 'Normal'/'Uniform' are
-- absent from it entirely) and its occurrence is not 'Deterministic' given
-- scope. Variables bound INSIDE the subtree are not in the ambient scope and
-- so are not flagged -- correctly, since the sub-compile is one
-- 'toIRInference' call that models their sharing itself. A recovered witness
-- variable is deterministic by 'reinferRecovered' and excluded twice over.
--
-- The check is deliberately LOCAL and conservative: it refuses any factor
-- carrying such a variable, rather than tracking which factors end up
-- multiplied into the same world. A shared source between two factors is the
-- actual unsoundness, but that relation depends on how worlds combine, which
-- is exactly the thing a future change could alter silently. Refusing at the
-- factor keeps the guarantee local to this function. Nothing in the corpus is
-- refused by it (see 'planFreeStochastic*'), and the shape it protects is
-- independently unreachable today.
--
-- Takes the ambient scope and the recovered-witness list rather than a whole
-- 'CompilerMetadata' so that it is directly testable: the hazard it guards is
-- unreachable end-to-end today (every enclosing random binding of the shapes
-- tried is refused by the outer engine first), so a white-box test is the only
-- way to pin its behaviour. See 'planFactorExternalsTests' in TestInternals.
--
-- A parameter read (@ThetaI@/@Subtree@) is not descended into: the node is
-- Deterministic by ModalityInfer's anchor rule (and 'Determinism.detExpr's),
-- whatever its theta-tree source is, and that source -- typically a parameter
-- of the function -- is left unannotated by ModalityInfer, so its default
-- pType would read as a shared random binding. @Uniform < theta ts \@ 0@ is a
-- fresh coinflip, not a second use of a draw (task
-- theta-coinflip-over-plan-path-scene-no-probability).
planFactorExternals :: TypeEnv -> [String] -> Expr -> [String]
planFactorExternals env recovered = nub . go
  where
    go (Expr _ (ThetaI _ _))  = []
    go (Expr _ (Subtree _ _)) = []
    go e = self e ++ concatMap go (getSubExprs e)
    self (Expr ti (Var n))
      | Just (_, False) <- lookup n env
      , n `notElem` recovered
      , pType ti /= Deterministic = [n]
    self _ = []

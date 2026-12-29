-- | Constructions in the IR, and folding what is decided of the guards and
-- witnesses an inversion builds out of them: the point inverses
-- ("SPLL.Typing.ForwardChaining") and the worlds of the set-witness engine
-- ("SPLL.IRCompiler.Worlds").
module SPLL.Typing.WitnessFold (
  constructionIR,
  ctorSpineIR,
  isUserConstruction,
  isAnyIR,
  pickIR,
  Known,
  assume,
  foldStatic,
  foldGiven
) where

import Data.Char (isUpper)
import Data.Maybe (fromMaybe, isJust)

import SPLL.IntermediateRepresentation
import SPLL.IRUtil (freeInIR, substIRVar)
import SPLL.Lang.Types (GenericList(..), GenericValue(..))
import SPLL.Semiring (andIR, const1, constFalseIR, constTrueIR, notIR, orIR)

-- | A construction: how to build it, its name and its fields.
constructionIR :: IRExpr -> Maybe ([IRExpr] -> IRExpr, String, [IRExpr])
constructionIR e = case e of
  IRConstruct t fs -> Just (IRConstruct t, show t, fs)
  IRConst (VTuple x y) -> Just (IRConstruct TgTuple, show TgTuple, map IRConst [x, y])
  IRConst (VEither (Left x)) -> Just (IRConstruct TgLeft, show TgLeft, [IRConst x])
  IRConst (VEither (Right x)) -> Just (IRConstruct TgRight, show TgRight, [IRConst x])
  IRConst (VList EmptyList) -> Just (const e, "[]", [])
  IRConst (VList (ListCont x xs)) -> Just (IRConstruct TgCons, show TgCons, [IRConst x, IRConst (VList xs)])
  IRConst (VADT c fs) -> Just (foldl IRApply (IRVar c), c, map IRConst fs)
  _ -> spine e []
  where
    spine (IRApply f x) acc = spine f (x : acc)
    spine (IRVar c@(h : _)) acc | isUpper h = Just (foldl IRApply (IRVar c), c, acc)
    spine _ _ = Nothing

-- | A saturated user-ADT constructor application in the IR: the constructor's
-- (capitalised) name applied to its fields.
ctorSpineIR :: IRExpr -> Maybe (String, [IRExpr])
ctorSpineIR e = go e []
  where go (IRApply f x) acc = go f (x : acc)
        go (IRVar c@(h:_)) acc@(_:_) | isUpper h = Just (c, acc)
        go _ _ = Nothing

-- | A constructor of a user ADT with all its fields, of which there may be none.
isUserConstruction :: IRExpr -> Bool
isUserConstruction e = case e of
  IRVar (h : _) -> isUpper h
  _ -> isJust (ctorSpineIR e)

-- | Whether a value is the marginal wildcard, decided here where its form says:
-- a construction is none, whatever its fields hold.
isAnyIR :: IRExpr -> IRExpr
isAnyIR e = case e of
  IRConst v -> IRConst (VBool (case v of { VAny -> True; VList AnyList -> True; _ -> False }))
  IRConstruct _ _ -> constFalseIR
  IRIf _ a b | isAnyIR a == constFalseIR, isAnyIR b == constFalseIR -> constFalseIR
  IRLetIn _ _ b | isAnyIR b == constFalseIR -> constFalseIR
  _ | isUserConstruction e -> constFalseIR
    | otherwise -> IRUnaryOp OpIsAny e

pickIR :: IRExpr -> IRExpr -> IRExpr -> IRExpr
pickIR c a b = case c of
  IRConst (VBool t) -> if t then a else b
  _ | a == b -> a
    | otherwise -> IRIf c a b

-- | Folds what is decided of a guard or witness an inversion builds:
-- wildcard tests, equalities and constructor tests of literals and
-- constructions, the conditionals and connectives over them, projections of a
-- construction, and the unit change-of-variables factor. Of values, only
-- scalar, non-float literals are compared (a float's equality is approximate
-- elsewhere). Anything else is left as it is.
foldStatic :: IRExpr -> IRExpr
foldStatic = foldGiven []

-- | Conditions known to hold or to fail where an expression is evaluated.
type Known = [(IRExpr, Bool)]

-- | What a condition's outcome says of the conditions it is made of.
assume :: IRExpr -> Bool -> Known
assume e holds = (e, holds) : case e of
  IRUnaryOp OpNot a -> assume a (not holds)
  IROp OpAnd a b | holds -> assume a True ++ assume b True
  IROp OpOr a b | not holds -> assume a False ++ assume b False
  IRIf a b c | c == constFalseIR, holds -> assume a True ++ assume b True
             | b == constTrueIR, not holds -> assume a False ++ assume c False
  _ -> []

-- | 'foldStatic' where some conditions are decided.
foldGiven :: Known -> IRExpr -> IRExpr
foldGiven known e = case step of
  r | Just b <- lookup r known -> IRConst (VBool b)
    | otherwise -> r
  where
    fold' = foldGiven known
    step = case e of
      IRIf c t f -> case fold' c of
        IRConst (VBool b) -> fold' (if b then t else f)
        c' -> case (foldGiven (assume c' True ++ known) t, foldGiven (assume c' False ++ known) f) of
          (t', f') | t' == constTrueIR, f' == constFalseIR -> c'
                   | otherwise -> pickIR c' t' f'
      IRUnaryOp OpIsAny a -> anyOf (fold' a)
      IRUnaryOp OpNot a -> notIR (fold' a)
      IROp OpEq a b -> equal (fold' a) (fold' b)
      IRLetIn n v b
        | not (freeInIR n b) -> fold' b
        | isPath v' -> fold' (substIRVar n v' b)
        | otherwise -> IRLetIn n v' (foldGiven (openness (IRVar n) v' ++ rebound n) b)
        where v' = fold' v
      IROp OpAnd a b -> andIR (fold' a) (fold' b)
      IROp OpOr a b -> orIR (fold' a) (fold' b)
      IROp OpMult a b -> case (fold' a, fold' b) of
        (a', b') | a' == const1 -> b'
                 | b' == const1 -> a'
                 | otherwise -> IROp OpMult a' b'
      -- The inverse of a step, applied to what is observed there.
      IRApply (IRLambda n b) a
        | not (freeInIR n b) -> fold' b
        | isPath a' -> fold' (substIRVar n a' b)
        | otherwise -> IRApply (IRLambda n (foldGiven (rebound n) b)) a'
        where a' = fold' a
      IRDestruct acc a -> let a' = fold' a in fromMaybe (IRDestruct acc a') (project acc a')
      IRConstruct t fs -> IRConstruct t (map fold' fs)
      _ | Just (c, fs) <- ctorSpineIR e -> foldl IRApply (IRVar c) (map fold' fs)
        | otherwise -> e
    -- What is known of the name outside does not hold of it here: chain names recur.
    rebound n = filter (not . freeInIR n . fst) known
    -- An arm that is another construction than the value it is compared with is
    -- decided, and the condition with it.
    equal a b = case (a, b) of
      _ | Just r <- sameValue a b -> IRConst (VBool r)
      (IRIf c t f, _) | any (isJust . sameValue b) [t, f] -> pickIR c (equal t b) (equal f b)
      (_, IRIf c t f) | any (isJust . sameValue a) [t, f] -> pickIR c (equal a t) (equal a f)
      _ -> IROp OpEq a b
    -- Of a folded value, which is not folded again.
    anyOf a = case a of
      IRIf c t f -> pickIR c (anyOf t) (anyOf f)
      _ -> let r = isAnyIR a in maybe r (IRConst . VBool) (lookup r known)
    -- Whether a bound value is a wildcard, where its form says, and so for its parts:
    -- @at@ is how they are read.
    openness at v = [ (IRUnaryOp OpIsAny at, o) | IRConst (VBool o) <- [anyOf v] ] ++ case v of
      IRConstruct tag fs | Just accs <- lookup tag parts -> concat (zipWith (\acc -> openness (IRDestruct acc at)) accs fs)
      _ -> []
    parts = [(TgTuple, [AcFst, AcSnd]), (TgLeft, [AcFromLeft]), (TgRight, [AcFromRight]), (TgCons, [AcHead, AcTail])]
    isPath x = case x of { IRVar _ -> True; IRConst _ -> True; IRDestruct _ y -> isPath y; _ -> False }
    project acc x = case (acc, constructionIR x) of
      (AcIsLeft, Just (_, c, _)) | c `elem` eithers -> Just (IRConst (VBool (c == show TgLeft)))
      (AcIsRight, Just (_, c, _)) | c `elem` eithers -> Just (IRConst (VBool (c == show TgRight)))
      (AcFromLeft, Just (_, c, [f])) | c == show TgLeft -> Just f
      (AcFromRight, Just (_, c, [f])) | c == show TgRight -> Just f
      (AcFst, Just (_, c, [f, _])) | c == show TgTuple -> Just f
      (AcSnd, Just (_, c, [_, f])) | c == show TgTuple -> Just f
      (AcHead, Just (_, c, [f, _])) | c == show TgCons -> Just f
      (AcTail, Just (_, c, [_, f])) | c == show TgCons -> Just f
      _ -> Nothing
    eithers = [show TgLeft, show TgRight]
    -- Whether two values compared whole are equal, a hole in either being any value.
    sameValue a b = case (a, b) of
      (IRConst x, IRConst y) | literal x, literal y -> Just (x == y)
      _ -> case (constructionIR a, constructionIR b) of
        (Just (_, c, fs), Just (_, d, gs))
          | c /= d || length fs /= length gs -> Just False
          | otherwise -> allSame (zipWith sameField fs gs)
        _ -> Nothing
    sameField a b
      | isHole a || isHole b || a == b = Just True
      | otherwise = sameValue a b
    allSame rs | Just False `elem` rs = Just False
               | all (== Just True) rs = Just True
               | otherwise = Nothing
    isHole x = x `elem` [IRConst VAny, IRConst (VList AnyList)]
    literal (VBool _)   = True
    literal (VInt _)    = True
    literal (VSymbol _) = True
    literal VUnit       = True
    literal _           = False


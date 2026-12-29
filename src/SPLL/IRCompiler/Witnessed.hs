-- | The inference of a binding's argument at the value a point inverse
-- recovered, with the change of variables taken field by field (task
-- cdf-of-negatively-scaled-field-complements-the-sibling).
--
-- A structured value is recovered from several observed slots, each field by a
-- derivative of its own ('FieldDerivs'). A decreasing one turns the bound of
-- its field around and no other: @f p = (-2.0 * fst p, snd p + 1.0)@ at
-- @(a, b)@ asks for @P(x >= a / -2.0, y <= b - 1.0)@, where the sign of the
-- product complemented both factors. The scale of a density is per field for
-- the same reason: a field that is a point mass has none.
module SPLL.IRCompiler.Witnessed (inferWitnessed) where

import SPLL.IntermediateRepresentation
import SPLL.IRUtil (pruneDeadLetIns)
import SPLL.Lang.Lang
import SPLL.Lang.Types
import SPLL.Typing.RType
import SPLL.Typing.PType
import SPLL.Typing.ForwardChaining (FieldDerivs(..), knownDerivs, mapDerivs)
import SPLL.Semiring
import SPLL.IRCompiler.Monad
import SPLL.IRCompiler.MetBounds
import PredefinedFunctions (isFieldConstructor)
import Control.Monad (forM)

-- | The probability or CDF of an expression at a sample recovered with these
-- derivatives, the change of variables included.
inferWitnessed :: CompilerMetadata -> Bool -> FieldDerivs -> Expr -> IRExpr -> CompilerMonad PResult
inferWitnessed meta cumulative ds0 = go (mapDerivs literal ds0)
  where
    sr = semiringOf meta
    unscaled ds = all (== IRConst (VFloat 1)) (knownDerivs ds)
    decreasing ds = cumulative && not (all staticallyIncreasing (knownDerivs ds))
    go ds e sample
      | unscaled ds = toIRInference meta cumulative e sample
      | DerivFields _ fs <- ds, Expr ti (InjF (Named name) params) <- e
      , isFieldConstructor (adtDecls meta) name, length params == length fs =
          inferConstruction meta (rType ti) name params sample $ \i _ p s ->
            anySafeShared sr s =<< scoped (go (fs !! i) p s)
      | decreasing ds, pType (getTypeInfo e) == Deterministic, Just compared <- pointCompared (rType (getTypeInfo e)) ds = do
          v <- mkVariable "field_point"
          x <- toIRGenerate meta e
          setVariables [(v, x)]
          return (mass (compared (IRVar v) sample))
      | decreasing ds, length (knownDerivs ds) > 1 = decreasingFields meta (fieldDerivPaths (adtDecls meta) ds) e sample
      | otherwise = do
          let deriv = foldr1 (IROp OpMult) (knownDerivs ds)
              at c = toIRInference (covOperandMeta cumulative deriv meta) c e sample
          res <- at cumulative
          pointInverseCoV meta cumulative deriv res (at False)
    -- A point against its bounds, each the way its field's derivative points.
    -- Compared here and not through the complement: the two tests of a value
    -- a rounding error off its bound would not add up.
    pointCompared rt ds = case (rt, ds) of
      _ | unscaled ds -> Just (compareValueExpr sr rt)
      (Tuple a b, DerivFields _ [da, db]) -> do
        ca <- pointCompared a da
        cb <- pointCompared b db
        Just (\v s -> IRIf (IRUnaryOp OpIsAny s) (srOne sr) (srTimes sr (ca (IRDestruct AcFst v) (IRDestruct AcFst s)) (cb (IRDestruct AcSnd v) (IRDestruct AcSnd s))))
      (_, DerivOf d) | rt `elem` [TFloat, TInt] ->
        Just (\v s -> IRIf (IROp OpGreaterThan d (IRConst (VFloat 0))) (compareValueExpr sr rt v s)
                        (IRIf (IRUnaryOp OpIsAny s) (srOne sr)
                          (maskSR sr (IRIf (IROp OpGreaterThan s v) (equalityGuard rt v s) (IRConst (VBool True))))))
      _ -> Nothing

-- | A derivative folded where it is a product of literals, so that a chain of
-- shifts reads as the unit it is.
literal :: IRExpr -> IRExpr
literal d0 = case fold (pruneDeadLetIns d0) of
  Just x -> IRConst (VFloat x)
  Nothing -> d0
  where
    fold d = case d of
      IRConst (VFloat x) -> Just x
      IROp OpMult a b -> (*) <$> fold a <*> fold b
      IRUnaryOp OpNeg a -> negate <$> fold a
      IRLetIn _ _ b -> fold b
      IRApply (IRLambda _ b) _ -> fold b
      _ -> Nothing

-- | The CDF of a value whose fields are not told apart by its expression (an
-- @if@ between tuples, a call), where some of their bounds are turned around:
--
-- > P(X >= a, E) = P(X <= inf, E) - P(X < a, E)
--
-- field by field, both terms CDFs of the value. A Float is below @a@ where it
-- is at most a hair less: the bound is itself recovered in floats, and a mass
-- at it, off by a rounding error, belongs to the event.
decreasingFields :: CompilerMetadata -> [(SlotPath, IRExpr)] -> Expr -> IRExpr -> CompilerMonad PResult
decreasingFields meta0 fields e sample = do
  signs <- forM turning $ \(p, d) -> do
    down <- mkVariable "turned"
    setVariables [(down, notIR (IROp OpGreaterThan d (IRConst (VFloat 0))))]
    return (p, IRVar down)
  let anyTurned = foldr (orIR . snd) constFalseIR signs
  plainO <- scoped (toIRInference meta True e sample)
  plain <- closeResult sr "bounded" [notIR anyTurned] plainO
  turnedO <- scoped (someTurned signs)
  turnedRes <- closeResult sr "turned" [anyTurned] turnedO
  return (zipResult (IRIf anyTurned) turnedRes plain)
  where
    -- One call of the CDF per subset of these fields.
    someTurned signs
      | length turning > 6 = return (refusal "too many of its fields are scaled")
      | Just ends <- mapM (fieldEnds . slotType localAdts (rType (getTypeInfo e)) . fst) signs = do
          x <- mkVariable "witness"
          f <- mkVariable "cdf_at"
          s <- mkVariable "at"
          o <- scoped (toIRInference meta True e (IRVar s))
          setVariables [(x, sample), (f, IRLambda s (closeExpr o packResult))]
          r <- turned (IRVar f) (zip signs ends) (IRVar x)
          return r { rImposs = constFalseIR }
      | otherwise = return (refusal "one of its fields has no order")
    meta = unpruned meta0
    sr = semiringOf meta
    localAdts = adtDecls meta
    turning = filter (not . staticallyIncreasing . snd) fields
    refusal why = mkPResult (sealP (IRError ("cannot compute a cumulative distribution through a structured value"
      ++ " read with a decreasing step: " ++ why))) dim0 const0 constFalseIR
    turned f [] x = do
      r <- mkVariable "at_field"
      setVariables [(r, IRApply f x)]
      return (unpackResult r)
    turned f (((p, down), (top, below)) : rest) x = do
      let at = projectSlot p x
          turnsHere = andIR down (notIR (unobserved p x))
      turns <- bind "turns" turnsHere
      lower <- bind "below" (IRIf turns (setSlot localAdts p (below at) x) x)
      low <- turned f rest lower
      highO <- scoped (turned f rest =<< bind "above" (setSlot localAdts p top x))
      high <- closeResult sr "high" [turns] highO
      highV <- bind "unbounded" (unP (rProb high))
      lowV <- bind "bounded" (unP (rProb low))
      v <- bind "turned_cdf" (IRIf turns (IRIf (IROp OpGreaterThan highV lowV) (measureDiffSR sr highV lowV) (srZero sr)) lowV)
      return (onProb (const v) low)
    -- What every value of the field is at most, and what those below a value
    -- are. A Float's is a number and not a wildcard, which a binding inside
    -- the value may have no answer to.
    fieldEnds rt = case rt of
      Just TFloat -> Just (IRConst (VFloat (1 / 0)), \a -> IROp OpSub a (IROp OpMult (IRConst (VFloat 1e-12)) (IROp OpPlus (IRConst (VFloat 1)) (IRUnaryOp OpAbs a))))
      Just TInt -> Just (IRConst VAny, \a -> IROp OpSub a (IRConst (VInt 1)))
      _ -> Nothing
    bind n x = do
      v <- mkVariable n
      setVariables [(v, x)]
      return (IRVar v)
    unobserved p x = foldr (\q acc -> IRIf (IRUnaryOp OpIsAny (projectSlot q x)) (IRConst (VBool True)) acc) (IRConst (VBool False))
                       [ take k p | k <- [0 .. length p] ]

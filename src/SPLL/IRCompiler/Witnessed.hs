-- | The inference of a value at a sample a point inverse recovered, with the
-- change of variables taken field by field (task
-- cdf-of-negatively-scaled-field-complements-the-sibling).
--
-- A structured value is recovered from several observed slots, each field by a
-- derivative of its own ('FieldDerivs'). A decreasing one turns the bound of
-- its field around and no other: @f p = (-2.0 * fst p, snd p + 1.0)@ at
-- @(a, b)@ asks for @P(x >= a / -2.0, y <= b - 1.0)@, where the sign of the
-- product complemented both factors. The scale of a density is per field for
-- the same reason: a field that is a point mass has none.
--
-- The derivatives are handed down to where a constructor shows the fields:
-- through the arms of an @if@ and into the body of a binding or a called
-- function. Each field is then a scalar, measured with its one derivative. A
-- value whose fields never show (a recursive function's result, a draw two
-- fields read) has no CDF where a bound is turned around, and is refused.
module SPLL.IRCompiler.Witnessed (inferWitnessed) where

import SPLL.IntermediateRepresentation
import SPLL.IRUtil (pruneDeadLetIns)
import SPLL.Lang.Lang
import SPLL.Lang.Types
import SPLL.Typing.RType
import SPLL.Typing.PType
import SPLL.Typing.ForwardChaining (FieldDerivs(..), knownDerivs, mapDerivs, traverseDerivs, productDerivs)
import SPLL.Typing.ModalityInfer (reinferGiven)
import SPLL.Analysis (isEnumerable)
import SPLL.Semiring
import SPLL.IRCompiler.Monad
import SPLL.IRCompiler.Binding
import PredefinedFunctions (isFieldConstructor)
import Control.Monad (unless)
import Control.Monad.Except (catchError)
import Data.Maybe (isJust)
import qualified Data.Map.Lazy as LMap
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set

-- | The probability or CDF of an expression at a sample recovered with these
-- derivatives, the change of variables included.
inferWitnessed :: CompilerMetadata -> Bool -> FieldDerivs -> Expr -> IRExpr -> CompilerMonad PResult
inferWitnessed meta0 cumulative ds0 = go meta0 (mapDerivs literal ds0)
  where
    sr = semiringOf meta0
    unscaled ds = all (== IRConst (VFloat 1)) (knownDerivs ds)
    decreasing ds = cumulative && not (all staticallyIncreasing (knownDerivs ds))
    pt = pType . getTypeInfo
    go meta ds e sample
      | unscaled ds = toIRInference meta cumulative e sample
      | DerivFields _ fs <- ds, Expr ti (InjF (Named name) params) <- e
      , isFieldConstructor (adtDecls meta) name, length params == length fs =
          inferConstruction meta (rType ti) name params sample $ \i _ p s ->
            anySafeShared sr s =<< scoped (go meta (fs !! i) p s)
      | decreasing ds, pt e == Deterministic, Just compared <- pointCompared (rType (getTypeInfo e)) ds = do
          v <- mkVariable "field_point"
          x <- toIRGenerate meta e
          setVariables [(v, x)]
          return (mass (compared (IRVar v) sample))
      | [_] <- knownDerivs ds = byProduct meta ds e sample
      -- Increasing bounds are the plain CDF's, and a mass has no scale.
      | cumulative && not (decreasing ds) || not cumulative && isEnumerable (tags (getTypeInfo e)) =
          toIRInference meta cumulative e sample
      | otherwise = do
          inside <- (Just <$> scoped (do
            -- Named here, for they and the sample are read under binders of
            -- the value's own.
            ds' <- traverseDerivs (named "deriv") ds
            s' <- named "field_sample" sample
            goInside meta ds' e s')) `catchError` (\_ -> return Nothing)
          case inside of
            -- An argument moved into a call that never reads it would be drawn
            -- there ('unreadArguments' replaces those it sees).
            Just o | isPureGiven (detGenNames meta) (closeExpr o packResult) -> inline o
            _ | cumulative -> unturned meta ds e sample
                    | otherwise -> byProduct meta ds e sample
    -- Where the fields of a value come from, when it is no constructor.
    goInside meta ds e sample = case e of
      Expr ti (IfThenElse (Expr _ (InjF (Named "not") [c])) a b) -> goInside meta ds (Expr ti (IfThenElse c b a)) sample
      Expr _ (IfThenElse c a b) -> inferConditional meta (`go` ds) c a b sample
      _ | Just (params, args, body) <- opened meta e -> do
            -- The parameters are read under fresh names, which no name of this
            -- scope's meets: a known argument is bound to its own, and one the
            -- body reads once stands at its read, where it has its own law.
            fresh <- mapM (mkVariable . snd) params
            let names = zip (map snd params) fresh
                renamed = foldr (uncurry renameFreeVar) body names
                known = [ (q, a) | (q, a) <- zip fresh args, pt a == Deterministic ]
                random = [ (q, a) | (q, a) <- zip fresh args, pt a /= Deterministic, q `Set.member` freeVarsExpr renamed ]
            unless (all (\(q, a) -> readOnceInPlace q a renamed && all (isKnown meta) (Set.toList (freeVarsExpr a))) random) $
              noFields e
            vals <- mapM (toIRGenerate meta . snd) known
            setVariables (zip (map fst known) vals)
            let types = zip fresh (map fst params)
                scope = nodeChainNames body
                -- The body of a binding inside is fetched as the program has it.
                asFetched = [ (p, Expr (makeTypeInfo { rType = t, pType = Deterministic }) (Var q), scope) | (p, q) <- names, Just t <- [lookup q types] ]
                          ++ [ (q, a, scope) | (q, a) <- random ]
                m = enteredScope body names (bindRenamed meta [ (q, rType (getTypeInfo a), a) | (q, a) <- known ])
                m' = m { inPlaceArgs = asFetched ++ inPlaceArgs m }
            -- Annotated anew: a function's body was, with its parameters known.
            go m' ds (reinferGiven (reinferContext m') (recoveredVars m') (unreadArguments m' (foldr (uncurry substituteVar) renamed random))) sample
      _ -> noFields e
    -- A random argument of a function that never reads that parameter, replaced
    -- by a hole: the call is a known value where the others are, and running it
    -- would draw the argument.
    unreadArguments m = clean
      where
        clean e@(Expr t n) = case n of
          Apply _ _ -> fst (spine e)
          _ -> Expr t (fmap clean n)
        spine e@(Expr t n) = case n of
          Apply g a | (g', reads') <- spine g -> (Expr t (Apply g' (if take 1 reads' == [False] && pt a /= Deterministic then hole a else clean a)), drop 1 reads')
          Var f | Map.notMember f (lawEnv m), Just body <- lookup f fns -> (e, parametersRead body)
          _ -> (Expr t (fmap clean n), [])
        parametersRead e = case e of
          Expr _ (Lambda p b) -> (p `Set.member` freeVarsExpr b) : parametersRead b
          _ -> []
        hole (Expr t _) = Expr t { pType = Deterministic, tags = [] } (Constant VAny)
    -- A name that is no local, or one whose value is fixed here.
    isKnown m n = Map.notMember n (lawEnv m) || n `elem` recoveredVars m
    noFields e = refuse (chainName (getTypeInfo e)) "the fields of the value do not show"
    -- A binding, or a saturated call of a top-level function or its bare name:
    -- the parameters, their arguments and the body.
    opened meta e = case flattenApplySpine e of
      (Expr _ (Var f), args) | Just (params, body) <- parametersOf (length args) =<< callee meta f -> Just (params, args, body)
      (l@(Expr _ (Lambda _ _)), args) | Just (params, body) <- parametersOf (length args) l -> Just (params, args, body)
      _ -> Nothing
    -- A top-level function's definition, where it can be compiled here.
    callee meta f = case Map.lookup f entries of
      Just n | n <= maxEntries, Map.notMember f (lawEnv meta), all (`Map.notMember` lawEnv meta) (calls f) -> lookup f fns
      _ -> Nothing
    -- Each call entered is a copy of its body, and the arms of an @if@ may all
    -- call the same function: a chain of such functions is entered only where
    -- the copies stay few.
    maxEntries = 24 :: Int
    fns = functions (compilingProgram meta0)
    calls g = maybe [] (filter (isJust . (`lookup` fns)) . Set.toList . freeVarsExpr) (lookup g fns)
    -- Per non-recursive function, how many bodies entering it copies (lazy: an
    -- entry reads those of the functions it calls).
    entries = LMap.fromList [ (f, min (maxEntries + 1) (1 + entriesIn body)) | (f, body) <- fns, not (recursive f) ]
    entriesIn e = case e of
      Expr _ (Lambda _ b) -> entriesIn b
      Expr _ (IfThenElse _ a b) -> entriesIn a + entriesIn b
      Expr _ (InjF (Named name) ps) | isFieldConstructor (adtDecls meta0) name -> sum (map entriesIn ps)
      Expr _ (Apply _ _) | (h, args) <- flattenApplySpine e -> sum (map entriesIn (h : args))
      Expr _ (Var f) -> Map.findWithDefault 0 f entries
      _ -> 0
    recursive g = g `Set.member` reach Set.empty (calls g)
    reach seen [] = seen
    reach seen (g : gs) | g `Set.member` seen = reach seen gs
                        | otherwise = reach (Set.insert g seen) (calls g ++ gs)
    parametersOf :: Int -> Expr -> Maybe ([(RType, String)], Expr)
    parametersOf 0 body = if isTArrowType (rType (getTypeInfo body)) then Nothing else Just ([], body)
    parametersOf n (Expr ti (Lambda p b)) | TArrow t _ <- rType ti, not (isTArrowType t) =
      (\(ps, body) -> ((t, p) : ps, body)) <$> parametersOf (n - 1) b
    parametersOf _ _ = Nothing
    named n x = case x of
      IRConst _ -> return x
      _ -> do
        v <- mkVariable n
        setVariables [(v, x)]
        return (IRVar v)
    -- One derivative for the whole value: exact where one field was recovered.
    byProduct meta ds e sample = do
      let deriv = productDerivs ds
          at c = toIRInference (covOperandMeta cumulative deriv meta) c e sample
      res <- at cumulative
      pointInverseCoV meta cumulative deriv res (at False)
    -- The CDF, where no bound turns out to be turned around.
    unturned meta ds e sample
      | any staticallyDecreasing (knownDerivs ds) = refuse (chainName (getTypeInfo e)) noCdf
      | otherwise = do
          let increasing = foldr (\d acc -> andIR (IROp OpGreaterThan d (IRConst (VFloat 0))) acc) (IRConst (VBool True)) (knownDerivs ds)
          plainO <- scoped (toIRInference meta True e sample)
          plain <- closeResult sr "increasing" [increasing] plainO
          return (zipResult (IRIf increasing) plain (mkPResult (sealP (IRError noCdf)) dim0 const0 constFalseIR))
    staticallyDecreasing d = case d of
      IRConst (VFloat x) -> x < 0
      _ -> False
    noCdf = "cannot compute a cumulative distribution through a structured value a field of which is read with a"
      ++ " decreasing step (a negative factor, a subtraction from a constant, ...): the value is made where its"
      ++ " fields do not show, so the bound of that one field cannot be turned around"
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

-- | A derivative folded where it is made of literals, so that a chain of
-- shifts reads as the unit it is, and a literal factor as its sign.
literal :: IRExpr -> IRExpr
literal d0 = maybe d0 (IRConst . VFloat) (number =<< fold Map.empty (pruneDeadLetIns d0))
  where
    number v = case v of
      VFloat x | not (isNaN x || isInfinite x) -> Just x
      _ -> Nothing
    fold env d = case d of
      IRConst v -> Just v
      IRVar n -> Map.lookup n env
      IRLetIn n v b -> fold (maybe (Map.delete n env) (\x -> Map.insert n x env) (fold env v)) b
      IRApply (IRLambda n b) v -> fold env (IRLetIn n v b)
      IRUnaryOp OpNeg a -> float negate <$> fold env a
      IROp op a b -> do
        x <- number =<< fold env a
        y <- number =<< fold env b
        case op of
          OpMult -> Just (VFloat (x * y))
          OpDiv | y /= 0 -> Just (VFloat (x / y))
          OpPlus -> Just (VFloat (x + y))
          OpSub -> Just (VFloat (x - y))
          _ -> Nothing
      _ -> Nothing
    float f v = case v of
      VFloat x -> VFloat (f x)
      _ -> v

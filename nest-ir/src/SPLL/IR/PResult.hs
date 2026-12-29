{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE ViewPatterns #-}
-- | The layout of a probability or integrate result: the calling convention
-- between a compiled inference function, its callers and the backends.
--
-- An inference function returns its result as right-nested pairs of fields,
-- in one of two layouts ('ResultLayout'):
--
-- >  (prob, (dim, (branchCount, impossible)))    -- WithBranchCount
-- >  (prob, (dim, impossible))                   -- WithoutBranchCount
--
-- * @prob@: the probability, density or mass, in the semiring the function
--   was compiled in (linear or log space). A 'Double'.
-- * @dim@: how many continuous dimensions the value is a density over; 0 is a
--   discrete mass. An 'Int' ('VInt'), never a float: it counts (task
--   presult-dim-as-int). A @topK@-pruned zero reports 'prunedDim' or more. An
--   impossible result reports 0 ('zeroImpossibleDim').
-- * @branchCount@: how many enumerated branches were traversed. A 'Double'.
--   Present only while branches are counted; 'stripBranchCount' removes it.
-- * @impossible@: a 'Bool', set when the result is a structurally impossible
--   event (design inference-result-side-channels). It is the last field in
--   either layout, and a caller reads it off a callee's result.
--
-- This module is the one definition of that layout. The frontend
-- ('SPLL.Semiring') builds and reads results through 'packFields' and
-- 'fieldOf'; the compiler's branch-count strip and the consumers of an
-- interpreted result ('VProbDim', 'resultImpossible') read it here too.
-- Adding a field is a change to 'ResultField' and 'layoutFields', and the
-- functions below follow.
module SPLL.IR.PResult (
  -- * The layout
  ResultLayout(..), ResultField(..), layoutFields, fieldPath,
  -- * Building and reading the IR encoding
  packFields, fieldOf, projectedFrom, literalFields,
  -- * Field encodings
  prunedDim, isPrunedDim, zeroImpossibleDim,
  -- * Reading an evaluated result
  pattern VProbDim, pattern VProbDimBC, resultImpossible, valueLayout,
  -- * Dropping the branch count
  stripBranchCount, readsAsPackedResult, hidePackedShape
) where

import SPLL.IntermediateRepresentation
import SPLL.IR.Value
import Data.List (isSuffixOf)
import Data.Maybe (isJust, fromMaybe)
import qualified Data.Set as Set
import SPLL.ReservedNames (genSuffix, probSuffix, integSuffix)

-- | Whether a result carries the branch count.
data ResultLayout = WithBranchCount | WithoutBranchCount
  deriving (Show, Eq, Enum, Bounded)

-- | The fields of a result.
data ResultField = FieldProb | FieldDim | FieldBranches | FieldImpossible
  deriving (Show, Eq, Ord, Enum, Bounded)

-- | The fields a layout carries, in tuple order.
layoutFields :: ResultLayout -> [ResultField]
layoutFields WithBranchCount    = [FieldProb, FieldDim, FieldBranches, FieldImpossible]
layoutFields WithoutBranchCount = [FieldProb, FieldDim, FieldImpossible]

-- | The projections that read a field off a packed result, innermost first
-- (the first accessor is applied to the result itself). 'Nothing' when the
-- layout does not carry the field. Field @i@ of @n@ is @i@ second-projections
-- and then a first-projection, except the last field, which is the second
-- component of the innermost pair.
fieldPath :: ResultLayout -> ResultField -> Maybe [Accessor]
fieldPath layout f = case break (== f) (layoutFields layout) of
  (_, [])           -> Nothing
  (before, [_])     -> Just (replicate (length before) AcSnd)
  (before, _)       -> Just (replicate (length before) AcSnd ++ [AcFst])

-- | The IR of a packed result, from the expression of each field the layout
-- carries.
packFields :: ResultLayout -> (ResultField -> IRExpr) -> IRExpr
packFields layout get = foldr1 (\a b -> IRConstruct TgTuple [a, b]) (map get (layoutFields layout))

-- | Read a field off a packed result. An error when the layout does not carry
-- the field: asking for it is a compiler bug.
fieldOf :: ResultLayout -> ResultField -> IRExpr -> IRExpr
fieldOf layout f e = case fieldPath layout f of
  Just path -> foldl (flip IRDestruct) e path
  Nothing   -> error ("SPLL.IR.PResult.fieldOf: " ++ show layout ++ " has no " ++ show f)

-- | The inverse of 'fieldOf': when @e@ is exactly the projection of field @f@
-- off some expression, that expression. Check what it returns: a projection
-- path is a suffix of a longer one, so the dim read off @r@ also reads as the
-- prob off @snd r@.
projectedFrom :: ResultLayout -> ResultField -> IRExpr -> Maybe IRExpr
projectedFrom layout f e = fieldPath layout f >>= \path -> peel (reverse path) e
  where
    peel [] x = Just x
    peel (a:as) (IRDestruct a' x) | a == a' = peel as x
    peel _ _ = Nothing

-- | The fields of a literally constructed result ('packFields' output), in
-- 'layoutFields' order. 'Nothing' when @e@ is not a tuple nest of that width.
literalFields :: ResultLayout -> IRExpr -> Maybe [(ResultField, IRExpr)]
literalFields layout e = zip (layoutFields layout) <$> go (length (layoutFields layout)) e
  where
    go 1 x = Just [x]
    go n (IRConstruct TgTuple [a, rest]) = (a :) <$> go (n - 1) rest
    go _ _ = Nothing

-- | Whether a function body returning this expression would be taken for a
-- packed result by 'stripBranchCount', which knows one by its shape alone.
readsAsPackedResult :: IRExpr -> Bool
readsAsPackedResult e = case e of
  IRLetIn _ _ b -> readsAsPackedResult b
  IRIf _ t f -> readsAsPackedResult t || readsAsPackedResult f
  _ -> isJust (literalFields WithBranchCount e)

-- | The same value with that shape hidden behind a binding of the given fresh
-- name, for a tuple of four or more leaves that is a value and not a result:
-- the body of a lambda computing one lost its third leaf.
hidePackedShape :: Varname -> IRExpr -> IRExpr
hidePackedShape fresh e = case e of
  IRLetIn n v b -> IRLetIn n v (hidePackedShape fresh b)
  IRIf c t f -> IRIf c (hidePackedShape fresh t) (hidePackedShape fresh f)
  IRConstruct TgTuple [a, rest] | readsAsPackedResult e -> IRConstruct TgTuple [a, IRLetIn fresh rest (IRVar fresh)]
  _ -> e

-- | The dim a @topK@-pruned zero reports: far above the real leaf count of
-- any program, and far below an overflow of the dims added to it (products
-- add dims). See 'SPLL.Semiring.prunedP'.
prunedDim :: Int
prunedDim = 2 ^ (30 :: Int)

-- | Whether a dim is a pruned result's ('prunedDim' or above). Folds on a
-- constant dim.
isPrunedDim :: IRExpr -> IRExpr
isPrunedDim (IRConst (VInt d)) = IRConst (VBool (d >= prunedDim))
isPrunedDim d = IROp OpGreaterThan d (IRConst (VInt (prunedDim - 1)))

-- | A function body returning a packed result, made to return dim 0 wherever
-- the result is impossible: the rule for the dim of an impossible result, put
-- where a result leaves its function (task
-- impossible-branch-dimension-semantics; "SPLL.IR.Semiring", "The dim of an
-- impossible result", states it). The flag decides, never the
-- probability: a density that underflows to 0.0 keeps its dim.
--
-- Follows the body to each result it returns, through lets, both arms of an
-- 'IRIf', parameter lambdas and a let whose variable is returned field by
-- field. A result that obeys the rule already is left as it is ('obeys': its
-- dim is a constant 0, its flag a constant 'False', or it is what an inference
-- function returned), so a wrapper around a call costs nothing. Any other
-- tail is a result computed elsewhere, bound to be read; @closure@ says that
-- the function returns a function, whose own results such a tail does not
-- hold, and leaves it alone. @fresh@ is a name the body does not use.
zeroImpossibleDim :: ResultLayout -> Bool -> Varname -> IRExpr -> IRExpr
zeroImpossibleDim layout closure fresh = go Set.empty
  where
    -- @known@: the variables bound to a result that obeys the rule.
    go known e = case e of
      IRLambda n b  -> IRLambda n (go (Set.delete n known) b)
      IRLetIn n v b
        | returnsFieldsOf n b -> IRLetIn n (go known v) b
        | otherwise           -> IRLetIn n v (go (bind known n v) b)
      IRIf c t f    -> IRIf c (go known t) (go known f)
      _ | Just fields <- literalFields layout e -> literal known e fields
        | closure || obeys known e -> e
        | otherwise -> bound e
    -- The flag is copied into the dim only where the copy is small; otherwise
    -- the fields are bound first, so that nothing in them is computed twice.
    -- The branch count stays out of that binding: nothing here reads it, and
    -- 'stripBranchCount' drops it off the result but not off a bound tuple.
    literal known e fields = case guardDim known (get FieldImpossible) (get FieldDim) of
      Just dim -> with (\f -> if f == FieldDim then dim else get f)
      Nothing  -> IRLetIn fresh (packFields WithoutBranchCount get)
        (with (\f -> if f == FieldBranches then get f else guarded WithoutBranchCount f))
      where
        get f = fromMaybe (error ("zeroImpossibleDim: no " ++ show f ++ " in " ++ show e)) (lookup f fields)
        with = packFields layout
    bound e = IRLetIn fresh e (packFields layout (guarded layout))
    -- The fields of the result @fresh@ is bound to.
    guarded l f = case f of
      FieldDim -> IRIf (read' FieldImpossible) zero (read' FieldDim)
      _        -> read' f
      where read' g = fieldOf l g (IRVar fresh)

    -- @if flag then 0 else dim@, with the test pushed into the arms and the
    -- let-block the two share (an @ANY@ test guards every field, and a leaf
    -- block is copied into each), where it often folds away and never hides
    -- that the fields are computed alike.
    guardDim known flag dim = case (flag, dim) of
      _ | pairObeys known flag dim -> Just dim
      (IRConst (VBool True), _) -> Just zero
      (IRIf c i j, IRIf c' a b) | c == c' -> IRIf c <$> guardDim known i a <*> guardDim known j b
      (IRLetIn n v i, IRLetIn n' v' a) | n == n', v == v' -> IRLetIn n v <$> guardDim (bind known n v) i a
      _ | small flag -> Just (IRIf flag zero dim)
      _ -> Nothing
    -- A test the optimizer merges with the flag field's own copy, or that costs
    -- a few comparisons where it cannot: no call and no loop.
    small e = let ns = nodes e in null (drop 40 ns) && not (any costly ns)
    nodes e = e : concatMap nodes (getIRSubExprs e)
    costly e = case e of
      IRApply{}   -> True
      IRBuiltin{} -> True
      _           -> False

    obeys known e = case e of
      IRError _     -> True
      IRVar n       -> n `Set.member` known
      IRLetIn n v b -> obeys (bind known n v) b
      IRIf _ t f    -> obeys known t && obeys known f
      IRApply f _   -> inferenceCallee f
      _ | Just fields <- literalFields layout e
        , Just dim <- lookup FieldDim fields
        , Just flag <- lookup FieldImpossible fields -> pairObeys known flag dim
      _ -> False
    pairObeys known flag dim =
      dim == zero || flag == IRConst (VBool False)
      || case (projectedFrom layout FieldImpossible flag, projectedFrom layout FieldDim dim) of
           (Just (IRVar r), Just (IRVar r')) -> r == r' && r `Set.member` known
           _ -> False
    bind known n v | obeys known v = Set.insert n known
                   | otherwise     = Set.delete n known
    -- A program function's inference function, or a network's: every one
    -- returns a result that obeys the rule.
    inferenceCallee e = case e of
      IRApply f _ -> inferenceCallee f
      IRVar n     -> any (`isSuffixOf` n) [probSuffix, integSuffix]
      _           -> False
    returnsFieldsOf n e = case literalFields layout e of
      Just fields -> and [x == fieldOf layout f (IRVar n) | (f, x) <- fields]
      Nothing     -> False
    zero = IRConst (VInt 0)

-- | The layout of an evaluated result, read off its shape: a third nested
-- pair means the branch count is there (the flag that ends either layout is
-- a 'Bool', never a pair). 'Nothing' for a value that is not a result.
valueLayout :: IRValue -> Maybe ResultLayout
valueLayout (VTuple _ (VTuple _ (VTuple _ _))) = Just WithBranchCount
valueLayout (VTuple _ (VTuple _ _))            = Just WithoutBranchCount
valueLayout _                                  = Nothing

-- | A field of an evaluated result.
valueField :: ResultField -> IRValue -> Maybe IRValue
valueField f v = do
  layout <- valueLayout v
  path <- fieldPath layout f
  foldl (\mx a -> mx >>= project a) (Just v) path
  where
    project AcFst (VTuple a _) = Just a
    project AcSnd (VTuple _ b) = Just b
    project _ _ = Nothing

-- | An evaluated result's probability and dim, in either layout. A result
-- carrying a 'VFloat' dim matches neither pattern, so a leftover float dim
-- fails loudly at its consumer instead of comparing unequal to an integer.
pattern VProbDim :: Double -> Int -> IRValue
pattern VProbDim p d <- (probDimOf -> Just (p, d))

-- | An evaluated result's probability, dim and branch count; only the
-- 'WithBranchCount' layout matches.
pattern VProbDimBC :: Double -> Int -> Double -> IRValue
pattern VProbDimBC p d bc <- (probDimBCOf -> Just (p, d, bc))

probDimOf :: IRValue -> Maybe (Double, Int)
probDimOf v = case (valueField FieldProb v, valueField FieldDim v) of
  (Just (VFloat p), Just (VInt d)) -> Just (p, d)
  _                                -> Nothing

probDimBCOf :: IRValue -> Maybe (Double, Int, Double)
probDimBCOf v = case (probDimOf v, valueField FieldBranches v) of
  (Just (p, d), Just (VFloat bc)) -> Just (p, d, bc)
  _                               -> Nothing

-- | The impossibility flag of an evaluated result, when it is one.
resultImpossible :: IRValue -> Maybe Bool
resultImpossible v = case valueField FieldImpossible v of
  Just (VBool imp) -> Just imp
  _                -> Nothing

-- | Strip the branch-count field from all probability-mode functions in the
-- environment: their results go from the 'WithBranchCount' layout to
-- 'WithoutBranchCount'. Applied after compilation and before optimisation when countBranches = False.
-- Two-step: (1) rewrite bc extractions throughout the body to a constant 0 and shift
-- the following field's extraction up one level; (2) peel through wrappers to collapse
-- the outermost (prob, (dim, (bc, imposs))) result to (prob, (dim, imposs)).
-- The impossibility flag is NOT stripped: it is the last field either way, and a
-- called function's callers read it (see 'SPLL.Semiring.unpackResult').
--
-- A generate function can call an inference function too: a 'collapse'
-- operand's moments weigh a mixture's arms by its condition's probability,
-- and that condition may be a call (a helper-extract rewrite of the
-- corpus program collapseMixture found it).
-- Its projections off such a call shift like any caller's, but the generate
-- body is not an inference result, so it is rewritten with 'stripGen': no
-- 'stripOuterTriple' (a sampled four-tuple is a value, not a packed result),
-- and only a call whose head is an inference function's name counts as a
-- callee result (a sampled tuple from a @_gen@ call keeps every field).
stripBranchCount :: IREnv -> IREnv
stripBranchCount (IREnv funcs adtDecls'' consts) = IREnv (map stripGroup funcs) adtDecls'' consts
  where
    stripGroup fg = fg { probFun  = fmap stripFun (probFun fg)
                       , integFun = fmap stripFun (integFun fg)
                       , normalFun = fmap stripFun (normalFun fg)
                       , genFun = fmap stripGen (genFun fg) }
    -- In an inference body any call may return a packed result (a closure
    -- parameter applied to the sample is one), except a call of a generate
    -- function: its value is a sample, whatever its shape. The deterministic-
    -- application leaf binds @mk_gen(s1)(s2)(s3)(s4)@ to compare it against
    -- the query, and a four-deep tuple read as a callee's result lost its
    -- last fields (task trajectory-tail-bound-as-tuple-type-error).
    stripFun (expr, doc) = (strip (not . callsNamed generateNames) True Set.empty expr, doc)
    stripGen (expr, doc) = (strip (callsNamed inferenceNames) False Set.empty expr, doc)

    inferenceNames = Set.fromList (concat [ [groupName fg ++ probSuffix | isJust (probFun fg)]
                                           ++ [groupName fg ++ integSuffix | isJust (integFun fg)]
                                         | fg <- funcs ])
    generateNames = Set.fromList [ groupName fg ++ genSuffix | fg <- funcs, isJust (genFun fg) ]
    callsNamed names e = case e of
      IRApply f _ -> callsNamed names f
      IRVar n -> n `Set.member` names
      _ -> False

    -- Scope-aware rewrite. @callResults@ holds the variables currently bound to
    -- ANOTHER function's result tuple: that callee's own body was collapsed by
    -- 'stripOuterTriple', so it now returns three fields and projections off it
    -- shift up one level. A variable bound to a locally packed result keeps its
    -- full width -- 'stripOuterTriple' only fires at a lambda body -- so its
    -- projections must NOT shift.
    --
    -- That distinction is structural, not lexical. The predecessor of this
    -- function asked whether the variable's NAME came from 'mkVariable'
    -- ("l_<digits>_<suffix>"), which is true of both kinds, and so mis-shifted
    -- any hoisted local result tuple. That forced call sites to keep such
    -- tuples inline as a workaround (the body-factor binding in the
    -- witnessed-let case), which in turn is what made per-field re-wrapping of
    -- let-in blocks the only option there.
    --
    -- @isCall@ decides which applications return a callee result, and @outer@
    -- whether a lambda body is a function's packed result ('stripOuterTriple').
    strip :: (IRExpr -> Bool) -> Bool -> Set.Set Varname -> IRExpr -> IRExpr
    strip isCall outer = go
     where
     go callResults e = case e of
      -- Projections off a callee's result: the bc slot is gone (read 0), and
      -- the flag that followed it moves up into the slot bc vacated.
      _ | Just (IRVar x) <- projectedFrom WithBranchCount FieldBranches e, x `Set.member` callResults
          -> IRConst (VFloat 0)
        | Just r@(IRVar x) <- projectedFrom WithBranchCount FieldImpossible e, x `Set.member` callResults
          -> fieldOf WithoutBranchCount FieldImpossible r
      -- Binding forms: rebind the name, so shadowing cannot leak a stale
      -- classification into an inner scope.
      --
      -- A value that holds a callee result in one arm is read as one in every
      -- arm, so an arm that packs a result locally (an impossible fallback
      -- beside a guarded call) is collapsed to the callee's width too. Left
      -- at full width, one 'IRIf' answered two layouts and the shifted flag
      -- projection read a tuple on the local arm (task
      -- ir-contract-violations-in-compiler-output,
      -- higher-order/namedFunctionCurriedWitness).
      IRLetIn n v irBody ->
        let v' = go callResults v
            callee = holdsCalleeResult isCall outer callResults v
        in IRLetIn n (if callee then stripLocalArms v' else v')
                     (go (rebind n callee callResults) irBody)
      IRLambda n irBody ->
        IRLambda n ((if outer then stripOuterTriple else id) (go (rebind n False callResults) irBody))
      -- A tensor map's lambda is an enumeration LOOP binder, not a function
      -- body, so it gets the rebind but NOT 'stripOuterTriple' -- which exists
      -- to collapse the result triple a compiled function returns. Before task
      -- retire-irenumsum the loop was @IREnumSum@/@IRLogEnumSum@, a
      -- constructor of its own that could not be confused with a lambda; now
      -- that it is a 'BMap' over an 'IRLambda', the distinction has to be made
      -- here or the generic 'IRLambda' arm above would claim it.
      IRBuiltin BMap [IRLambda n lamBody, t] ->
        IRBuiltin BMap [ IRLambda n (go (rebind n False callResults) lamBody)
                       , go callResults t ]
      _ -> irDescend (go callResults) e

    rebind n True  = Set.insert n
    rebind n False = Set.delete n

    -- Does this bound value come from calling a function whose body we just
    -- collapsed? Only an application does; a locally assembled 'IRConstruct'
    -- keeps its four fields. Both branch forms must agree, and an alias
    -- inherits the classification of what it aliases.
    --
    -- A redex of a literal lambda is classified by what the lambda returns
    -- (it is read before rewriting, as the lambda arm above leaves it). A
    -- packed result triple, which that arm collapses ('stripOuterTriple'),
    -- answers at the callee's width; any other tuple the body assembles is a
    -- value and keeps every field; a body ending in anything else falls back
    -- to @isCall@. In a probability function @isCall@ is @const True@, and
    -- the deterministic-application leaf binds
    -- @(\\p2 -> (s1, (p2, (s3, 0.0)))) (s1 + s2)@ to compare it against the
    -- sample: read as a callee's result, the third and fourth fields of that
    -- value were shifted like a result's bc and flag (task
    -- trajectory-tail-bound-as-tuple-type-error).
    --
    -- Only where that arm collapses it, i.e. under @outer@. A generate body
    -- ('stripGen') keeps every lambda body at full width, so a packed triple
    -- in a redex there stays four fields wide and is read as a local value:
    -- a 'collapse' operand's moments bind an inlined probability of its
    -- condition (@(\\k -> (cdf, (0, (1.0, False)))) 0.25@, the draw-intro
    -- rewrite of collapseMixture) and, read as a callee result, the shifted
    -- flag projection read @(1.0, False)@ as a Bool (the regression of
    -- 415173b, task trajectory-tail-bound-as-tuple-type-error).
    --
    -- A redex whose body ends in something other than a tuple is classified
    -- by that body, its parameter bound to what the argument is: the
    -- deterministic-application leaf binds @(\\y -> mk_gen(s1)(y)) s2@ where
    -- a @draw y = s2@ alias precedes a helper call, and the redex itself is
    -- no call of a generate function, so @isCall@ read the sampled four-tuple
    -- as a callee's result and shifted its last two fields (task
    -- alias-before-helper-built-tuple-tail-approx-type-error).
    holdsCalleeResult isCall outer env v = case v of
      IRApply (IRLambda n irBody) arg
        | tails <- returnedTuples irBody, not (null tails) ->
            outer && any isPackedTriple tails
        | otherwise ->
            holdsCalleeResult isCall outer (rebind n (holdsCalleeResult isCall outer env arg) env) irBody
      -- A call handed a closure that returns a packed result is read as one:
      -- that closure's body is collapsed by the lambda arm (under @outer@), so
      -- what the call returns -- the closure's result, which the compiler
      -- unpacks as a 'PResult' -- is three fields wide. The callee may be a
      -- generate function (@f_gen(\\x -> packed)@, a function-valued random
      -- argument applied by a named higher-order function, whose call
      -- @isCall@ excludes), so this is asked independently of @isCall@ (task
      -- integ-of-called-function-value-main-integ-type-error,
      -- higher-order/hoTopLevel, namedHofRandomFunctionArg).
      IRApply _ _      -> isCall v || (outer && any returnsPackedResult (spineArgs v))
      IRVar x          -> x `Set.member` env
      IRLetIn n b irBody -> holdsCalleeResult isCall outer (rebind n (holdsCalleeResult isCall outer env b) env) irBody
      IRIf _ t f       -> holdsCalleeResult isCall outer env t || holdsCalleeResult isCall outer env f
      _                -> False

    -- The tuples a lambda body returns, through its let-bindings, both arms
    -- of an 'IRIf' and nested literal-lambda redexes (a let too); empty when
    -- some arm ends in anything but a tuple construction.
    returnedTuples e = case e of
      IRLetIn _ _ irBody -> returnedTuples irBody
      IRApply (IRLambda _ irBody) _ -> returnedTuples irBody
      IRIf _ t f -> case (returnedTuples t, returnedTuples f) of
        (ts@(_:_), fs@(_:_)) -> ts ++ fs
        (ts, []) | isError f -> ts
        ([], fs) | isError t -> fs
        _ -> []
      IRConstruct TgTuple _ -> [e]
      _ -> []
    isError (IRError _) = True
    isError _ = False

    -- The arguments of an application spine, @f a b@ giving @[b, a]@.
    spineArgs (IRApply f a) = a : spineArgs f
    spineArgs _ = []

    -- A closure (possibly curried, let-bound or selected by an 'IRIf') whose
    -- body returns a packed result triple.
    returnsPackedResult e = case e of
      IRLambda _ irBody -> returnsPackedResult irBody || any isPackedTriple (returnedTuples irBody)
      IRLetIn _ _ irBody -> returnsPackedResult irBody
      IRIf _ t f -> returnsPackedResult t || returnsPackedResult f
      _ -> False
    isPackedTriple = isJust . literalFields WithBranchCount

    -- Collapse (prob, (dim, _)) → (prob, dim) peeling through IRLambda/IRLetIn wrappers,
    -- and through the query-type guard's IRIf (whose then-branch carries the real triple;
    -- the else-branch is an IRError, left untouched by the catch-all).
    --
    -- One literal shape is matched for the triple, 'packFields' 'WithBranchCount', which
    -- both 'SPLL.Semiring.packResult' and 'SPLL.AutoNeural.makeProb' build.
    stripOuterTriple (IRLambda n irBody)         = IRLambda n (stripOuterTriple irBody)
    stripOuterTriple (IRLetIn n v irBody)        = IRLetIn n v (stripOuterTriple irBody)
    stripOuterTriple (IRIf c t e)              = IRIf c (stripOuterTriple t) (stripOuterTriple e)
    stripOuterTriple e
      | Just fields <- literalFields WithBranchCount e =
          packFields WithoutBranchCount (\f -> fromMaybe (error "stripOuterTriple: missing field") (lookup f fields))
      | otherwise = e

    -- 'stripOuterTriple' through the arms of a bound value only: a lambda in
    -- a bound value is a closure, not that value's result.
    stripLocalArms (IRLetIn n v irBody) = IRLetIn n v (stripLocalArms irBody)
    stripLocalArms (IRIf c t e) = IRIf c (stripLocalArms t) (stripLocalArms e)
    stripLocalArms e@(IRConstruct TgTuple _) = stripOuterTriple e
    stripLocalArms e = e

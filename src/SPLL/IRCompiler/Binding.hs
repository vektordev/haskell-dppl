-- | Binding resolution: the one application rule ('Binding'), entering a
-- callee's scope, field reads, and the inversion helpers the engines share.
module SPLL.IRCompiler.Binding (
  resolveBinding,
  bindInline,
  leadingArgBinding,
  replaceSpineArg,
  enterBindingScope,
  enteredScope,
  bindRenamed,
  deadBinding,
  drawsUnread,
  knownValue,
  spineAbove,
  withoutUnreadArguments,
  withoutUnreadBindings,
  readsOnlyScope,
  calleeBodyInScope,
  equivalentChainName,
  inverseDerivative,
  theProbIndex,
  extendMetaForLambda,
  occursUnderFieldCtor,
  wildcardLeafSumBound,
  fieldStepIR,
  setFieldIR,
  tupleLeafPaths,
  varFieldReads,
  readsAFieldTwice,
  readsFieldsApart,
  passedToOneSlot,
  wildcardOf,
  fieldDomainOf,
  reinferRecovered,
  usesThroughBinders,
  mkDeepAnyCheck,
  mkSafeInvExpr,
  enterCall,
  inAnotherCall,
  drawnFunctions,
  visibleFunctions,
  subTerms,
  reachedTerms,
  appliedNames
) where

import SPLL.ReservedNames (distributionPrimitiveNames)
import SPLL.IntermediateRepresentation
import SPLL.Lang.Lang
import SPLL.Lang.Types
import SPLL.Typing.RType
import PredefinedFunctions
import SPLL.Analysis (enumerableDomain)
import SPLL.Typing.PType
import Data.Maybe
import Data.List (nub, isPrefixOf)
import SPLL.Typing.ForwardChaining
import SPLL.Typing.ModalityInfer (reinferGiven, reinferGivenLaws, lambdaParamLaw)
import SPLL.Semiring
import Control.Monad (forM, guard)
import Data.Monoid (Any(..))
import qualified Data.Map.Lazy as LMap
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import GHC.Stack (HasCallStack)
import SPLL.IRCompiler.Monad

-- | Resolve the application @l v@ ('Binding'). Partial like
-- 'equivalentLambda': the probabilistic 'Apply' arm checks first that the head
-- resolves to a lambda.
resolveBinding :: CompilerMetadata -> Expr -> Expr -> Binding
resolveBinding meta l v = Binding
  { bindHead = l, bindArg = v, bindLambda = lamCN, bindVar = param
  , bindBodyCN = bodyCN, bindTag = tag
  , bindOccs = fromMaybe [] (Map.lookup lamCN (lambdaVarOccurrences (fcData meta)))
  , bindBody = if null tag then reinferRecovered meta (recoveredVars meta) (exprWithCN meta bodyCN)
                             else exprWithCN meta bodyCN
  , bindOuterVars = snd (unwrapLambdas (fcData meta) bodyCN)
  , bindLeadingArg = False
  , bindScope = scope, bindTopLevel = fst <$> spine }
  where
    (lamCN, param, bodyCN, tag) = equivalentLambda "resolveBinding" (fcData meta) (chainName (getTypeInfo l))
    -- The top-level function whose lambda spine holds the resolved lambda, and
    -- the parameters of that spine enclosing it.
    spine = listToMaybe [ (f, ps) | (f, e) <- functions (compilingProgram meta)
                                  , Just ps <- [spineAbove lamCN e] ]
    scope
      | null tag = Just []
      | Just (f, params) <- spine = if null params then Just [] else do
          (Expr _ (Var g), args) <- Just (flattenApplySpine (reinferRecovered meta (recoveredVars meta) l))
          if g == f && length args == length params
               && all ((== Deterministic) . pType . getTypeInfo) args
            then Just (zip params args)
            else Nothing
      | readsOnlyScope meta [param] (exprWithCN meta bodyCN) = Just []
      | otherwise = Nothing

-- | Whether a binding's body factor may be compiled inline, in this scope: its
-- body is meaningful here ('bindScope' with no leading parameter to bind) and
-- it is not a top-level function's ('bindTopLevel'). A leading-argument
-- binding's body is the call it was taken from, which is meaningful here by
-- construction.
bindInline :: Binding -> Bool
bindInline b = bindLeadingArg b || (bindScope b == Just [] && isNothing (bindTopLevel b))

-- | A call of a top-level function whose leading arguments are not all
-- deterministic: @f a1 .. an@, saturated, with @a_i@ (@i < n@) the first
-- random argument. The binding of @f@'s i-th parameter to @a_i@ is taken
-- first, in parameter order, as a curried lambda in place binds
-- (@(\p1 -> (\p2 -> body) a2) a1@, which CalleeNormalize makes of
-- @(\p1 -> \p2 -> body) a1 a2@). Taking the last parameter first instead, as
-- the call's own outermost application would, leaves the body reading a
-- parameter bound to a random argument, which no engine can do.
--
-- The witness of @p_i@ is read from forward chaining's per-invocation copy of
-- @f@'s body, seeded at the call's observed result. The body factor is the
-- call itself with @a_i@ replaced by the recovered variable, so the next
-- random argument is bound by the next step, and once only the last one is
-- left, the ordinary binding of the call ('namedCall') takes over. Nothing is
-- inlined: @f@'s body is never compiled here by this binding, whose body is
-- the call.
--
-- 'Nothing' where the shape is not that. The body factor reads the recovered
-- variable as an argument rather than in a slot of the observation, so an
-- @ANY@ in its witnessing slot is refused at run time ('bindLeadingArg' makes
-- it not single-use).
leadingArgBinding :: CompilerMetadata -> Expr -> CompilerMonad (Maybe Binding)
leadingArgBinding meta expr0
  | not (isTArrowType (rType (getTypeInfo expr)))
  , (Expr _ (Var f), args) <- flattenApplySpine expr
  , Just (TArrow _ _, True) <- lookup f (typeEnv meta)
  , i <- length (takeWhile isDet args)
  , i < length args - 1
  , Just (Expr _ (Lambda param _)) <- lambdaAt i <$> lookup f (functions (compilingProgram meta))
  = do
      let prefix = spinePrefixes expr !! i
          ai = args !! i
          b0 = resolveBinding meta prefix ai
      fresh <- mkVariable param
      let wVar = Expr ((getTypeInfo ai) { pType = Deterministic }) (Var fresh)
      return (Just b0 { bindVar = fresh, bindBody = replaceSpineArg (length args - 1 - i) wVar expr
                      , bindOccs = [chainName (getTypeInfo ai)], bindOuterVars = []
                      , bindLeadingArg = True, bindScope = Just [], bindTopLevel = Nothing })
  | otherwise = return Nothing
  where
    expr = reinferRecovered meta (recoveredVars meta) expr0
    isDet a = pType (getTypeInfo a) == Deterministic
    lambdaAt :: Int -> Expr -> Expr
    lambdaAt 0 e = e
    lambdaAt k (Expr _ (Lambda _ b)) = lambdaAt (k - 1) b
    lambdaAt _ e = e
    -- The spine's own nodes, head first: @[f, f a1, f a1 a2, ..]@.
    spinePrefixes e@(Expr _ (Apply g _)) = spinePrefixes g ++ [e]
    spinePrefixes e = [e]

-- | Replace the argument @k@ applications up from the end of a curried call
-- spine (@k = 0@ is the last argument).
replaceSpineArg :: Int -> Expr -> Expr -> Expr
replaceSpineArg 0 w (Expr t (Apply g _)) = Expr t (Apply g w)
replaceSpineArg k w (Expr t (Apply g a)) = Expr t (Apply (replaceSpineArg (k - 1) w g) a)
replaceSpineArg _ _ e = e

-- | Make a binding's body meaningful in this scope: each leading parameter of
-- 'bindScope' is renamed to a fresh variable let-bound to its argument, and
-- recorded as recovered, exactly as 'enumerateAppliedLambda' binds its loop
-- variable. Answers the extended metadata and the renamed body, or 'Nothing'
-- where 'bindScope' says the body cannot be compiled here. No leading
-- parameter (the common case) binds nothing and answers the body as it is.
enterBindingScope :: CompilerMetadata -> Binding -> CompilerMonad (Maybe (CompilerMetadata, Expr))
enterBindingScope meta0 b = case bindScope b of
  Nothing -> return Nothing
  Just leading -> do
    renames <- forM leading $ \(param, arg) -> do
      fresh <- mkVariable param
      argIR <- toIRGenerate meta0 arg
      setVariables [(fresh, argIR)]
      return (param, fresh, rType (getTypeInfo arg))
    let meta = enteredScope (bindBody b) [ (param, fresh) | (param, fresh, _) <- renames ]
                 (bindRenamed meta0 [ (fresh, rty, arg) | ((_, arg), (_, fresh, rty)) <- zip leading renames ])
    let scopedBody = foldr (\(param, fresh, _) -> renameFreeVar param fresh) (bindBody b) renames
    return (Just (withBindingLaw meta b (bindVar b), scopedBody))

-- | Record a callee body entered here with these leading parameters renamed
-- to fresh names ('enteredScopes'), for the anchors materialized in it.
enteredScope :: Expr -> [(String, String)] -> CompilerMetadata -> CompilerMetadata
enteredScope _ [] meta = meta
enteredScope calleeBody renames meta =
  meta { enteredScopes = (nodeChainNames calleeBody, renames) : enteredScopes meta }

-- | The metadata once each of these fresh variables is let-bound to its
-- (deterministic) argument: in scope, recovered, and where the argument is a
-- lambda this compile can see, recorded in 'boundLambdas'.
bindRenamed :: CompilerMetadata -> [(String, RType, Expr)] -> CompilerMetadata
bindRenamed meta [] = meta
bindRenamed meta binds =
  meta { typeEnv = [ (fresh, (rty, hasInf rty)) | (fresh, rty, _) <- binds ] ++ typeEnv meta
       , boundLambdas = [ (fresh, lam) | (fresh, _, arg) <- binds, Just lam <- [visibleLambda arg] ]
                        ++ boundLambdas meta
       , lawEnv = foldr (\(fresh, _, arg) -> Map.insert fresh ((boundAt (nodeLaw meta arg)) { bvRecovered = True })) (lawEnv meta) binds }
  where
    hasInf (TArrow (TArrow _ _) _) = True
    hasInf _ = False
    visibleLambda e@(Expr _ (Lambda _ _)) = Just e
    visibleLambda (Expr _ (Var n)) = lookup n (boundLambdas meta)
    visibleLambda _ = Nothing

-- | The body of the lambda applied at an @Apply l v@ node, when the application
-- is a *dead* binding: the bound variable has no occurrence in that body, so the
-- argument's value is never read and @p(l v = s) = p(body = s)@.
--
-- 'Nothing' when the callee does not resolve to a lambda at all, or when the
-- binding is live. Total where 'equivalentLambda' is partial, because the
-- Bottom-argument arm asks the question about callees the tractable arms never
-- reach: an unknown chain name answers "not a dead binding" rather than
-- crashing. A chain name that resolves to a lambda but carries no
-- 'lambdaVarOccurrences' entry counts as dead, matching the @fromMaybe []@ the
-- probabilistic arm's own check uses.
--
-- The body is compiled in the current scope, given with the metadata for it. It
-- may read only names in scope here: a lambda reached through an application --
-- @(\a -> \b -> a) 0.0 v@, where @l@ is @(\a -> ..) 0.0@ -- has a body reading
-- @a@, which that inner application binds and this scope never entered
-- (fuzz-admission-oracle-bugs item 7). Such a binding is left to the general
-- arms. The leading parameters of a top-level function are read as the arguments
-- of the call, not as what this scope has under their names (@f x y a = (a, x)@
-- called as @f z Normal x@): a local variable stands for itself, and any other
-- known argument is bound to a fresh name. A random one has its own binding first.
deadBinding :: CompilerMetadata -> Expr -> Maybe (CompilerMonad (CompilerMetadata, Expr))
deadBinding meta l = do
  let fcd = fcData meta
  let cn = chainName (getTypeInfo l)
  _ <- Map.lookup cn (chainNameInfo fcd)
  (resolvedCN, info, _) <- findEquivalentExpression fcd cn
  bodyCN <- case info of
    LambdaInfo _ b -> Just b
    _ -> Nothing
  let lamBody = exprWithCN meta bodyCN
      free = freeVarsExpr lamBody
      (function, leading) = fromMaybe ("", []) (listToMaybe
        [ (f, ps) | (f, e) <- functions (compilingProgram meta), Just ps <- [spineAbove resolvedCN e] ])
      readLeading = filter (`Set.member` free) leading
  guard (null (fromMaybe [] (Map.lookup resolvedCN (lambdaVarOccurrences fcd))))
  guard (readsOnlyScope meta readLeading lamBody)
  args <- case flattenApplySpine (reinferRecovered meta (recoveredVars meta) l) of
    _ | null readLeading -> Just []
    (Expr _ (Var f), as) | f == function, length as == length leading -> Just [ pa | pa@(p, _) <- zip leading as, p `elem` readLeading ]
    _ -> Nothing
  let isItself (p, a) = case a of { Expr _ (Var n) -> n == p; _ -> False }
      -- A declaration or a primitive (@f Normal b@) is drawn at every read, so it
      -- stands for the argument only where the body evaluates it at most once.
      isValue n = Map.member n (lawEnv meta) && n `notElem` bindersOf lamBody
      -- Put in one after the other, @f y x@ of @f x y@ would read one of them twice.
      standsForItself (p, a) = case a of
        Expr _ (Var n) -> (isValue n || evaluatedOnceInPlace p a lamBody) && (n == p || n `notElem` readLeading)
        _ -> False
      isKnown a = pType (getTypeInfo a) == Deterministic
      entered = filter (\pa -> not (isItself pa && isKnown (snd pa))) args
  guard (all (\pa -> standsForItself pa || isKnown (snd pa)) entered)
  return $ if null entered then return (meta, lamBody) else do
    reads' <- forM entered $ \(p, a) ->
      if standsForItself (p, a) then return (p, a, Nothing) else do
        fresh <- mkVariable p
        aIR <- toIRGenerate meta a
        setVariables [(fresh, aIR)]
        return (p, Expr ((getTypeInfo a) { pType = Deterministic, tags = [] }) (Var fresh), Just fresh)
    let scope = nodeChainNames lamBody
        nameOf a = case a of { Expr _ (Var n) -> n; _ -> "" }
        m0 = enteredScope lamBody [ (p, nameOf r) | (p, r, _) <- reads' ]
               (bindRenamed meta [ (fresh, rType (getTypeInfo r), a) | ((_, a), (_, r, Just fresh)) <- zip entered reads' ])
        m = m0 { inPlaceArgs = [ (p, r, scope) | (p, r, _) <- reads' ] ++ inPlaceArgs m0 }
        placed = foldr (\(p, r, _) -> substituteVar p r) lamBody reads'
        openLaws = Map.fromList [ (nameOf r, nodeLaw meta a) | ((_, a), (_, r, Nothing)) <- zip entered reads', not (isKnown a) ]
    return (m, reinferGivenLaws (reinferContext m) (recoveredVars m) openLaws placed)
  where
    bindersOf e = case e of
      Expr _ (Lambda x b) -> x : bindersOf b
      _ -> concatMap bindersOf (getSubExprs e)

-- | Whether generating an expression draws though its value is known: it calls a
-- function that draws and never reads what it drew (@g y = f y Normal@ with
-- @f y x = (y, y)@).
drawsUnread :: CompilerMetadata -> Expr -> Bool
drawsUnread meta e = or [ f `Set.member` drawing | f <- Set.toList (freeVarsExpr e), Map.notMember f (lawEnv meta) ]
  where
    fns = [ (f, freeVarsExpr b) | (f, b) <- functions (compilingProgram meta) ]
    drawing = grow (Set.fromList distributionPrimitiveNames)
    grow known = let more = Set.union known (Set.fromList [ f | (f, vs) <- fns, not (Set.null (Set.intersection vs known)) ])
                 in if Set.size more == Set.size known then known else grow more

-- | The value of a known expression, compared with the observation. Refused where
-- generating it would draw ('drawsUnread').
knownValue :: CompilerMetadata -> Expr -> CompilerMonad IRExpr
knownValue meta e
  | drawsUnread meta e = refuse (chainName (getTypeInfo e)) ("a value that is known, but whose computation calls a function that"
      ++ " draws an argument nothing reads, is not compared against a query: generating it would draw")
  | otherwise = toIRGenerate meta e

-- | A call of a top-level function with a hole for each random argument whose
-- parameter the function never reads: that argument integrates out to one, and
-- without it the call is a known value where its other arguments are. An argument
-- of known value that generating would draw for (@fst (True, Uniform)@) goes too. With
-- @everywhere@, also the calls inside the expression. 'Nothing' where there is
-- none.
withoutUnreadArguments :: Bool -> CompilerMetadata -> Expr -> Maybe Expr
withoutUnreadArguments everywhere meta e0 = if changed then Just e1 else Nothing
  where
    (Any changed, e1) = go e0
    go e = do
      e'@(Expr t n) <- holes e
      if everywhere then Expr t <$> traverse go n else return e'
    holes e = case flattenApplySpine e of
      (Expr _ (Var f), args)
        | Map.notMember f (lawEnv meta), Just fBody <- lookup f (functions (compilingProgram meta))
        , unread <- [ not r && (pType (getTypeInfo a) /= Deterministic || drawsUnread meta a) | (a, r) <- zip args (reads' fBody ++ repeat True) ]
        , or unread -> (Any True, fill (reverse unread) e)
      _ -> (Any False, e)
    reads' b = case b of
      Expr _ (Lambda p inner) -> (p `Set.member` freeVarsExpr inner) : reads' inner
      _ -> []
    fill (u : us) (Expr t (Apply g a)) = Expr t (Apply (fill us g) (if u then hole a else a))
    fill _ x = x
    hole (Expr t _) = Expr t { pType = Deterministic, tags = [] } (Constant VAny)

-- | An expression without the bindings in it whose variable is never read.
withoutUnreadBindings :: Expr -> Expr
withoutUnreadBindings (Expr t n) = case withoutUnreadBindings <$> n of
  Apply (Expr _ (Lambda x b)) _ | x `Set.notMember` freeVarsExpr b -> b
  n' -> Expr t n'

-- | The parameters of a curried lambda enclosing the one at a chain name.
spineAbove :: ChainName -> Expr -> Maybe [String]
spineAbove cn = go []
  where
    go acc e@(Expr _ (Lambda p b))
      | chainName (getTypeInfo e) == cn = Just (reverse acc)
      | otherwise = go (p : acc) b
    go _ _ = Nothing

-- | Does @e@ read only names in scope at this point of the compile (bound
-- locally, a top-level function, a distribution primitive), apart from
-- @binders@? Every arm that compiles a callee's lambda body in the caller's
-- scope -- the dead-binding shortcut, 'enumerateAppliedLambda' -- needs this:
-- a lambda reached through an application (@(\a -> \b -> a) 0.0 v@, where
-- the callee is @(\a -> ..) 0.0@) has a body reading @a@, which that inner
-- application binds and this scope never entered, and compiling it here died
-- on an unbound name (fuzz-admission-oracle-bugs item 7). Such a callee is
-- left to the arms that compile the application as a whole.
readsOnlyScope :: CompilerMetadata -> [String] -> Expr -> Bool
readsOnlyScope meta binders e = all inScope (Set.toList (freeVarsExpr e))
  where
    Program{functions=fs} = compilingProgram meta
    inScope v = v `elem` binders || isJust (lookup v (typeEnv meta)) || isJust (lookup v fs)
                || v `elem` distributionPrimitiveNames

-- | 'readsOnlyScope' for the lambda a callee resolves to, its own parameter
-- bound. A callee that resolves to no lambda is not this check's business.
calleeBodyInScope :: CompilerMetadata -> Expr -> Bool
calleeBodyInScope meta l = case findEquivalentExpression (fcData meta) (chainName (getTypeInfo l)) of
  Just (lamCN, LambdaInfo _ bodyCN, _) ->
    readsOnlyScope meta [ n | Expr _ (Lambda n _) <- [exprWithCN meta lamCN] ] (exprWithCN meta bodyCN)
  _ -> True

-- | As 'equivalentLambda', but where only the resolved chain name is wanted and
-- the expression behind it need not be a lambda.
equivalentChainName :: String -> FCData -> ChainName -> ChainName
equivalentChainName ctx fcd cn = case findEquivalentExpression fcd cn of
  Just (equivCN, _, _) -> equivCN
  Nothing -> error (ctx ++ ": chain name '" ++ cn ++ "' has no equivalent expression")

-- | The derivative of an inverse with respect to the variable it solves for.
-- Declared alongside the inverse body, so a miss is a gap in the InjF table.
inverseDerivative :: String -> String -> [(String, IRExpr)] -> IRExpr
inverseDerivative name v derivs = fromMaybe
  (error ("The inverse of InjF '" ++ name ++ "' declares no derivative for '" ++ v ++ "'"))
  (lookup v derivs)

-- | The index of the single probabilistic parameter, on the paths whose guard
-- has already established that there is exactly one.
theProbIndex :: String -> [Expr] -> Int
theProbIndex name params = fromMaybe
  (error ("InjF '" ++ name ++ "' was selected for single-probabilistic-parameter inference, but no parameter is probabilistic"))
  (getProbIndex params)

-- | Extend the type environment for a Lambda parameter: determine whether the
-- parameter itself takes a function argument (hasInference = True, so that
-- downstream Var lookups append _gen/_prob/_integ suffixes when the parameter is
-- applied) or is a plain value (False).
extendMetaForLambda :: CompilerMetadata -> TypeInfo -> String -> CompilerMetadata
extendMetaForLambda meta t name =
  let paramRType = case rType t of
        TArrow p _ -> p
        other -> error ("extendMetaForLambda: parameter '" ++ name ++ "' of a non-function type " ++ show other)
      hasInference = case paramRType of { TArrow (TArrow _ _) _ -> True; _ -> False }
  in meta { typeEnv = (name, (paramRType, hasInference)) : typeEnv meta
          , lawEnv = Map.insert name (boundAt (lambdaParamLaw t)) (lawEnv meta) }

-- | Whether variable @x@ occurs free in @e@ underneath a field constructor
-- (@Cons@, @TCons@, a user ADT constructor). Shadowing-aware, and followed
-- through binders as 'usesThroughBinders' is: in @draw y = x in (y, y + 1.0)@
-- the value of @x@ reaches two fields through @y@, and a single witness
-- would drop the other one.
occursUnderFieldCtor :: [ADTDecl] -> String -> Expr -> Bool
occursUnderFieldCtor adtDs x = go False
  where
    go under (Expr _ (Var n)) = under && n == x
    go _ (Expr _ (Lambda n _)) | n == x = False
    go under (Expr _ (Apply (Expr _ (Lambda y b)) arg))
      | y /= x && x `Set.member` freeVarsExpr arg && occursUnderFieldCtor adtDs y b = True
      | y == x = go under arg
      | otherwise = go under arg || go under b
    go under e@(Expr _ (InjF (Named n) _)) | isFieldConstructor adtDs n = any (go True) (getSubExprs e)
                                           | otherwise = any (go under) (getSubExprs e)
    go under e = any (go under) (getSubExprs e)

-- | How many fixed witnesses 'applyBinding''s sum over the wildcard leaves of
-- a point witness may take, the product of the leaves' domain sizes.
wildcardLeafSumBound :: Int
wildcardLeafSumBound = 64

-- | One step into a tuple: its first or its second field.
data FieldStep = FieldFst | FieldSnd deriving (Eq, Show)

fieldStepIR :: FieldStep -> IRExpr -> IRExpr
fieldStepIR FieldFst = IRDestruct AcFst
fieldStepIR FieldSnd = IRDestruct AcSnd

-- | @setFieldIR p k w@: the tuple @w@ with the field at path @p@ replaced by @k@.
setFieldIR :: [FieldStep] -> IRExpr -> IRExpr -> IRExpr
setFieldIR [] k _ = k
setFieldIR (FieldFst : r) k w = IRConstruct TgTuple [setFieldIR r k (IRDestruct AcFst w), IRDestruct AcSnd w]
setFieldIR (FieldSnd : r) k w = IRConstruct TgTuple [IRDestruct AcFst w, setFieldIR r k (IRDestruct AcSnd w)]

-- | The paths to the leaves of a (nested) tuple type; a non-tuple is its own
-- single leaf.
tupleLeafPaths :: RType -> [[FieldStep]]
tupleLeafPaths (Tuple a b) = map (FieldFst :) (tupleLeafPaths a) ++ map (FieldSnd :) (tupleLeafPaths b)
tupleLeafPaths _ = [[]]

-- | Each free occurrence of variable @x@ in @e@, as the tuple path its
-- @fst@/@snd@ projections read, and whether it sits in an output position:
-- reached from the root through field constructors, @if@ arms and let
-- bodies only, so its value is compared against the observation (as a
-- wildcard where the observation is one) rather than computed with.
--
-- The reads are followed through the spellings that only rename the value
-- (slow-tier follow-up of task any-mark-passed-as-recursive-call-state, the
-- rewrite-invariance net): a projection of @x@ bound by a @draw y = ..@
-- reads @x@ wherever the body reads @y@, and a projection of @x@ passed to a
-- top-level function reads @x@ wherever that function's body reads the
-- parameter (in output position only where the call itself is, and at most
-- @fuel@ calls deep). Where the fuel runs out, the argument counts as one
-- computing read of the whole projection, which is the conservative answer:
-- an extra read only costs the sum, it never makes it wrong.
varFieldReads :: Program -> [ADTDecl] -> String -> Expr -> [(Bool, [FieldStep])]
varFieldReads prog adtDs x = flatten . fieldReads tupleStep (functions prog) (const id) (isFieldConstructor adtDs) x
  where
    tupleStep n = case n of { "fst" -> Just FieldFst; "snd" -> Just FieldSnd; _ -> Nothing }
    flatten r = case r of
      Read out p -> [(out, p)]
      Together rs -> concatMap flatten rs
      OneOf rs -> concatMap flatten rs
      Through r' _ -> flatten r'

-- | Whether one evaluation of @e@ reads some field of variable @x@ in two
-- places, as 'varFieldReads' finds them (a field here also of a list or a
-- record): two overlapping reads not in different arms of an @if@, or one
-- read whose value goes on into a variable that is itself read twice (@w@ in
-- @draw w = x + 0.5 in (w, 2.0 * w)@, a called function's parameter). The
-- slots such a read reaches are correlated. A dead @draw@ counts as a read of
-- what its value reads, as in 'usesThroughBinders', but not as a second read
-- of the variables that one is computed from.
readsAFieldTwice :: Program -> [ADTDecl] -> String -> Expr -> Bool
readsAFieldTwice prog adtDs x e =
  snd (go False (fieldReads (deconstructionStep adtDs) (functions prog) boundHere (isFieldConstructor adtDs) x e)) || snd (go True (fieldReads (deconstructionStep adtDs) live boundHere (isFieldConstructor adtDs) x (dropDeadDraws e)))
  where
    live = [ (n, dropDeadDraws b) | (n, b) <- functions prog ]
    dropDeadDraws (Expr ti nd) = case fmap dropDeadDraws nd of
      Apply (Expr _ (Lambda y b)) _ | y `Set.notMember` freeVarsExpr b -> b
      nd' -> Expr ti nd'
    go through r = case r of
      Read _ p -> ([p], False)
      OneOf rs -> let gs = map (go through) rs in (concatMap fst gs, any snd gs)
      Together rs -> foldr both ([], False) (map (go through) rs)
      Through r' onward -> let (ps, twice) = go through r' in (ps, twice || (through && not (null ps) && snd (go through onward)))
    -- The overlap test first: where it fails, the variable goes on into one
    -- binder at most, so following binders ('Through') stays a single chain.
    both (ps, a) (qs, b) = (ps ++ qs, or [ p `isPrefixOf` q || q `isPrefixOf` p | p <- ps, q <- qs ] || a || b)

-- | Whether no two reads of variable @x@ in @e@ meet: each field of it is read
-- in one place at most, the arms of an @if@ counted together. Then the slots
-- its fields reach depend on it through different fields.
readsFieldsApart :: Program -> [ADTDecl] -> String -> Expr -> Bool
readsFieldsApart prog adtDs x e = and [ not (p `isPrefixOf` q || q `isPrefixOf` p) | (p, i) <- numbered, (q, j) <- numbered, i < j ]
  where
    numbered = zip (reads' (fieldReads (deconstructionStep adtDs) (functions prog) boundHere (isFieldConstructor adtDs) x e)) [0 :: Int ..]
    reads' r = case r of
      Read _ p -> [p]
      Together rs -> concatMap reads' rs
      OneOf rs -> concatMap reads' rs
      Through r' _ -> reads' r'

-- | Whether @e@ reads variable @x@ exactly once and there only hands its value
-- (or a field of it) on, unchanged, to one slot of the result: through field
-- constructors, @draw@ aliases and calls, which are followed. Then no other
-- slot of @e@ depends on @x@, and with that slot unobserved @x@ integrates out
-- to 1 whatever else @e@ draws. A read under an @if@ is not one: whether it
-- happens is another part of the result. A constructor of one field (@left@, a
-- record's) is one slot.
--
-- The field may lie in tuples only, so that 'wildcardOf' the variable's type
-- can stand in for an unobserved @x@.
passedToOneSlot :: Program -> [ADTDecl] -> String -> Expr -> Bool
passedToOneSlot prog adtDs x e =
  outs (fieldReads (deconstructionStep adtDs) (functions prog) boundHere handsOn x e) == Just [True]
  where
    handsOn n = isFieldConstructor adtDs n || n `elem` ["left", "right"] || n `elem` [ c | d <- adtDs, (c, _) <- constructors d ]
    outs r = case r of
      Read out p -> Just [out && all (`elem` ["fst", "snd"]) p]
      Together rs -> concat <$> mapM outs rs
      OneOf rs -> if all ((== Just []) . outs) rs then Just [] else Nothing
      Through r' _ -> outs r'

-- | An unobserved value of a type: a wildcard per field of a (nested) tuple.
wildcardOf :: RType -> IRExpr
wildcardOf (Tuple a b) = IRConstruct TgTuple [wildcardOf a, wildcardOf b]
wildcardOf _ = IRConst VAny

-- | The deconstructing InjFs, as the steps of a field path. A total read
-- (@head@) reads the field its partial one (@headPartial@) does.
deconstructionStep :: [ADTDecl] -> String -> Maybe String
deconstructionStep adtDs n = case lookup n (globalFEnv adtDs) of
  Just (FPair fwd [_]) | deconstructing fwd -> Just (fromMaybe n (partialRead adtDs n))
  _ -> Nothing

-- | A function bound by a @draw@ is called like a top-level one ('fieldReads').
boundHere :: (String, Expr) -> [FnDecl] -> [FnDecl]
boundHere (y, v) fns = case v of
  Expr _ (Lambda _ _) -> (y, v) : fns
  _ -> filter ((/= y) . fst) fns

-- | The reads 'varFieldReads' lists, as they occur: all of an expression's
-- parts, or one arm of an @if@. @Through r onward@: the reads @r@ of an
-- expression whose value is bound to a variable, and the reads of that one.
data FieldReads s = Read Bool [s] | Together [FieldReads s] | OneOf [FieldReads s]
                  | Through (FieldReads s) (FieldReads s)

-- | The reads of a variable, given which InjFs are projections to a field,
-- the functions to follow calls into, what a local binding does to those, and
-- the InjFs that hand their arguments on to a slot each.
fieldReads :: (String -> Maybe s) -> [FnDecl] -> ((String, Expr) -> [FnDecl] -> [FnDecl]) -> (String -> Bool) -> String -> Expr -> FieldReads s
fieldReads stepOf fns0 bind handsOn x0 = readsOf (4 :: Int) fns0 x0 True
  where
    -- the reads of @x@ in @e@, where @e@'s value is an output iff @out@
    readsOf fuel fns x = go
      where
        go out e | Just (n, p) <- projectionOf e = if n == x then Read out p else Together []
        go _ (Expr _ (Lambda n b)) = if n == x then Together [] else go False b
        go out (Expr _ (Apply (Expr _ (Lambda y b)) arg))
          | Just (n, p) <- projectionOf arg, n == x =
              Together (aliased p (readsOf fuel fns' y out b) : [ readsOf fuel fns' x out b | y /= x ])
          | y == x = go False arg
          | otherwise = Together [Through (go False arg) (readsOf fuel fns' y out b), readsOf fuel fns' x out b]
          where fns' = bind (y, arg) fns
        go out (Expr _ (IfThenElse c a b)) = Together [go False c, OneOf [go out a, go out b]]
        go out (Expr _ (InjF (Named n) args)) | handsOn n = Together (map (go out) args)
        go out e
          | fuel > 0
          , (Expr _ (Var f), args@(_ : _)) <- flattenApplySpine e
          , f /= x
          , Just (params, fBody) <- lookup f fns >>= paramsN (length args) =
              Together [ case projectionOf a of
                           Just (n, p) | n == x -> aliased p (readsOf (fuel - 1) fns prm out fBody)
                           _ -> Through (go False a) (readsOf (fuel - 1) fns prm out fBody)
                       | (a, prm) <- zip args params ]
        go _ e = Together (map (go False) (getSubExprs e))
    aliased p r = case r of
      Read o q -> Read o (p ++ q)
      Together rs -> Together (map (aliased p) rs)
      OneOf rs -> OneOf (map (aliased p) rs)
      Through r' onward -> Through (aliased p r') onward
    projectionOf (Expr _ (Var n)) = Just (n, [])
    projectionOf (Expr _ (InjF (Named n) [a])) | Just st <- stepOf n = fmap (++ [st]) <$> projectionOf a
    projectionOf _ = Nothing
    paramsN :: Int -> Expr -> Maybe ([String], Expr)
    paramsN 0 b = Just ([], b)
    paramsN n (Expr _ (Lambda v b)) = (\(vs, r) -> (v : vs, r)) <$> paramsN (n - 1) b
    paramsN _ _ = Nothing

-- | The finite set of values the field at path @p@ of @e@'s value can take,
-- where the program states one: the node's own enumerable domain, else
-- through a tuple constructor, a @fst@/@snd@ projection, both arms of an
-- @if@, a let body, or the body of a called (or nullary) top-level function
-- (at most @fuel@ calls deep). A superset is
-- sound for a sum over it (a value the field cannot take has no mass).
fieldDomainOf :: Program -> Int -> Expr -> [FieldStep] -> Maybe [Value]
fieldDomainOf prog = go
  where
    go fuel e path
      | fuel <= (0 :: Int) = Nothing
      | Just mv <- enumerableDomain (tags (getTypeInfo e)) = project mv path
      | otherwise = case e of
          Expr _ (InjF (Named "TCons") [a, b]) -> case path of
            FieldFst : r -> go fuel a r
            FieldSnd : r -> go fuel b r
            [] -> Nothing
          Expr _ (IfThenElse _ a b) -> (\xs ys -> nub (xs ++ ys)) <$> go fuel a path <*> go fuel b path
          Expr _ (InjF (Named "fst") [a]) -> go fuel a (FieldFst : path)
          Expr _ (InjF (Named "snd") [a]) -> go fuel a (FieldSnd : path)
          Expr _ (Apply (Expr _ (Lambda _ b)) _) -> go fuel b path
          _ | (Expr _ (Var f), args) <- flattenApplySpine e
            , Just fBody <- lookup f (functions prog)
            , Just b <- stripN (length args) fBody -> go (fuel - 1) b path
          _ -> Nothing
    project mv [] | multiValueIsFinite mv = Just (multiValueToValueList mv)
                  | otherwise = Nothing
    project (MultiTuple a _) (FieldFst : r) = project a r
    project (MultiTuple _ b) (FieldSnd : r) = project b r
    project _ _ = Nothing
    stripN :: Int -> Expr -> Maybe Expr
    stripN 0 b = Just b
    stripN n (Expr _ (Lambda _ b)) = stripN (n - 1) b
    stripN _ _ = Nothing

-- | Re-annotate an expression for dispatch, given that the named variables
-- have been recovered by enclosing constructs -- a witness fold, an
-- enumeration loop, a residue factor (design law-carrying-modality §D,
-- @modality-witnessed-inference@ at the codegen level): the sub-inference
-- must see a recovered variable as Deterministic so e.g. an inner
-- @plus[y, z]@ with both operands recovered routes to generate-and-compare
-- instead of an inversion arm that needs a random operand.
--
-- This is 'SPLL.Typing.ModalityInfer.reinferGiven', the modality engine
-- itself, run under an environment binding those variables 'Exact'; it used
-- to be a syntactic re-typing (@retypeDetGiven@) of the names and the pure
-- 'InjF'/@if@ nodes over them, which did not follow a binder: after
-- @draw y = x * 2.0@ with @x@ recovered, @y@ kept its standalone 'PNormal'
-- and the catch-all handed @Var y@ to 'toIRNormalParams'.
reinferRecovered :: CompilerMetadata -> [String] -> Expr -> Expr
reinferRecovered _ [] e = e
reinferRecovered meta names e = reinferGiven (reinferContext meta) names e

-- | How many places the value of variable @x@ reaches in @e@: its free
-- occurrences, where an occurrence inside the value of a @draw y = ..@ counts
-- once for each use of @y@ in turn (at least once, so a dead binding reading
-- @x@ still counts as a use). The witness fold's sink test asks this rather
-- than the syntactic occurrence count, which an alias hides.
usesThroughBinders :: String -> Expr -> Int
usesThroughBinders x = go
  where
    go (Expr _ (Var n)) = if n == x then 1 else 0
    go (Expr _ (Lambda y b)) = if y == x then 0 else go b
    go (Expr _ (Apply (Expr _ (Lambda y b)) arg))
      | y == x = go arg
      | otherwise = go arg * max 1 (usesThroughBinders y b) + go b
    go e = sum (map go (getSubExprs e))

-- | True when `sample` is VAny or contains VAny one level inside a Left/Right wrapper.
-- Used to detect samples like (Left ANY) that would crash arithmetic inverses.
-- Only the Either tag test and payload accessors are used here; these are already VAny-safe.
mkDeepAnyCheck :: RType -> IRExpr -> IRExpr
mkDeepAnyCheck (TEither _ _) sample =
  IRIf (IRUnaryOp OpIsAny sample)
    (IRConst (VBool True))
    (IRIf (IRDestruct AcIsLeft sample)
      (IRUnaryOp OpIsAny (IRDestruct AcFromLeft sample))
      (IRUnaryOp OpIsAny (IRDestruct AcFromRight sample)))
mkDeepAnyCheck _ sample = IRUnaryOp OpIsAny sample

-- | For a deconstructing Either InjF, returns a safe alternative invExpr that avoids
-- arithmetic on VAny. The result mirrors the arm of `sample` but uses VAny as the inner
-- value, so downstream OpEq comparisons handle it correctly.
mkSafeInvExpr :: IRExpr -> IRExpr
mkSafeInvExpr sample =
  IRIf (IRDestruct AcIsLeft sample)
    (IRConstruct TgLeft [IRConst VAny])
    (IRConstruct TgRight [IRConst VAny])

getProbIndex :: HasCallStack => [Expr] -> Maybe Int
--getProbIndex es | traceShow es False = undefined
getProbIndex es =
  case filter (\(p, _) -> p == Integrate || p == PNormal || p == PLogNormal) zipped of
    [(_, i)] -> Just i
    [] -> Nothing
    -- Invariant, not a refusal (task static-refusals-become-absent-variants): guards count probabilistic parameters first (a miss is filed: bare-equality-of-two-neural-reads-crashes).
    _ -> error "More than one probabilistic argument found"
  where
    pt x = pType (getTypeInfo x)
    pTypes = map pt es
    zipped = zip pTypes [0..]

-- | A binding (a lambda applied in place), or a saturated call of a top-level
-- function or its bare name, as its body compiled here: the parameters are read
-- under fresh names, a known argument is let-bound to its own, and a random one
-- the body reads once stands at that read ('readOnceInPlace'), where it has its
-- own law. 'Nothing', with nothing bound, where a random argument is read more
-- often or reads a value this scope does not fix, where the function is
-- recursive, or where entering it would copy too many bodies.
enterCall :: CompilerMetadata -> Expr -> CompilerMonad (Maybe (CompilerMetadata, Expr))
enterCall meta0 e = case opened of
  Nothing -> return Nothing
  Just (params, args, calleeBody) -> do
    -- Fresh names meet no name of this scope's.
    fresh <- mapM (mkVariable . snd) params
    let names = zip (map snd params) fresh
        renamed = foldr (uncurry renameFreeVar) calleeBody names
        known = [ (q, a) | (q, a) <- zip fresh args, pt a == Deterministic ]
        random = [ (q, a) | (q, a) <- zip fresh args, pt a /= Deterministic, q `Set.member` freeVarsExpr renamed ]
    if not (all (\(q, a) -> readOnceInPlace q a renamed && readsKnown a) random) then return Nothing else do
      vals <- mapM (toIRGenerate meta . snd) known
      setVariables (zip (map fst known) vals)
      let types = zip fresh (map fst params)
          scope = nodeChainNames calleeBody
          -- The body of a binding inside is fetched as the program has it.
          asFetched = [ (p, Expr (makeTypeInfo { rType = t, pType = Deterministic }) (Var q), scope) | (p, q) <- names, Just t <- [lookup q types] ]
                    ++ [ (q, a, scope) | (q, a) <- random ]
          m = enteredScope calleeBody names (bindRenamed meta [ (q, rType (getTypeInfo a), a) | (q, a) <- known ])
          m' = m { inPlaceArgs = asFetched ++ inPlaceArgs m }
          placed = foldr (uncurry substituteVar) renamed random
      -- Annotated anew: a function's body was, with its parameters known.
      return (Just (m', reinferGiven (reinferContext m') (recoveredVars m') (fromMaybe placed (withoutUnreadArguments True m' placed))))
  where
    meta = case e of
      Expr _ (Apply l _) -> fromMaybe meta0 (inAnotherCall meta0 l)
      _ -> meta0
    pt = pType . getTypeInfo
    -- Whether an expression reads, of the local names, only ones whose value is
    -- fixed here. A binding in place also reads one marginalised into it; a
    -- function's body is inferred anew without the law of such a name.
    readsKnown = knownUnder Set.empty
    knownUnder bound x = case x of
      Expr ti (Var n) | n `Set.notMember` bound, Just bv <- Map.lookup n (lawEnv meta) ->
        bvRecovered bv || pType ti == Deterministic || isJust (bvForm bv) && inPlace
      Expr _ (Lambda y b) -> knownUnder (Set.insert y bound) b
      _ -> all (knownUnder bound) (getSubExprs x)
    inPlace = case e of
      Expr _ (Apply (Expr _ (Lambda _ _)) _) -> True
      _ -> False
    -- The parameters, their arguments and the body.
    opened = case flattenApplySpine e of
      (Expr _ (Var f), args) | Just (params, calleeBody) <- parametersOf (length args) =<< callee f -> Just (params, args, calleeBody)
      (l@(Expr _ (Lambda _ _)), args) | Just (params, calleeBody) <- parametersOf (length args) l -> Just (params, args, calleeBody)
      _ -> Nothing
    -- A top-level function's definition, where it can be compiled here.
    callee f = case Map.lookup f entries of
      Just n | n <= maxEntries, Map.notMember f (lawEnv meta), all (`Map.notMember` lawEnv meta) (calls f) -> lookup f fns
      _ -> Nothing
    -- Each call entered is a copy of its body, and the arms of an @if@ may all
    -- call the same function: a chain of such functions is entered only where
    -- the copies stay few.
    maxEntries = 24 :: Int
    fns = functions (compilingProgram meta)
    calls g = maybe [] (filter (isJust . (`lookup` fns)) . Set.toList . freeVarsExpr) (lookup g fns)
    -- Per non-recursive function, how many bodies entering it copies (lazy: an
    -- entry reads those of the functions it calls).
    entries = LMap.fromList [ (f, min (maxEntries + 1) (1 + entriesIn calleeBody)) | (f, calleeBody) <- fns, not (recursive f) ]
    entriesIn x = case x of
      Expr _ (Lambda _ b) -> entriesIn b
      Expr _ (IfThenElse _ a b) -> entriesIn a + entriesIn b
      Expr _ (InjF (Named name) ps) | isFieldConstructor (adtDecls meta) name -> sum (map entriesIn ps)
      Expr _ (Apply _ _) | (h, args) <- flattenApplySpine x -> sum (map entriesIn (h : args))
      Expr _ (Var f) -> Map.findWithDefault 0 f entries
      _ -> 0
    recursive g = g `Set.member` reach Set.empty (calls g)
    reach seen [] = seen
    reach seen (g : gs) | g `Set.member` seen = reach seen gs
                        | otherwise = reach (Set.insert g seen) (calls g ++ gs)
    parametersOf :: Int -> Expr -> Maybe ([(RType, String)], Expr)
    parametersOf 0 calleeBody = if isTArrowType (rType (getTypeInfo calleeBody)) then Nothing else Just ([], calleeBody)
    parametersOf n (Expr ti (Lambda p b)) | TArrow t _ <- rType ti, not (isTArrowType t) =
      (\(ps, calleeBody) -> ((t, p) : ps, calleeBody)) <$> parametersOf (n - 1) b
    parametersOf _ _ = Nothing

-- | The metadata for an application whose lambda is being compiled for another
-- application around this one, the outer @g@ of @g (g x)@: without what stands
-- in place, or was renamed, in that one's body, whose nodes and variables have
-- the same names as this one's. What encloses the lambda itself stays.
-- 'Nothing' where there is no such application.
inAnotherCall :: CompilerMetadata -> Expr -> Maybe CompilerMetadata
inAnotherCall meta l
  | null (inPlaceArgs meta) && null (enteredScopes meta) = Nothing
  | Just (lamCN, LambdaInfo _ bodyCN, _) <- findEquivalentExpression (fcData meta) (chainName (getTypeInfo l))
  , nodes <- nodeChainNames (findExprWithCN (map snd (functions (compilingProgram meta))) bodyCN)
  , stays <- \scope -> lamCN `Set.member` scope || Set.disjoint nodes scope
  , placed <- filter (\(_, _, scope) -> stays scope) (inPlaceArgs meta)
  , entered <- filter (stays . fst) (enteredScopes meta)
  , length placed < length (inPlaceArgs meta) || length entered < length (enteredScopes meta)
  = Just meta { inPlaceArgs = placed, enteredScopes = entered }
  | otherwise = Nothing

-- | The lambdas drawn in the function around a node, by variable.
drawnFunctions :: CompilerMetadata -> ChainName -> [(String, Expr)]
drawnFunctions meta cn = concat (take 1
  [ [ (f, lam) | Expr _ (Apply (Expr _ (Lambda f _)) lam@(Expr _ (Lambda _ _))) <- es ]
  | (_, e) <- functions (compilingProgram meta), let es = subTerms e, any ((== cn) . chainName . getTypeInfo) es ])

-- | The functions of the program and those drawn around an expression.
visibleFunctions :: CompilerMetadata -> Expr -> [(String, Expr)]
visibleFunctions meta e = drawnFunctions meta (chainName (getTypeInfo e)) ++ functions (compilingProgram meta)

subTerms :: Expr -> [Expr]
subTerms e = e : concatMap subTerms (getSubExprs e)

-- | Every node of an expression and of the functions, of these, it calls.
reachedTerms :: [(String, Expr)] -> Expr -> [Expr]
reachedTerms fns = go Set.empty . (: [])
  where
    go _ [] = []
    go seen (e : es) = subTerms e ++ go (Set.union seen new) ([ f | n <- Set.toList new, Just f <- [lookup n fns] ] ++ es)
      where new = freeVarsExpr e `Set.difference` seen

-- | The builtins these nodes apply.
appliedNames :: [Expr] -> [String]
appliedNames es = [ name | Expr _ (InjF (Named name) _) <- es ]

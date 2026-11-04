-- | Normalisation of the /callee/ position of an application (task
-- @modality-arrow-apply-crashes@).
--
-- Probability mode compiles @Apply l v@ by inverting the observation through
-- @l@'s body, which presupposes that @l@ names a lambda the compiler can see:
-- 'SPLL.Typing.ForwardChaining.findEquivalentExpression' must resolve @l@'s
-- chain name to a @LambdaInfo@. That holds for a literal lambda and for a
-- top-level function, and fails for every other way a program can produce a
-- function /value/ — a lambda projected out of a tuple, taken from a list, or
-- chosen by an @if@ — where the compiler crashed with an internal
-- "should resolve to a lambda" error, or (for a randomly chosen one) compiled a
-- mixture that multiplied a branch weight by a closure and died in the
-- interpreter.
--
-- This pass removes the selection instead of teaching the inference engines to
-- see through it. Two rewrites, both purely syntactic:
--
-- * __An @if@ in callee position is distributed into its arms__:
--   @(if c then f else g) v@ becomes @if c then f v else g v@. The arms are
--   alternatives, so no draw in @v@ is duplicated — only one arm is ever
--   realised — and the result is the ordinary mixture the 'IfThenElse' rules
--   already compile, with each arm now an applied lambda literal. This is what
--   makes a /probabilistic/ function value work end-to-end: the mixture is
--   taken over the two applications' probabilities, never over the closures.
--
-- * __A callee that denotes a lambda literal is replaced by it__: any accessor
--   applied to a literal application of the constructor it belongs to —
--   @fst@ \/ @snd@ of a tuple literal, @head@ \/ @tail@ of a list literal,
--   @fromLeftPartial@ \/ @fromRightPartial@ of a literal @left@ \/ @right@, a
--   user-ADT field accessor of a literal constructor application — and
--   @let@-bound names standing for any of those, are reduced until a @Lambda@
--   falls out ('reduceCallee'). Only a reduction that bottoms out at a lambda
--   literal is taken, so nothing else is ever moved.
--
-- Both rewrites reach a fixpoint at the application node, which matters for a
-- /curried/ spine: in @(if c then f else g) a b@ the outer application\'s callee
-- is itself an application, and only re-dispatching on it once rewritten keeps
-- an @if@ from being left in callee position.
--
-- What it deliberately does /not/ do: rewrite a callee that is already a bare
-- name. Forward chaining resolves a variable to the lambda it stands for by
-- itself, so a named callee — a top-level function, or a @let@-bound one — is
-- the one selection the existing engines see through; expanding it anyway
-- would move working programs onto a different path (and would not terminate
-- for a recursive function). Nor does it reach through a binding whose value is
-- itself randomly selected (@let p = if Uniform < 0.5 then f else g@), where
-- copying the selection to two use sites would turn one draw into two.
--
-- One declaration-level rewrite runs first, 'etaExpandAliases': a point-free
-- alias of a top-level function (@alias = coin@) is eta-expanded to
-- @alias = \p_eta0 -> coin p_eta0@. Every engine compiles a function
-- declaration from its parameters, and an alias has none: called with an
-- argument it crashed forward chaining (no lambda to bind the call to), and
-- past that, its probability variant compiled the closure @coin@ as a value
-- that the call site then applied to its argument (task
-- @point-free-alias-called-with-argument-crashes-forward-chaining@). This
-- leaves every call site alone, a call through an alias included: it is the
-- declaration that changes, into the shape @alias x = coin x@ that already
-- worked.
--
-- The pass runs on the freshly parsed program, before RType inference, so the
-- rewritten nodes need no annotations: every 'TypeInfo' is still @NotSetYet@
-- and the whole pipeline annotates the rewritten tree from scratch.
module SPLL.CalleeNormalize
  ( normalizeCallees
  , etaExpandArrowResults
  ) where

import Control.Monad.State (State, evalState, get, modify, put)
import Data.Maybe (fromMaybe, listToMaybe)
import qualified Data.Set as Set

import SPLL.Lang.Lang
import SPLL.Lang.Types
import SPLL.ReservedNames (etaBinderPrefix, mapLiftPrefix, mapLiftListPrefix)
import SPLL.Typing.RType (RType(..))

-- | The @let@-bound values in scope, innermost first. Only bindings introduced
-- by a directly-applied lambda go in here: a lambda parameter's value is not
-- known statically.
type Env = [(String, Expr)]

-- | One pass over every declaration body.
--
-- 'Nothing' when nothing was rewritten, which is the case for every program
-- that does not select a function value — the caller then has no new stage to
-- report.
normalizeCallees :: Program -> Maybe Program
normalizeCallees prog
  | rewritten == prog = Nothing
  | otherwise         = Just rewritten
  where
    rewritten = prog { functions = liftMapClosures [ (n, rewrite (adts prog) [] body) | (n, body) <- etaExpandAliases (functions prog) ] }

-- | Lift every @map@ whose function is a lambda literal closing over a local
-- (a @draw@-bound value, an enclosing parameter) into a recursive helper of
-- its own (task @map-lambda-over-shared-draw-refused@):
--
-- > main qs = draw h = .. in map (\q -> pickField q h) qs
--
-- becomes
--
-- > p_map0 h p_ml1 = if isNull p_ml1 then [] else pickField (head p_ml1) h : p_map0 h (tail p_ml1)
-- > main qs = draw h = .. in p_map0 h qs
--
-- one parameter per captured local, in name order, then the list. The @map@
-- builtin is an injective function in the 'SPLL.PredefinedFunctions' table,
-- inverted elementwise through the inverse of a function it assumes is
-- deterministic, so a lambda reading a local never compiled through it:
-- forward chaining found no inversion path through the lambda's parameter
-- (a hard error even for a deterministic capture, @main c = map (\x -> x + c)
-- ..@). The helper is the explicit recursion a user writes instead, which the
-- engines answer, and its meaning is @map@'s: the captured values are passed
-- as they are, so a shared draw stays one draw read by every element.
--
-- A closed lambda (@map (\x -> x + 1.0) xs@) and any other function argument
-- are left to the builtin, which answers them. Inner @map@s are lifted first,
-- so a nested one is a call of its own helper by the time its enclosing
-- lambda is lifted. Each declaration is followed by the helpers lifted out of
-- it; the helpers' names are reserved ('mapLiftPrefix'), and skip any name
-- the program already uses, so a second run (after arrow-result eta
-- expansion) neither clashes nor relifts.
liftMapClosures :: [FnDecl] -> [FnDecl]
liftMapClosures decls = concat (evalState (mapM liftDecl decls) (0, []))
  where
    taken = Set.unions (Set.fromList (map fst decls) : map (allNamesExpr . snd) decls)
    -- The state is the name counter and the helpers lifted out of the
    -- declaration being walked.
    liftDecl :: FnDecl -> State (Int, [FnDecl]) [FnDecl]
    liftDecl (n, body) = do
      body' <- go Set.empty body
      (k, helpers) <- get
      put (k, [])
      return ((n, body') : helpers)
    fresh :: String -> State (Int, [FnDecl]) String
    fresh prefix = do
      (k, hs) <- get
      put (k + 1, hs)
      let candidate = prefix ++ show k
      if candidate `Set.member` taken then fresh prefix else return candidate
    -- @locals@: the binders in scope, a declaration's parameters among them.
    go :: Set.Set String -> Expr -> State (Int, [FnDecl]) Expr
    go locals e = case node e of
      Lambda x b -> Expr (ann e) . Lambda x <$> go (Set.insert x locals) b
      InjF (Named "map") [f, xs] -> do
        f' <- go locals f
        xs' <- go locals xs
        case node f' of
          Lambda q b
            | captured <- Set.toList (Set.intersection locals (freeVarsExpr f'))
            , not (null captured) -> do
                name <- fresh mapLiftPrefix
                lst <- fresh mapLiftListPrefix
                let at = Expr (ann e)
                    v = at . Var
                    call args = foldl (\g a -> at (Apply g a)) (v name) args
                    element = substituteVar q (at (InjF (Named "head") [v lst])) b
                    rest = call (map v captured ++ [at (InjF (Named "tail") [v lst])])
                    step = at (IfThenElse (at (InjF (Named "isNull") [v lst]))
                                          (at (Constant (VList EmptyList)))
                                          (at (InjF (Named "Cons") [element, rest])))
                    helper = foldr (\p h -> at (Lambda p h)) step (captured ++ [lst])
                modify (\(k, hs) -> (k, hs ++ [(name, helper)]))
                return (call (map v captured ++ [xs']))
          _ -> return (Expr (ann e) (InjF (Named "map") [f', xs']))
      other -> Expr (ann e) <$> traverse (go locals) other

-- | Eta-expand every point-free alias of a top-level function: a declaration
-- whose whole body is a 'Var' naming another declaration that, through any
-- further aliases, is a function with @k > 0@ leading lambdas becomes @k@
-- lambdas applying that name to their parameters. The arity is the
-- target's syntactic one (no types exist yet), which is the shape a
-- hand-written @alias x = coin x@ has, even where @coin@ returns a function
-- in turn. A top-level body is closed apart from other declarations' names,
-- so the generated binders capture nothing; they are reserved
-- ('etaBinderPrefix') so no user name can clash with them either. A cycle of
-- aliases, a name that is not a declaration (a neural declaration, a
-- distribution primitive) and an alias of a non-function stay as they are.
etaExpandAliases :: [FnDecl] -> [FnDecl]
etaExpandAliases decls = [ (n, expand body) | (n, body) <- decls ]
  where
    expand body = case node body of
      Var m | Just k <- arity [] m, k > 0 ->
        let ps = [ etaBinderPrefix ++ show i | i <- [0 .. k - 1] ]
            at = Expr (ann body)
        in foldr (\p b -> at (Lambda p b)) (foldl (\f p -> at (Apply f (at (Var p)))) body ps) ps
      _ -> body
    arity seen m = case node <$> lookup m decls of
      Just (Lambda _ b) -> Just (1 + leadingLambdas b)
      Just (Var m') | m' `notElem` seen -> arity (m : seen) m'
      _ -> Nothing
    leadingLambdas e = case node e of
      Lambda _ b -> 1 + leadingLambdas b
      _          -> 0 :: Int

-- | Eta-expand every declaration whose result, past its leading lambdas, is
-- still a function (task @arrow-result-main-entry-points@): @main = if Uniform
-- < 0.5 then f else g@ becomes @main = \p_eta0 -> (if Uniform < 0.5 then f else
-- g) p_eta0@, one binder per remaining arrow, which is exactly the program a
-- user writes as @main x = (if ..) x@. Left alone, @generate@ applied the
-- sampled closure to the extra argument while probability and integrate
-- compiled a density /over closures/ and crashed at run time. Type-directed,
-- so it reads the arity off @typed@ (the same program after RType inference)
-- and rewrites the unannotated @untyped@; the caller normalises callees and
-- infers again. 'Nothing' when nothing changed.
--
-- Sound only where every use of the name is a call with all the new arguments
-- at once: then each evaluation draws the function once and applies it once,
-- which the expanded body does too. A use applied to fewer arguments could
-- bind the function value and apply it twice -- one draw shared by both calls
-- -- which the expanded body would turn into two draws, so such a declaration
-- is left as it is. A query from outside always supplies every argument. An
-- expansion can make a callee fully applied (@main = pick@ becomes @main p =
-- pick p@), so the check is repeated until nothing more expands. A shadowing
-- binder of the same name is counted as a use, which only ever blocks.
etaExpandArrowResults :: Program -> Program -> Maybe Program
etaExpandArrowResults typed untyped
  | null wanted = Nothing
  | expanded == untyped = Nothing
  | otherwise   = Just expanded
  where
    expanded = go Set.empty (functions untyped)
    -- name -> number of arrows past the spine, from the typed program
    wanted = [ (n, m) | (n, body) <- functions typed
                      , let m = arrows (rType (ann (pastSpine body))), m > 0 ]
    go done decls =
      case [ n | (n, m) <- wanted, n `Set.notMember` done
               , Just body <- [lookup n decls]
               , all (>= spineLength body + m) (concatMap (usesOf n . snd) decls) ] of
        [] -> untyped { functions = decls }
        ns -> go (Set.union done (Set.fromList ns))
                 [ (n, if n `elem` ns then maybe body (expand body) (lookup n wanted) else body)
                 | (n, body) <- decls ]
    expand body m =
      let taken = containedVars names body
          ps = take m [ c | i <- [(0 :: Int) ..], let c = etaBinderPrefix ++ show i
                          , c `Set.notMember` taken ]
          at = Expr (ann body)
          inner = underSpine body
          applied e = foldl (\f p -> at (Apply f (at (Var p)))) e ps
      in inner (foldr (\p b -> at (Lambda p b)) (applied (pastSpine body)) ps)
    names e = case node e of
      Var x      -> Set.singleton x
      Lambda x _ -> Set.singleton x
      _          -> Set.empty
    arrows t = case t of
      TArrow _ r -> 1 + arrows r
      _          -> 0 :: Int
    pastSpine e = case node e of
      Lambda _ b -> pastSpine b
      _          -> e
    spineLength e = case node e of
      Lambda _ b -> 1 + spineLength b
      _          -> 0 :: Int
    -- rebuild the leading lambdas around a replacement body
    underSpine e r = case node e of
      Lambda x b -> Expr (ann e) (Lambda x (underSpine b r))
      _          -> r
    -- the number of arguments each occurrence of @n@ is applied to
    usesOf n = uses (0 :: Int)
      where
        uses k e = case node e of
          Apply f a -> uses (k + 1) f ++ uses 0 a
          Var m | m == n -> [k]
          Lambda x b | x == n -> 0 : uses 0 b
          other -> concatMap (uses 0) other

-- | Rewrite one expression under the @let@-bindings enclosing it.
rewrite :: [ADTDecl] -> Env -> Expr -> Expr
rewrite decls env e = case node e of
  Apply l v            -> rewriteApply decls env (ann e) l v
  Lambda x lambdaBody  -> Expr (ann e) (Lambda x (rewrite decls (dropBinder x env) lambdaBody))
  -- An @if@ arm that projects a lambda literal out of a literal constructor
  -- is that lambda: the pointwise-lifted arrow mixture IRCompiler compiles
  -- for a randomly selected function value needs lambda arms, and an
  -- accessor on an arrow-typed tuple there compared closures and crashed
  -- (@draw f = (if Uniform < 0.5 then (\x -> 1.0) else snd (2.0, \y -> 3.0))
  -- in f True@, fuzz-admission-oracle-bugs item 3). The discarded components
  -- are unread, so dropping them changes no distribution. Only arms: a bare
  -- @draw f = snd (..)@ keeps its projection, which the callee rule below
  -- substitutes at the call instead.
  IfThenElse c t f -> Expr (ann e) (IfThenElse (rewrite decls env c) (arm t) (arm f))
    where arm a = rewrite decls env (fromMaybe a (reduceLiteralProjection decls a))
  ReadNN n s           -> liftRead (ann e) n (rewrite decls env s)
  other                -> Expr (ann e) (fmap (rewrite decls env) other)

-- | A neural read of a selected input is distributed into the selection, the
-- way an application of a selected callee is: @see (if c then a else b)@
-- becomes @if c then see a else see b@, and a read of a redex is pushed into
-- its body, @see ((\x -> body) v)@ becoming @(\x -> see body) v@, which is what
-- a @draw@-bound choice inside the argument is. Only one arm is ever realised
-- and a read names no variable, so nothing is duplicated or captured and the
-- distribution is unchanged. Left as it was, the read's input is not a point,
-- which ModalityInfer's 'ReadNN' rule must treat as a mixture over the input
-- with no closed form (sample-only); in arms, each read sees the point input
-- it actually gets, and the selection is the ordinary mixture the
-- 'IfThenElse' rules compile (task symbol-chosen-by-inline-coin-refused).
-- @s@ is already rewritten, so its arms and bodies are too.
liftRead :: TypeInfo -> String -> Expr -> Expr
liftRead ti n s = case node s of
  IfThenElse c t f                  -> Expr ti (IfThenElse c (liftRead ti n t) (liftRead ti n f))
  Apply (Expr lamTi (Lambda x b)) a -> Expr ti (Apply (Expr lamTi (Lambda x (liftRead ti n b))) a)
  _                                 -> Expr ti (ReadNN n s)

-- | The application cases. @ti@ is the application node's own annotation, which
-- every node this builds inherits: they all stand for the same value, and at
-- this point in the pipeline it is @NotSetYet@ anyway.
rewriteApply :: [ADTDecl] -> Env -> TypeInfo -> Expr -> Expr -> Expr
rewriteApply decls env ti l v = case node l of
  -- `let x = v in body`. The callee is already a lambda literal; what this case
  -- is here for is to record the binding, so a use of `x` further in can be
  -- reduced by 'reduceCallee'.
  Lambda x lambdaBody ->
    let v' = rewrite decls env v
        bodyEnv = (x, v') : dropBinder x env
        body' = rewrite decls bodyEnv lambdaBody
    in case node v' of
         -- A redex that binds a bare variable and drops it is its body: the
         -- argument is a name, so nothing is drawn or duplicated by dropping
         -- it. Left as it was, the occurrence of the name in the argument made
         -- IRCompiler's Bottom-argument arm refuse a callee that never reads it
         -- (task admitted-callee-ignores-bottom-argument).
         Var _ | not (x `Set.member` freeVarsExpr body') -> body'
         -- A literal likewise: it draws nothing, so dropping it changes no
         -- distribution. Left as it was, @snd ((\\h -> (a, Normal)) False)@
         -- kept a redex toIRNormalParams cannot see through (task
         -- snd-out-of-lambda-redex-normal-params).
         Constant _ | not (x `Set.member` freeVarsExpr body') -> body'
         _ -> Expr ti (Apply (Expr (ann l) (Lambda x body')) v')
  -- An `if` choosing between function values: push the application into both
  -- arms. Re-walked, so a nested selection (`(if a then (if b then f else g)
  -- else h) x`) collapses in the same pass.
  IfThenElse c t f ->
    rewrite decls env (Expr ti (IfThenElse c (Expr ti (Apply t v)) (Expr ti (Apply f v))))
  -- A redex in callee position -- a @draw@, or a literal beta-redex -- has the
  -- outer application pushed into its body, the way an @if@ is pushed into its
  -- arms: @((\x -> body) a) v@ becomes @(\x -> body v) a@. The binder stays
  -- bound (a @draw@ is a sampling site and is not moved or duplicated), it is
  -- renamed first if @v@ reads a variable of the same name, and the body's
  -- application is then re-dispatched with @x@ in the environment, so a
  -- projection or an @if@ the body selects reaches the cases above. Left as it
  -- was, forward chaining met a callee that is neither a lambda nor a name
  -- (task callee-normalize-misses-redex-in-callee-position), and IRCompiler
  -- compiled the lambda the redex returns outside the scope binding its free
  -- variables (fuzz-admission-oracle-bugs item 7,
  -- @(\a -> \b -> a) 0.0 (if Uniform < 0.5 then 2 else 1)@).
  Apply (Expr lamTi (Lambda x0 body0)) a ->
    let (x, body) = freshBinder x0 body0
    in rewrite decls env (Expr ti (Apply (Expr lamTi (Lambda x (Expr ti (Apply body v)))) a))
  -- A projection (or a chain of them) of a redex's result, or of an @if@,
  -- likewise: @fst ((\x -> (f, ..)) a) v@ becomes @(\x -> (fst (f, ..)) v)
  -- a@, and @fst (if c then p else q) v@ becomes @if c then fst p v else fst q
  -- v@, whose callees the other cases then reduce. Found by the admission
  -- oracle once its item-2 exception was lifted: forward chaining met an
  -- accessor it cannot resolve to a lambda, the commonest crash the arrow
  -- generator draws. Projections are pure, so moving one into a binder's body
  -- or into both arms changes nothing but where it is evaluated.
  InjF _ [_]
    | Just (rebuild, inner) <- accessorChain decls l ->
        case node inner of
          Apply (Expr lamTi (Lambda x0 body0)) a ->
            let (x, body) = freshBinder x0 body0
            in rewrite decls env (Expr ti (Apply (Expr lamTi (Lambda x (Expr ti (Apply (rebuild body) v)))) a))
          IfThenElse c t f ->
            rewrite decls env (Expr ti (IfThenElse c (Expr ti (Apply (rebuild t) v)) (Expr ti (Apply (rebuild f) v))))
          _ -> Expr ti (Apply (rewrite decls env l) (rewrite decls env v))
  -- A *named* callee is left alone: forward chaining resolves a variable to the
  -- lambda it stands for by itself (that is what its equivalence classes are
  -- for), so this is the one selection the existing engines already see
  -- through. Substituting it anyway would rewrite working programs onto a
  -- different path -- `testCases/hoProbValueLambda` and `twiceApplication`
  -- both changed answer when an earlier draft did.
  -- A bare name is left alone (forward chaining resolves it), except when it
  -- stands for a lambda only through a projection -- @draw f = snd (Normal,
  -- \x -> Uniform) in f c@. Forward chaining cannot see through @snd@ of a
  -- tuple with a random sibling, and the compile died resolving @f@
  -- (fuzz-admission-oracle-bugs item 2). The lambda literal the projection
  -- selects is a value, so substituting it duplicates no draw.
  Var n
    | Just bound <- lookup n env
    , not (isLambdaLiteral bound)
    , Just lam <- reduceCallee decls env l -> Expr ti (Apply (rewrite decls env lam) (rewrite decls env v))
    | otherwise -> Expr ti (Apply l (rewrite decls env v))
  -- A callee that denotes a lambda literal: use the lambda. Only taken when the
  -- reduction really bottoms out at a `Lambda`, so a callee that stays a
  -- projection or a selection is left exactly as it was.
  _ | Just lam <- reduceCallee decls env l -> Expr ti (Apply (rewrite decls env lam) (rewrite decls env v))
  -- Fallthrough. The callee is some other expression -- most importantly an
  -- `Apply`, which is what the outer node of a *curried* spine
  -- `Apply (Apply (if ...) a) b` sees below it. Rewriting that callee turns it
  -- into an `IfThenElse` (the inner node distributes its own application into
  -- the arms), so rebuilding around the result would leave an `if` sitting in
  -- callee position at this node -- exactly the crash this pass exists to
  -- prevent, and why the one-argument twin worked while this one did not.
  --
  -- So dispatch again on the *rewritten* callee. `IfThenElse` is the only shape
  -- rewriting can newly expose: `rewrite` preserves the head constructor of
  -- every node except `Apply`, which it may turn into `IfThenElse`. That also
  -- bounds the recursion at one extra step, since the `IfThenElse` case
  -- consumes it rather than returning here.
  _ ->
    let l' = rewrite decls env l
    in case node l' of
         IfThenElse{} -> rewriteApply decls env ti l' v
         -- A rewritten curried spine can also expose a redex, or a
         -- projection of one: @fst (redex) 0@ becomes @(\x -> fst .. 0) a@,
         -- which leaves the outer application's callee a redex. Each of
         -- these pushes the application one binder or projection inward.
         Apply (Expr _ Lambda{}) _ -> rewriteApply decls env ti l' v
         InjF _ [_] | Just _ <- accessorChain decls l' -> rewriteApply decls env ti l' v
         _            -> Expr ti (Apply l' (rewrite decls env v))

  where
    freshBinder x0 body0
      | x0 `Set.member` freeVarsExpr v =
          let taken = Set.unions [freeVarsExpr v, varsOfExpr body0]
              x = head [ c | k <- [(1 :: Int) ..], let c = x0 ++ "_" ++ show k, not (Set.member c taken) ]
          in (x, renameFreeVar x0 x body0)
      | otherwise = (x0, body0)

-- | A chain of one or more projections ('accessorField' knows them) over an
-- expression that is a redex or an @if@: the function that rebuilds the chain
-- around a replacement, and that innermost expression.
accessorChain :: [ADTDecl] -> Expr -> Maybe (Expr -> Expr, Expr)
accessorChain decls = go
  where
    go e@(Expr t (InjF (Named acc) [p]))
      | isAccessor acc = case node p of
          Apply (Expr _ Lambda{}) _ -> Just (\x -> Expr t (InjF (Named acc) [x]), p)
          IfThenElse{}              -> Just (\x -> Expr t (InjF (Named acc) [x]), p)
          _ -> do (rebuild, inner) <- go p
                  return (\x -> Expr t (InjF (Named acc) [rebuild x]), inner)
      | otherwise = const Nothing e
    go _ = Nothing
    isAccessor acc = acc `elem` ["fst", "snd", "head", "tail", "fromLeft", "fromRight", "fromLeftPartial", "fromRightPartial"]
                  || any (\(_, fs) -> acc `elem` map fst fs) (concatMap constructors decls)

-- | 'reduceCallee' without the environment: only literal constructor
-- applications are looked through, so no binding is ever copied.
reduceLiteralProjection :: [ADTDecl] -> Expr -> Maybe Expr
reduceLiteralProjection decls = reduceCallee decls []

isLambdaLiteral :: Expr -> Bool
isLambdaLiteral (Expr _ Lambda{}) = True
isLambdaLiteral _                 = False

-- | The lambda literal a callee expression denotes, if that is statically
-- decidable: a literal lambda, a field of a tuple literal, an element of a list
-- literal, or a @let@-bound name standing for one of those, in any combination.
--
-- 'Nothing' for everything else — including a name bound to a randomly selected
-- function, whose selection must stay at its binding site.
reduceCallee :: [ADTDecl] -> Env -> Expr -> Maybe Expr
reduceCallee decls env l = case reduce [] l of
  lam@(Expr _ Lambda{}) -> Just lam
  _                     -> Nothing
  where
    -- Structural projection/lookup reduction. Returns the argument unchanged
    -- when there is nothing to reduce. @seen@ bounds the variable expansions by
    -- the size of the environment, so a malformed self-referential binding
    -- cannot loop.
    reduce seen e = case node e of
      Var n | n `notElem` seen, Just bound <- lookup n env -> reduce (n : seen) bound
      -- One projection step, stated once for every constructor rather than per
      -- accessor: an accessor applied to a literal application of the
      -- constructor it belongs to is that constructor's corresponding field.
      -- Both the built-in shapes (@fst@\/@snd@, @head@\/@tail@,
      -- @fromLeftPartial@\/@fromRightPartial@) and user-ADT field accessors are
      -- the same step, so they share the same case; 'accessorField' is the only
      -- thing that knows which is which.
      InjF (Named accessor) [p]
        | Expr _ (InjF (Named ctor) fields) <- reduce seen p
        , Just i <- accessorField decls ctor accessor
        , i < length fields -> reduce seen (fields !! i)
      _ -> e

-- | Which field of @ctor@ the accessor named @accessor@ projects out, if it is
-- an accessor of that constructor at all.
--
-- The built-in constructors are listed explicitly because their accessors are
-- not named after fields; a user ADT's are read off its declaration, where the
-- field name /is/ the accessor name ('SPLL.PredefinedFunctions.fPairsFromADT'
-- registers one @InjF@ per field under exactly that name).
--
-- Only the /partial/ Either extractors appear here. @fromLeft@ is the total,
-- @Maybe@-returning one — @fromLeft (left x)@ is @Right x@, not @x@ — so it is
-- not a projection and must not reduce like one.
--
-- A field name shared by sibling constructors is not ambiguous here, because
-- the constructor is already known: the lookup is keyed on the pair.
accessorField :: [ADTDecl] -> String -> String -> Maybe Int
accessorField decls ctor accessor = case (ctor, accessor) of
  ("TCons", "fst")               -> Just 0
  ("TCons", "snd")               -> Just 1
  ("Cons",  "head")              -> Just 0
  ("Cons",  "tail")              -> Just 1
  ("left",  "fromLeftPartial")   -> Just 0
  ("right", "fromRightPartial")  -> Just 0
  _ -> listToMaybe
         [ i
         | decl <- decls
         , (cName, fields) <- constructors decl
         , cName == ctor
         , (i, (fName, _)) <- zip [0 ..] fields
         , fName == accessor
         ]

-- | Names a binder shadows: drop its own entry, and any entry whose value
-- mentions it. Moving such a value inwards would rebind it to the wrong
-- binder. ('containedVars' over-approximates the free variables, which is the
-- safe direction.)
dropBinder :: String -> Env -> Env
dropBinder x env = [ (n, v) | (n, v) <- env, n /= x, not (Set.member x (containedVars varsOfExpr v)) ]

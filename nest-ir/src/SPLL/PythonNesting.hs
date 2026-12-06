{-# LANGUAGE FlexibleContexts #-}
-- | CPython's static limits on a module's shape -- bracket nesting per line,
-- indentation, statically nested blocks -- the spill that keeps an emitted
-- line inside the bracket one ('spillDeep', and 'spillDeepAll' where that
-- cannot), the flat spelling of deep constants ('valuePostfix'), and the binding that keeps an assignment
-- expression out of a comprehension's iterable ('bindIterable') -- shared by
-- the scalar ('SPLL.CodeGenPyTorch') and batched
-- ('SPLL.CodeGenPyTorchBatched') Python backends
-- (tasks python-codegen-exceeds-parser-nesting-limit, and for the batched
-- backend batched-enum-comprehension-exceeds-parser-nesting).
module SPLL.PythonNesting
  ( pythonMaxNesting
  , pythonNestingBudget
  , pythonNestingDepth
  , tooDeepForPython
  , spillable
  , spillDeep
  , adtCallees
  , renameFree
  , pythonMaxIndent
  , blockIndent
  , bindIterable
  , hasAssignmentExpr
  , pythonMaxBlocks
  , irFreeVars
  , spillDeepAll
  , desugarAndOr
  , valueTooDeep
  , valuePostfix
  , valueLeaves
  ) where

import SPLL.IntermediateRepresentation
import SPLL.IR.Type (IRADTDecl(..))
import SPLL.IR.Value (GenericValue(..), GenericList(..))
import Data.List (isSuffixOf, nub, intercalate, tails)
import Utils (Supply, demandUniqueNumber)

-- CPython's tokenizer refuses to open a 201st bracket level in one logical
-- line (@MAXLEVEL@, "too many nested parentheses"). That is a constant of the
-- interpreter, not a recursion limit a caller can raise, so a module whose
-- deepest line goes past it can never be imported -- @forward@ and @generate@
-- go down with it. The IR builds long sums right-nested (a plan route's world
-- sum, 'SPLL.Semiring.mixP' folded over hundreds of worlds), and every level
-- of an 'IROp' is parenthesised, so ~190 worlds are enough.
--
-- The fix is local to the two Python backends, because the limit is: each
-- emitted line is rendered as before and measured ('pythonNestingDepth'); only
-- a line past 'pythonNestingBudget' ('tooDeepForPython') is regenerated with its
-- deep subterms let-bound into temporaries first ('spillDeep'). Every module
-- that parsed before is therefore byte-identical. The walk and its admission
-- rules live here; each backend drives them from its own line renderer
-- ('SPLL.CodeGenPyTorch.liftedLine', 'SPLL.CodeGenPyTorchBatched.batchedLine')
-- and emits the bindings, a spilled comprehension as a loop, itself.
--
-- Hoisting a subterm into a preceding statement evaluates it earlier and
-- unconditionally, so only two kinds of subterm move:
--
-- * one in a /strict/ position -- a position Python evaluates whenever the
--   line runs: an operand of an arithmetic/comparison operator, the condition
--   of a conditional expression, a constructor or accessor argument, ...
--   Never an arm of a conditional expression, the right operand of the
--   short-circuiting @and@/@or@, or anything under a binder (a lambda or a
--   comprehension body), since the guard is what protects it and the binder
--   is not in scope before the line. (A pure comprehension can still move
--   /whole/, becoming a statement-level loop: see 'spillable'.);
-- * one that is /pure arithmetic/ ('spillable'): no random draw, no call
--   other than of an inference method ('inferenceMethodCall'). Any other call
--   may be a generator or may not terminate, and moving it ahead of a sibling
--   could change which draw or which failure is observed. A spilled
--   subterm may itself contain a whole conditional expression -- it is moved
--   intact, with its guard.
--
-- Every free name of a spilled subterm is already bound before the line,
-- because the only binders the walk crosses are 'IRLetIn's, which it turns
-- into statements ahead of the spills they scope over (the same thing the
-- scalar backend's 'generateExpressionLifted' does to them anyway).
--
-- The Julia backend is a separate emitter and is not covered by this; it has
-- not been checked against a deep line.
--
-- The pure strict spill cannot reach a deep subterm in a lazy position (a
-- conditional's arm, the right operand of @and@/@or@), under a binder (a
-- lambda's body) or beside an impure sibling. 'spillDeepAll' is the fallback
-- for such a line: it binds whatever it takes, in evaluation order, so a lazy
-- construct becomes a statement holding its deep parts on lines of their own
-- (task python-nesting-limits-stress-test).

-- | CPython's @MAXLEVEL@: the deepest bracket nesting one line may reach.
pythonMaxNesting :: Int
pythonMaxNesting = 200

-- | The estimated nesting at which 'spillDeep' cuts a subterm out. Well below
-- 'pythonMaxNesting', since the estimate is structural and the line keeps
-- whatever cannot be spilled.
spillNestingThreshold :: Int
spillNestingThreshold = 64

-- ---------------------------------------------------------------------------
-- Comprehension iterables. Both backends lower an 'IRLetIn' in expression
-- position to an assignment expression, @((v := e), body)[1]@, and 'BMap',
-- 'BZip' and a list's type check to comprehensions. CPython refuses @:=@
-- anywhere inside a comprehension's iterable, even under a lambda or a nested
-- comprehension there ("assignment expression cannot be used in a
-- comprehension iterable expression"), so a let anywhere in the mapped
-- operand -- which the optimizer's CSE produces, e.g. under a materialized
-- marginal's cell list -- made the whole module unloadable (tasks
-- backends-agree-python-walrus-in-comprehension-iterable,
-- python-let-in-a-comprehension-iterable-fails-to-parse).
-- ---------------------------------------------------------------------------

-- | Render a comprehension over a rendered iterable. An iterable with an
-- assignment expression in it is bound to the given temporary first,
-- @((tmp := it), comp(tmp))[1]@, which puts the @:=@ outside the
-- comprehension: Python evaluates a comprehension's first iterable once,
-- eagerly, in the enclosing scope, so this is the same evaluation, and a
-- later rebinding of the temporary (by a nested comprehension reusing it)
-- cannot reach an iteration already under way. An iterable without one is
-- left in place, so every module that loaded before is byte-identical.
bindIterable :: String -> String -> (String -> String) -> String
bindIterable tmp it comp
  | hasAssignmentExpr it = "((" ++ tmp ++ " := " ++ it ++ "), " ++ comp tmp ++ ")[1]"
  | otherwise = comp it

-- | Whether rendered Python contains an assignment expression (@:=@) outside
-- its string literals.
hasAssignmentExpr :: String -> Bool
hasAssignmentExpr = go
  where
    go [] = False
    go (':' : '=' : _) = True
    go (c : cs)
      | c == '"' || c == '\'' = go (skipPyString c cs)
      | otherwise = go cs

-- | Drop the rest of a string literal opened by the given quote.
skipPyString :: Char -> String -> String
skipPyString _ [] = []
skipPyString q ('\\' : _ : cs) = skipPyString q cs
skipPyString q (c : cs)
  | c == q    = cs
  | otherwise = skipPyString q cs

-- | Whether a rendered line opens more brackets than the backends allow
-- themselves ('pythonNestingBudget').
tooDeepForPython :: String -> Bool
tooDeepForPython line = pythonNestingDepth line > pythonNestingBudget

-- | The deepest bracket nesting the backends emit on one line, short of
-- CPython's 'pythonMaxNesting'. The tokenizer's 200 is not the only bound:
-- the parser has a fixed stack (@MAXSTACK@, "Parser stack overflowed - Python
-- source too complex to parse"), and some shapes spend it faster per bracket
-- than others, more so under deep statement nesting. Measured on CPython 3.14
-- (task python-nesting-limits-stress-test): a chain of @(a == ..)@ parses to
-- 192 levels at the top of a function and 175 under 90 nested @if@s, the
-- walrus-tuple let chain the backends emit to 198 and 180, and a topK
-- enumeration line of exactly 200 brackets, 47 levels deep, did not load.
pythonNestingBudget :: Int
pythonNestingBudget = 160

-- | The deepest bracket nesting (@(@, @[@, @{@) of a rendered Python line,
-- ignoring brackets inside string literals.
pythonNestingDepth :: String -> Int
pythonNestingDepth = go 0 0
  where
    go _ m [] = m
    go d m (c:cs)
      | c == '"' || c == '\'' = go d m (skipPyString c cs)
      | c `elem` "([{"       = let d' = d + 1 in go d' (max m d') cs
      | c `elem` ")]}"       = go (d - 1) m cs
      | otherwise            = go d m cs

-- | A subterm that may be evaluated ahead of its line: pure arithmetic over
-- names -- no random draw, no generator reference, no call other than the
-- admitted ones below, no lambda. (Tensor
-- and list builtins such as an index are pure; one carrying a lambda is ruled
-- out by the lambda.)
--
-- An 'IRLetIn' is admitted when its value and body are: its binder scopes
-- only over its own body, which moves with it, so every free name of the
-- subterm is still bound before the line. The let stays where it was inside
-- the subterm -- one under a conditional's arm is still guarded by it, since
-- the conditional moves whole ('generateLetInStatement' emits it as an
-- @if@/@else@ statement with the let inside the arm). Refusing lets made a
-- sum's spine unspillable above any summand that carries a CSE let in an arm,
-- which is what a plan-path fold's enumerated mass looks like (task
-- plan-fold-enum-mass-sum-exceeds-parser-nesting): the summands were cut out
-- one by one and the ~200-deep chain of @+@ over them stayed on the line.
--
-- One kind of call is admitted: a call of a function group's own inference
-- method ('inferenceMethodCall'), with spillable arguments. That is what a
-- function's writeLogits is made of -- one @main.forward(v, x)[0]@ cell per
-- slot of its output plan, consed right-nested, so a V-valued @main@ is a
-- V-deep line (task writelogits-cons-chain-nests-v-deep). The objection to
-- hoisting a call does not apply to these: a probability or cumulative method
-- draws nothing a generator would (it may read a network, which is the same
-- read wherever it happens), and it only ever moves out of a strict position,
-- so the line evaluated it unconditionally anyway. The one thing a reorder can
-- change is which of several failing cells raises first -- the line fails
-- either way.
--
-- The other admitted calls are the module-level functions an ADT declaration
-- emits ('adtCallees'): its constructors, its @is\<Ctor\>@ tests and its field
-- accessors. Each is a fixed, non-recursive Python function that draws
-- nothing; the tests and accessors may raise (on an ANY, on a sibling
-- constructor), which is the same objection as an inference method's failing
-- cell. An answer record's guarded slots read their observations through
-- them (@a0(sample)@), so refusing them kept a shared group's enumeration
-- comprehension -- 91 slots of guard lets around 14 nested coin enumerations,
-- 212 brackets deep -- from moving off its line (task
-- answer-record-group-exceeds-python-paren-depth).
spillable :: [String] -> [String] -> IRExpr -> Bool
spillable callables pureCalls = go
  where
    go (IRSample _)   = False
    go e@(IRApply _ _) =
      let (f, args) = collectApplyChain e
      in (inferenceMethodCall f || adtCall f) && all go args
    -- A comprehension whose body and list are pure. A bare lambda is
    -- refused below, which is right for one that stays a value, but a 'BMap'
    -- applies its lambda on the spot to every element, so moving the whole
    -- comprehension is the same move as moving any other pure subterm. It is
    -- emitted as a statement-level loop ('generateSpillStatement').
    --
    -- This is what reaches a line whose depth is /inside/ a comprehension
    -- body (task python-emitted-expression-exceeds-parser-nesting): an
    -- enumerated 'draw' sums @[body for b in xs]@, and the body -- a chain of
    -- CSE lets and conditionals rendered as walrus tuples -- is ~10 levels
    -- per nested @if@, with nothing on the strict spine outside it to cut.
    -- Purity is checked recursively, so a comprehension whose body holds
    -- another enumerated draw's comprehension moves too (task
    -- chained-answers-exceed-python-paren-depth); the inner one, out of
    -- reach under the outer binder before, then sits on a line of its own.
    go (IRBuiltin BMap [IRLambda _ body, t]) = go body && go t
    go (IRLambda _ _) = False
    -- A nullary constructor (@Rubber@) is a bare variable that is also a
    -- callable name; it is a pure value, and refusing it made every
    -- comprehension that mentions an ADT constant unspillable (task
    -- cross-slot-scene-edit-exceeds-python-paren-depth).
    go (IRVar n)      = n `elem` pureCalls
                        || not (n `elem` callables || isEffectfulVar n
                                || ".generate" `isSuffixOf` n)
    go e              = all go (getIRSubExprs e)

    adtCall (IRVar n) = n `elem` pureCalls && not (n `elem` callables)
    adtCall _ = False

-- | The names of the functions an ADT declaration emits in both Python
-- backends, spelled through the given mangler: every constructor (a class),
-- its @is\<Ctor\>@ test and every field accessor. What 'spillable' admits as
-- a pure call besides an inference method.
adtCallees :: (String -> String) -> [IRADTDecl] -> [String]
adtCallees mangle decls = concat
  [ mangle c : ("is" ++ mangle c) : [ mangle f | (f, _) <- fields ]
  | d <- decls, (c, fields) <- irConstructors d ]

-- | The callee of a call 'spillable' admits: a function group's probability
-- or cumulative method, as 'envToLUT' renamed it (@n.forward@ for @n_prob@,
-- @n.integrate@ for @n_integ@). A generator (@n.generate@), a normal-params
-- method and a bare network or lambda are not admitted.
inferenceMethodCall :: IRExpr -> Bool
inferenceMethodCall (IRVar n) = ".forward" `isSuffixOf` n || ".integrate" `isSuffixOf` n
inferenceMethodCall _ = False

-- | Rename the free occurrences of one variable, stopping under a binder that
-- shadows it.
renameFree :: String -> String -> IRExpr -> IRExpr
renameFree old new = go
  where
    go e = case e of
      IRVar v | v == old -> IRVar new
      IRLetIn n val b | n == old -> IRLetIn n (go val) b
      IRLambda n _ | n == old -> e
      _ -> irDescend go e

-- | The children of a node Python evaluates whenever the node is evaluated,
-- with a function rebuilding the node from replacements for them. 'Nothing'
-- for a leaf, a binder, or a node whose operands are not all strict in a way
-- this can express.
strictChildren :: IRExpr -> Maybe ([IRExpr], [IRExpr] -> IRExpr)
strictChildren expr = case expr of
  IRIf c l r -> Just ([c], \cs -> IRIf (one cs) l r)
  -- A select is the batched backend's @torch.where@ (the scalar backend
  -- desugars every one back to an 'IRIf' first): a call, so all three
  -- operands are evaluated whenever it is.
  IRSelect c t f -> Just ([c, t, f], \cs -> case cs of
                                             [c', t', f'] -> IRSelect c' t' f'
                                             _ -> arityError)
  IROp OpAnd l r -> Just ([l], \cs -> IROp OpAnd (one cs) r)
  IROp OpOr l r -> Just ([l], \cs -> IROp OpOr (one cs) r)
  IROp op l r -> Just ([l, r], \cs -> case cs of
                                        [l', r'] -> IROp op l' r'
                                        _ -> arityError)
  IRUnaryOp op x -> Just ([x], IRUnaryOp op . one)
  IRDensity d ls x -> Just ([x], IRDensity d ls . one)
  IRCumulative d ls x -> Just ([x], IRCumulative d ls . one)
  IRDestruct a x -> Just ([x], IRDestruct a . one)
  IRConstruct t xs -> Just (xs, IRConstruct t)
  IRConformsTo t x -> Just ([x], IRConformsTo t . one)
  IRIsPossible mv x -> Just ([x], IRIsPossible mv . one)
  -- A 'BMap''s lambda is its comprehension's body: it stays with the
  -- comprehension (which may move whole), and only the mapped operand is a
  -- child; 'lazyChildren' counts the body's depth.
  IRBuiltin BMap [l@(IRLambda _ _), t] -> Just ([t], \cs -> IRBuiltin BMap [l, one cs])
  IRBuiltin b xs -> Just (xs, IRBuiltin b)
  -- Python evaluates the callee and every argument before the call. The spine
  -- is taken whole, since this backend uncurries it into one call.
  IRApply _ _ -> let (f, args) = collectApplyChain expr
                 in Just (f : args, \cs -> case cs of
                                             (f' : args') -> foldl IRApply f' args'
                                             [] -> arityError)
  _ -> Nothing
  where
    one [x] = x
    one _ = arityError
    arityError = error "strictChildren: rebuilt with the wrong number of children"

-- | The structural nesting estimate of a subterm: one level per node. An
-- over-estimate of the rendered bracket depth is harmless (it only spills a
-- little early, on a line that has to change anyway).
nestingEstimate :: IRExpr -> Int
nestingEstimate e = case getIRSubExprs e of
  [] -> 0
  cs -> 1 + maximum (map nestingEstimate cs)

-- | Cut the deep strict subterms of a line into let-bindings, returning the
-- bindings in evaluation order and the residual expression. The walk is
-- bottom-up: at a node whose estimated nesting passes
-- 'spillNestingThreshold', every compound, 'spillable' strict child is
-- replaced by a fresh variable, so the node's depth starts over from one.
spillDeep :: [String] -> [String] -> IRExpr -> Supply ([(String, IRExpr)], IRExpr)
spillDeep callables pureCalls = spillWalk (spillable callables pureCalls) False False

-- | The fallback when 'spillDeep' leaves a line too deep (task
-- python-nesting-limits-stress-test): the depth sits where 'spillable' never
-- reaches -- under an impure sibling (@randn() + ..@), in a lambda's body, in
-- the lazy right operand of @and@/@or@, in a conditional's arm. Here /every/
-- compound strict child of a deep node is bound, pure or not, so a lambda
-- becomes a @def@, a conditional an @if@ statement, a comprehension a loop,
-- each of which puts its deep parts on lines of their own. What keeps that
-- sound is order: a subterm is only ever bound together with every strict
-- sibling Python evaluates before it ('spillWalk''s @ordered@), so the
-- bindings run the line's own evaluations in the line's own order, and a
-- binding still never leaves a lazy position. A root that is itself a
-- conditional, a lambda or a comprehension is bound whole, which is what
-- turns its lazy parts into statements.
--
-- The caller first rewrites what its backend evaluates differently from the
-- IR's own reading: the scalar backend's @and@/@or@ into conditionals
-- ('desugarAndOr'), the batched backend's @torch.where@ conditionals into
-- 'IRSelect's. @eagerBool@ says @and@/@or@ are the batched backend's eager
-- @&@/@|@ (lazy only inside a structural condition, which renders them as
-- Python's own).
spillDeepAll :: Bool -> IRExpr -> Supply ([(String, IRExpr)], IRExpr)
spillDeepAll eagerBool e0 = do
  (binds, e') <- spillWalk (const True) True eagerBool e0
  if nestingEstimate e' > spillNestingThreshold && bindableRoot e'
    then do
      n <- demandUniqueNumber
      let tmp = "_s" ++ show n
      return (binds ++ [(tmp, e')], IRVar tmp)
    else return (binds, e')
  where
    bindableRoot e = case e of
      IRIf _ _ _ -> True
      IRLambda _ _ -> True
      IRBuiltin BMap [IRLambda _ _, _] -> True
      _ -> False

-- | @a and b@ as @b if a else False@, @a or b@ as @True if a else b@: the same
-- values and the same laziness for the IR's booleans, in a form whose lazy
-- operand a statement-level @if@ can hold ('spillDeepAll').
desugarAndOr :: IRExpr -> IRExpr
desugarAndOr e = case e of
  IROp OpAnd l r -> IRIf (desugarAndOr l) (desugarAndOr r) (IRConst (VBool False))
  IROp OpOr l r -> IRIf (desugarAndOr l) (IRConst (VBool True)) (desugarAndOr r)
  _ -> irDescend desugarAndOr e

-- | The walk behind 'spillDeep' and 'spillDeepAll': @admit@ says which
-- compound strict children may be bound, @ordered@ binds every compound
-- strict child evaluated before one that produced bindings (so no binding
-- overtakes an evaluation it followed), @eagerBool@ reads @and@/@or@ as the
-- batched backend's eager operators.
spillWalk :: (IRExpr -> Bool) -> Bool -> Bool -> IRExpr -> Supply ([(String, IRExpr)], IRExpr)
spillWalk admit ordered eagerBool e0 = do
  (binds, e', _) <- go False e0
  return (binds, e')
  where
    go inCond (IRLetIn n v b) = do
      (bb, b', d) <- go inCond b
      return ((n, v) : bb, b', d)
    go inCond expr = case walkChildren eagerBool inCond expr of
      Nothing -> return ([], expr, nestingEstimate expr)
      Just (kids, rebuild) -> do
        results <- mapM (uncurry go) kids
        let lazyDepth = maximum (0 : map nestingEstimate (lazyChildren eagerBool inCond expr))
            depth = 1 + maximum (lazyDepth : [d | (_, _, d) <- results])
            -- A kid evaluated before a kid that produced bindings.
            overtaken = [ ordered && any (\(b, _, _) -> not (null b)) later
                        | later <- drop 1 (tails results) ]
        if depth <= spillNestingThreshold && not (or overtaken)
          then return (concat [b | (b, _, _) <- results], rebuild [k | (_, k, _) <- results], depth)
          else do
            cut <- sequence [ spillOne (depth > spillNestingThreshold || o) r | (o, r) <- zip overtaken results ]
            let binds = concat [b | (b, _, _) <- cut]
                kids' = [k | (_, k, _) <- cut]
            return (binds, rebuild kids', 1 + maximum (lazyDepth : [d | (_, _, d) <- cut]))
    spillOne wanted (b, k, d)
      | wanted && compound k && admit k = do
          n <- demandUniqueNumber
          let tmp = "_s" ++ show n
          return (b ++ [(tmp, k)], IRVar tmp, 0)
      | otherwise = return (b, k, d)
    compound (IRVar _) = False
    compound (IRConst _) = False
    -- A literal of constants -- an enumeration domain, what every 'BMap' the
    -- compiler builds maps over -- is one bracket level, so cutting it gains
    -- nothing. Kept in place it stays visible as constants to the batched
    -- backend, which binds a map variable over one as structure
    -- ('SPLL.CodeGenPyTorchBatched.bindMap').
    compound (IRBuiltin (BTensor _) xs) = not (all isConst xs)
    compound _ = True
    isConst (IRConst _) = True
    isConst _ = False

-- | 'strictChildren' with the mode each child is walked in. The batched
-- backend's @and@/@or@ are eager @&@/@|@, strict in both operands, except in
-- a structural condition (an 'IRIf' left after its @torch.where@s became
-- 'IRSelect's), which renders them as Python's lazy @and@/@or@; that reading
-- carries through @not@ and nested @and@/@or@ only.
walkChildren :: Bool -> Bool -> IRExpr -> Maybe ([(Bool, IRExpr)], [IRExpr] -> IRExpr)
walkChildren True inCond expr = case expr of
  IROp op l r | op `elem` [OpAnd, OpOr], not inCond ->
    Just ([(False, l), (False, r)], \cs -> case cs of
                                             [l', r'] -> IROp op l' r'
                                             _ -> error "walkChildren: arity")
  IROp op l r | op `elem` [OpAnd, OpOr] -> Just ([(True, l)], \cs -> IROp op (single cs) r)
  IRUnaryOp OpNot x -> Just ([(inCond, x)], IRUnaryOp OpNot . single)
  IRIf c l r -> Just ([(True, c)], \cs -> IRIf (single cs) l r)
  _ -> fmap (\(ks, rb) -> (map ((,) False) ks, rb)) (strictChildren expr)
walkChildren False _ expr = fmap (\(ks, rb) -> (map ((,) False) ks, rb)) (strictChildren expr)

single :: [IRExpr] -> IRExpr
single [x] = x
single _ = error "walkChildren: rebuilt with the wrong number of children"

-- | The children 'walkChildren' leaves in place: they still count towards the
-- node's depth.
lazyChildren :: Bool -> Bool -> IRExpr -> [IRExpr]
lazyChildren eagerBool inCond expr = case expr of
  IRIf _ l r -> [l, r]
  IROp op _ r | op `elem` [OpAnd, OpOr], not eagerBool || inCond -> [r]
  IRBuiltin BMap [l@(IRLambda _ _), _] -> [l]
  _ -> []

-- ---------------------------------------------------------------------------
-- Indentation. Both backends hoist a method's deep blocks into local
-- functions past this ('SPLL.CodeGenPyTorch.generateMethodBody',
-- 'SPLL.CodeGenPyTorchBatched.generateMethod').
-- ---------------------------------------------------------------------------

-- | CPython's @MAXINDENT@ less one: the deepest indentation level a line may
-- have.
pythonMaxIndent :: Int
pythonMaxIndent = 99

-- | The deepest indentation level among some emitted lines, relative to them.
blockIndent :: [String] -> Int
blockIndent ls = maximum (0 : map ((`div` 4) . length . takeWhile (== ' ')) ls)

-- | CPython's limit on statically nested blocks in one code object
-- (@CO_MAXBLOCKS@, "too many statically nested blocks"): a @for@, @while@,
-- @with@ or @try@ statement, and since 3.12 an inlined list comprehension,
-- each open one. Measured on 3.14: 21 nested loops compile, 22 do not; this
-- keeps the documented 20.
pythonMaxBlocks :: Int
pythonMaxBlocks = 20

-- | The free variables of an IR expression, in order of first occurrence:
-- the parameters a block cut out into a function of its own is passed
-- (closure conversion, both Python backends).
irFreeVars :: IRExpr -> [String]
irFreeVars = nub . go []
  where
    go bound e = case e of
      IRVar v -> [v | v `notElem` bound]
      IRLetIn n v b -> go bound v ++ go (n : bound) b
      IRLambda n b -> go (n : bound) b
      _ -> concatMap (go bound) (getIRSubExprs e)

-- ---------------------------------------------------------------------------
-- Deep constant values (task python-nesting-limits-stress-test). A constant
-- is one leaf to the spill, and its spelling opens a bracket per constructor
-- level: a 210-wide right-nested tuple as a batched DOMAIN entry was a
-- 211-bracket line, and a recursive ADT value nests as deep as it is long.
-- Past 'valueNestingLimit' levels a value is spelled in postfix instead, a
-- flat list the runtime's @nest_build@ rebuilds with a stack:
-- @nest_build([1, 2, nest_ctor(T, 2)])@ is @T(1, 2)@.
-- ---------------------------------------------------------------------------

-- | The deepest constructor nesting a constant is spelled inline with.
valueNestingLimit :: Int
valueNestingLimit = 48

-- | Whether a constant's constructors (tuples, @Either@ arms, ADT
-- constructors, list cells) nest deeper than 'valueNestingLimit'.
valueTooDeep :: GenericValue a -> Bool
valueTooDeep = deeperThan valueNestingLimit
  where
    deeperThan k v
      | k < 0 = True
      | otherwise = any (deeperThan (k - 1)) (valueChildren v)

-- | The constructor children 'valuePostfix' walks into; anything else is a
-- leaf.
valueChildren :: GenericValue a -> [GenericValue a]
valueChildren v = case v of
  VTuple a b -> [a, b]
  VEither (Left a) -> [a]
  VEither (Right a) -> [a]
  VADT _ fs -> fs
  VList (ListCont x xs) -> [x, VList xs]
  _ -> []

-- | A constant in postfix, @nest_build([..])@: each leaf rendered by @leaf@
-- (which is never handed a constructor), then each constructor as a
-- @nest_ctor(cls, arity)@ marker after its children, the ADT class spelled by
-- @ctorRef@.
valuePostfix :: (GenericValue a -> String) -> (String -> String) -> GenericValue a -> String
valuePostfix leaf ctorRef v0 = "nest_build([" ++ intercalate ", " (go v0 []) ++ "])"
  where
    go v acc = case v of
      VTuple a b -> go a (go b (ctor "T" 2 : acc))
      VEither (Left a) -> go a (ctor "Left" 1 : acc)
      VEither (Right a) -> go a (ctor "Right" 1 : acc)
      VADT c fs -> foldr go (ctor (ctorRef c) (length fs) : acc) fs
      VList (ListCont x xs) -> go x (go (VList xs) (ctor "ConsInferenceList" 2 : acc))
      _ -> leaf v : acc
    ctor c k = "nest_ctor(" ++ c ++ ", " ++ show (k :: Int) ++ ")"

-- | The leaves 'valuePostfix' hands its leaf renderer, in order.
valueLeaves :: GenericValue a -> [GenericValue a]
valueLeaves v = case valueChildren v of
  [] -> [v]
  cs -> concatMap valueLeaves cs

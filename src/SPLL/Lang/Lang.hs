module SPLL.Lang.Lang (
  Expr (..)
, ExprF (..)
, ExprStub(..)
, toStub
, Value
, Program (..)
, ThetaTree (..)
, floatApproxEqThresh
, getTypeInfo
, setTypeInfo
, tMap
, tMapM
, makeMain
, tMapHead
, getRType
, Name
, prettyPrintProg
, prettyPrintProgRTyOnly
, prettyPrintProgCustomTI
, prettyPrint
, prettyRType
, getSubExprs
, setSubExprs
, containedVars
, varsOfExpr
, freeVarsExpr
, allNamesExpr
, substituteVar
, readOnceInPlace
, evaluatedOnceInPlace
, hasRandomLeaf
, drawingDecls
, entersInPlace
, enterInPlace
, renameFreeVar
, containsRandomSource
, predicateExpr
, predicateFlat
, predicateProg
, isNotTheta
, constructVList
, multiValueToValueList
, multiValueContainsContinuous
, multiValueIsFinite
, multiValueCardinality
, valueListToMultiValue
, nubValues
, allValuesIn
, valueInMultiValue
, unionMultiValues
, autoDeriveMultiValue
, resolveMultiAuto
, resolveMultiAutoE
, resolveNeuralAnnotation
, resolveMultiValueTypeDecl
, containsMultiValueTypeRef
, neuralValueType
, neuralInputType
, isNeuralInputType
, containsTensor
, hasEquality
, elementAt
, getFunctionNames
, lookupNeural
, printFlat
, InjFName(..)
, isStaticZero
, isZeroValue
, mayBeInfiniteFloat
) where

import SPLL.Lang.Types
import SPLL.IR.Value
import SPLL.ReservedNames (uniformName, normalName)
import SPLL.Typing.PType (PType(Deterministic))
import SPLL.Typing.RType
import SPLL.IR.ADT
import SPLL.Typing.AlgebraicDataTypes (irADTDecl)

import qualified Data.Set as Set
import Data.Maybe
import Data.List (nub, transpose, find, intercalate)
import Control.Monad (zipWithM)
import Data.Traversable (mapAccumL)

toStub :: Expr -> ExprStub
toStub expr = case node expr of
  IfThenElse {}  -> StubIfThenElse
  ThetaI {}      -> StubThetaI
  Subtree {}     -> StubSubtree
  Constant {}    -> StubConstant
  Var {}         -> StubVar
  InjF {}        -> StubInjF
  Lambda {}      -> StubLambda
  Apply {}       -> StubApply
  ReadNN {}      -> StubReadNN

predicateFlat :: (Expr -> Bool) -> Expr -> Bool
predicateFlat f e = f e && all (predicateFlat f) (getSubExprs e)

-- | True if the expression contains a source of randomness: a reference to a
-- non-deterministic variable (the builtin distributions @Uniform@/@Normal@ are
-- 'Var' nodes, as are references to probabilistic top-level functions) or a
-- neural-network read. Run this on a body already passed through
-- 'SPLL.IRCompiler.reinferRecovered', so recovered variables (and whatever is
-- computed from them) are 'Deterministic' and don't count.
containsRandomSource :: Expr -> Bool
containsRandomSource e = isSource e || any containsRandomSource (getSubExprs e)
  where
    isSource (Expr ti (Var _))    = pType ti /= Deterministic
    isSource (Expr _ (ReadNN {})) = True
    isSource _                    = False

containedVars :: (Expr -> Set.Set String) -> Expr -> Set.Set String
containedVars f e = Set.union (f e) (foldl Set.union Set.empty (map (containedVars f) (getSubExprs e)))

predicateProg :: (Expr -> Bool) -> Program -> Bool
predicateProg f (Program decls _ _ _ _) = and (map (predicateExpr f . snd) decls)

predicateExpr :: (Expr -> Bool) -> Expr -> Bool
predicateExpr f e = f e && and (map (predicateExpr f) (getSubExprs e))

-- | The variables occurring free in an expression. 'Lambda' is the only binder
-- in 'ExprF' -- a surface @draw@ is already an 'Apply' of a 'Lambda' by the
-- time anything sees it -- so this is the whole scoping story.
freeVarsExpr :: Expr -> Set.Set String
freeVarsExpr (Expr _ (Var v)) = Set.singleton v
freeVarsExpr (Expr _ (Lambda x b)) = Set.delete x (freeVarsExpr b)
freeVarsExpr (Expr _ f) = foldr (Set.union . freeVarsExpr) Set.empty f

-- | Every name an expression mentions, free or bound.
allNamesExpr :: Expr -> Set.Set String
allNamesExpr (Expr _ (Var v)) = Set.singleton v
allNamesExpr (Expr _ (Lambda x b)) = Set.insert x (allNamesExpr b)
allNamesExpr (Expr _ f) = foldr (Set.union . allNamesExpr) Set.empty f

-- | @substituteVar x r e@ is @e[x := r]@: every free occurrence of @x@ in @e@
-- replaced by its own copy of @r@. Capture-avoiding: a 'Lambda' in @e@ whose
-- binder is free in @r@, and under which @x@ occurs, has its binder renamed to
-- a name mentioned nowhere in @r@ or in its body before the substitution
-- descends. Renaming is pure (the fresh name is picked by scanning, not drawn
-- from a supply), so the result is a function of the inputs alone.
--
-- Each occurrence gets @r@ verbatim, annotations and source spans included, so
-- a diagnostic on a substituted copy points at the definition the user wrote.
-- This is what the lazy @define@ binding desugars to: every use of the name is
-- the defining expression written out again, and so an independent draw.
substituteVar :: String -> Expr -> Expr -> Expr
substituteVar x r = go
  where
    fvR = freeVarsExpr r
    go e@(Expr _ (Var v))
      | v == x = r
      | otherwise = e
    go e@(Expr t (Lambda y b))
      | y == x = e
      | not (x `Set.member` freeVarsExpr b) = e
      | y `Set.member` fvR =
          let avoid = Set.unions [fvR, allNamesExpr b, Set.singleton x]
              y' = head [n | i <- [0 :: Int ..], let n = y ++ "_s" ++ show i, not (n `Set.member` avoid)]
          in Expr t (Lambda y' (go (renameFreeVar y y' b)))
      | otherwise = Expr t (Lambda y (go b))
    go (Expr t f) = Expr t (fmap go f)

-- | @readOnceInPlace x body@: does @body@ read @x@ exactly once, and not
-- under a function value? The read may not sit under a lambda (a function
-- value, which may be called any number of times), but it may sit in the
-- value or the body of a nested @let@ (the applied literal lambda the parser
-- makes of one), which is evaluated once. Such a read is evaluated at most
-- once, by the body itself, so the variable's marginal law is the bound
-- value's own law there, and @body[x := arg]@ denotes what the binding does.
-- A nested @let@ on the way commutes with the binding: @draw p = Uniform in
-- draw q = Uniform in (q, p < q)@ is @draw q = Uniform in (q, Uniform < q)@,
-- since @q@'s value does not read @p@ (task
-- comparison-of-two-witnessed-latents-finite-slot-mask-refused, the mask of
-- @(p, (q, p < q))@ with @p@ unobserved).
-- No binder in @body@ may rebind @x@ or a name @arg@ reads: a nested
-- binding's body is fetched from the program as written by chain name, still
-- reading @x@, and the compiler reads @arg@ there by name
-- ('SPLL.IRCompiler.Monad.inPlaceArgs'), with nothing renamed.
--
-- The single predicate of the in-place engine (task
-- dispatch-on-law-certificates): the modality engine's certificate
-- ('SPLL.Typing.ModalityInfer.CertInPlace'), the compiler's construction and
-- the set-witness walk's entry into an inner binding all read it.
readOnceInPlace :: String -> Expr -> Expr -> Bool
readOnceInPlace = readsInPlace (+)

-- | 'readOnceInPlace', also where each arm of an @if@ reads the variable once:
-- only one of them is evaluated. For an argument that may be copied, a name.
evaluatedOnceInPlace :: String -> Expr -> Expr -> Bool
evaluatedOnceInPlace = readsInPlace max

-- | One read in place, with the way the reads of an @if@'s two arms count.
readsInPlace :: (Int -> Int -> Int) -> String -> Expr -> Expr -> Bool
readsInPlace arms x arg body =
  go body == Just 1
    && Set.null (Set.intersection (binders body) (Set.insert x (freeVarsExpr arg)))
  where
    binders (Expr _ (Lambda y b)) = Set.insert y (binders b)
    binders (Expr _ f) = foldr (Set.union . binders) Set.empty f
    go (Expr _ (Var v)) = Just (if v == x then 1 else 0)
    go (Expr _ (Lambda y b))
      | y == x || not (x `Set.member` freeVarsExpr b) = Just 0
      | otherwise = Nothing
    go (Expr _ (Apply (Expr _ (Lambda y b)) a))
      | y == x = go a
      | otherwise = (+) <$> go a <*> go b
    go (Expr _ (IfThenElse c a b)) = (+) <$> go c <*> (arms <$> go a <*> go b)
    go (Expr _ f) = sum <$> traverse go (foldr (:) [] f)

-- | Does an expression draw fresh randomness itself: a primitive
-- distribution or a neural read anywhere in it? A part with none can only be
-- random through the variables and calls it reads.
hasRandomLeaf :: Expr -> Bool
hasRandomLeaf (Expr _ (Var n)) = n == normalName || n == uniformName
hasRandomLeaf (Expr _ (ReadNN _ _)) = True
hasRandomLeaf e = any hasRandomLeaf (getSubExprs e)

-- | The declarations whose evaluation may draw, by themselves or through one
-- they name.
drawingDecls :: [FnDecl] -> Set.Set String
drawingDecls decls = grow (Set.fromList [ f | (f, b) <- decls, hasRandomLeaf b ])
  where
    named = [ (f, freeVarsExpr b) | (f, b) <- decls ]
    grow known
      | Set.size more == Set.size known = known
      | otherwise = grow more
      where more = Set.union known (Set.fromList [ f | (f, vs) <- named, not (Set.disjoint vs known) ])

-- | Can the inner binding @let y = e in b@ be entered in place, as
-- @b[y := e]@? Where @b@ reads @y@ once with no binder on the way
-- ('readOnceInPlace'), or where @e@ is a variable that names a value
-- (@isValue@: a local, not a declaration, which a read re-runs): an alias,
-- whose every read is that one value, wherever it sits (@draw g = f in
-- draw x = p in g x@; task
-- alias-between-curried-lambdas-refuses-enumerable-and-function-arguments).
-- 'substituteVar' renames any binder on the way that would capture it.
entersInPlace :: (String -> Bool) -> String -> Expr -> Expr -> Bool
entersInPlace isValue y e b = readOnceInPlace y e b || case e of
  Expr _ (Var v) -> isValue v
  _ -> isProjection e && isJust (readOf e)
  where
    -- A component of such a value (@draw (a, b) = p@) is that value's own.
    isProjection (Expr _ (InjF (Named f) [_])) = f `elem` ["fst", "snd"]
    isProjection _ = False
    readOf (Expr _ (Var v)) = if isValue v then Just v else Nothing
    readOf e'@(Expr _ (InjF _ [a])) | isProjection e' = readOf a
    readOf _ = Nothing

-- | An expression with the inner bindings it opens with entered in place
-- ('entersInPlace'): @let y = e in b@ is @b[y := e]@, repeatedly. The
-- set-witness walk's entry into an inner binding, for a pattern that matches
-- the shape of a value: a projection of a literal pair still sees the pair
-- when a @draw@ binds it first (@fst (draw v = (x, 0.0) in v)@).
enterInPlace :: (String -> Bool) -> Expr -> Expr
enterInPlace isValue (Expr _ (Apply (Expr _ (Lambda y b)) e))
  | entersInPlace isValue y e b = enterInPlace isValue (substituteVar y e b)
enterInPlace _ e = e

-- | @renameFreeVar old new e@ renames the free occurrences of @old@ in @e@ to
-- @new@; each keeps its own annotation, so chain names are untouched. The
-- caller guarantees @new@ is mentioned nowhere in @e@, so no binder there can
-- capture it.
renameFreeVar :: String -> String -> Expr -> Expr
renameFreeVar old new e@(Expr t (Var v))
  | v == old = Expr t (Var new)
  | otherwise = e
renameFreeVar old new e@(Expr t (Lambda z b))
  | z == old = e
  | otherwise = Expr t (Lambda z (renameFreeVar old new b))
renameFreeVar old new (Expr t f) = Expr t (fmap (renameFreeVar old new) f)

varsOfExpr :: Expr -> Set.Set String
varsOfExpr expr = case node expr of
  Var name -> Set.singleton name
  _ -> Set.empty

isNotTheta :: Expr -> Bool
isNotTheta expr = case node expr of
  ThetaI {} -> False
  _ -> True

-- | Replace the annotation on the root node only.
tMapHead :: (Expr -> TypeInfo) -> Expr -> Expr
tMapHead f expr = expr { ann = f expr }

-- | Bottom-up rewrite of every node's annotation. The callback sees the
-- *original* node (children not yet rewritten).
tMap :: (Expr -> TypeInfo) -> Expr -> Expr
tMap f expr = Expr (f expr) (fmap (tMap f) (node expr))

makeMain :: Expr -> Program
makeMain expr = Program [("main", expr)] [] [] [] []

-- | Monadic 'tMap'. The annotation effect runs before the children's.
tMapM :: Monad m => (Expr -> m TypeInfo) -> Expr -> m Expr
tMapM f expr = do
  t <- f expr
  n <- traverse (tMapM f) (node expr)
  return (Expr t n)

getSubExprs :: Expr -> [Expr]
getSubExprs = foldr (:) [] . node

-- | Replace the sub-expressions of a node, positionally. The replacement list
-- must have the same length as 'getSubExprs' of the same node (except for
-- 'InjF', whose arity is variable).
setSubExprs :: Expr -> [Expr] -> Expr
setSubExprs (Expr t (InjF n _)) subExprs = Expr t (InjF n subExprs)
setSubExprs expr subExprs
  | length subExprs /= length (getSubExprs expr) = error "unmatched expr in setSubExprs"
  | otherwise = Expr (ann expr) (snd (mapAccumL replace subExprs (node expr)))
  where
    replace (x:rest) _ = (rest, x)
    replace []       _ = error "unmatched expr in setSubExprs"

getTypeInfo :: Expr -> TypeInfo
getTypeInfo = ann

setTypeInfo :: Expr -> TypeInfo -> Expr
setTypeInfo expr t = expr { ann = t }

-- | True if the MultiValue has a continuous (Real) leaf anywhere. Such a value set
-- has no finite enumeration: 'multiValueToValueList' would yield only its discrete
-- residue, so enum-based inference must never be offered for it (the enum-annotation
-- pass declines to tag it, and 'isEnumerable' in the IRCompiler refuses it).
-- 'MultiTypeRef' is resolved away before MultiValues reach tags, so it is structural
-- here; 'MultiAuto' must likewise be resolved before asking.
multiValueContainsContinuous :: MultiValue -> Bool
multiValueContainsContinuous MultiContinuous = True
multiValueContainsContinuous (MultiDiscretes _) = False
multiValueContainsContinuous (MultiTuple a b) = multiValueContainsContinuous a || multiValueContainsContinuous b
multiValueContainsContinuous (MultiEither a b) = multiValueContainsContinuous a || multiValueContainsContinuous b
multiValueContainsContinuous (MultiADT constrs) = any (any multiValueContainsContinuous . snd) constrs
multiValueContainsContinuous (MultiTypeRef _) = False
multiValueContainsContinuous MultiAuto = False

-- | True if the MultiValue enumerates a non-empty, statically finite set of values,
-- so that 'multiValueToValueList' is total on it and returns every value of the
-- domain. Stricter than @not . 'multiValueContainsContinuous'@ in two ways that
-- matter to a caller who wants the enumeration itself rather than a yes/no on
-- enum-based inference: an unresolved 'MultiAuto'/'MultiTypeRef' is refused (the
-- former makes 'multiValueToValueList' @error@, the latter has no case at all),
-- and a composite is finite only if /every/ slot is -- an @Either@ with one
-- continuous arm enumerates its discrete arm alone, which is a strict subset of
-- the domain and would silently under-enumerate.
--
-- Backs the batched dense-enumeration mode (design heterogeneous-batch-inference
-- M3), which needs the whole domain or nothing.
multiValueIsFinite :: MultiValue -> Bool
multiValueIsFinite MultiContinuous = False
multiValueIsFinite MultiAuto = False
multiValueIsFinite (MultiTypeRef _) = False
multiValueIsFinite (MultiDiscretes vals) = not (null vals)
multiValueIsFinite (MultiTuple a b) = multiValueIsFinite a && multiValueIsFinite b
multiValueIsFinite (MultiEither a b) = multiValueIsFinite a && multiValueIsFinite b
-- A nullary constructor has no fields, so @all _ []@ is vacuously true and the
-- constructor contributes exactly one value -- which is what we want.
multiValueIsFinite (MultiADT constrs) = not (null constrs) && all (all multiValueIsFinite . snd) constrs

-- | The value set a list of values describes, as a 'MultiValue' shaped after
-- the values themselves (tuples split into their components, and so on).
--
-- Every level is a /set/: each leaf list ('MultiDiscretes') is de-duplicated,
-- and every component list recurses through this same function down to one.
-- De-duplicating a structured list before splitting it would change nothing:
-- a component's distinct values, in first-occurrence order, are the same with
-- or without the repeated rows, and so is each constructor's first occurrence.
-- It would only cost a whole-value 'nubValues' per level, which over the 2^20
-- values of a 20-field constructor was most of a test's time (task
-- structural-enum-propagation-test-is-the-critical-path). Without the leaf
-- de-duplication, a tuple's component lists carry one copy of a
-- component per tuple it occurs in -- the four distinct values of
-- @(Bool, Bool)@ split into @[T,T,F,F]@ and @[T,F,T,F]@ -- and since
-- 'multiValueToValueList' enumerates a 'MultiTuple' as the product of its
-- components, the enumeration then repeats each tuple once per copy (16 values
-- for those 4). That is wrong twice over. Inference sums over the enumeration,
-- so every duplicate is counted again: @draw t = (Uniform < 0.5, Uniform < 0.3)
-- in if fst t then 1 else 2@ answered @p(1) = 2.0@. And the duplication
-- compounds with nesting -- the tuple one level up re-splits an already
-- inflated list -- so a right-nested tuple of @n@ Bools enumerated roughly
-- @2^(n^2/2)@ values and 'SPLL.Analysis' spent seconds, then minutes,
-- evaluating them (task structured-accessor-compile-blowup).
valueListToMultiValue :: [Value] -> MultiValue
valueListToMultiValue = byShape
  where
  byShape lst@((VEither _):_) | all isVEither lst = MultiEither lVals rVals
    where
      lVals = valueListToMultiValue [l | VEither (Left l) <- lst]
      rVals = valueListToMultiValue [r | VEither (Right r) <- lst]
  byShape ((VEither _):_) = error "Not all elements in the list are Eithers"
  byShape lst@((VTuple _ _):_) | all isVTuple lst = MultiTuple aVals bVals
    where
      aVals = valueListToMultiValue [a | VTuple a _ <- lst]
      bVals = valueListToMultiValue [b | VTuple _ b <- lst]
  byShape ((VTuple _ _):_) = error "Not all elements in the list are Tuples"
  byShape lst@((VADT _ _):_) | all isVADT lst = MultiADT (map reconstructConstructor cns)
    where
      cns = nub [cn | VADT cn _ <- lst]
      reconstructConstructor cn =
        let field_lists = [fields | VADT cn' fields <- lst, cn' == cn]
            transposed_fields = if null field_lists then [] else transpose field_lists
        in (cn, map valueListToMultiValue transposed_fields)
  byShape ((VADT _ _):_) = error "Not all elements in the list are ADTs"
  byShape lst = MultiDiscretes (nubValues lst)

-- | 'nub' for values, in O(n log n) rather than O(n^2).
--
-- A value domain is routinely a vocabulary-sized list of @Int@s, and every
-- enumeration that builds or unions one de-duplicates it; with 'nub' that is
-- V^2 comparisons, which at V = 10^4 was most of the compile time of a
-- two-operand agreement (task agreement-compile-time-quadratic-in-domain).
--
-- 'GenericValue' has no 'Ord' (a closure holds an expression), so the values
-- that have a first-order shape are de-duplicated through an ordered
-- 'ValueKey', and the rest -- closures, tensors, theta trees, @ANY@ markers,
-- NaN -- through 'elem' as before. The two groups never compare equal to each
-- other (a key covers the whole value, and what has no key differs from every
-- keyed value in some constructor, or is a NaN, which equals nothing), so the
-- result is exactly 'nub''s: the same values, in order of first occurrence.
nubValues :: Eq a => [GenericValue a] -> [GenericValue a]
nubValues = go Set.empty []
  where
    go _ _ [] = []
    go keyed unkeyed (v:vs) = case valueKey v of
      Just k
        | k `Set.member` keyed -> go keyed unkeyed vs
        | otherwise -> v : go (Set.insert k keyed) unkeyed vs
      Nothing
        | v `elem` unkeyed -> go keyed unkeyed vs
        | otherwise -> v : go keyed (v : unkeyed) vs

-- | Whether every value of the first list is a member of the second ('elem'),
-- in O((n + m) log m) rather than O(n m), through the same 'ValueKey' as
-- 'nubValues'. A value without a key is looked up with 'elem' among the
-- second list's keyless values, which is exact for the same reason
-- 'nubValues' is (task neural-int-read-compile-quadratic-in-domain: a
-- writeLogits plan checked a V-value support against its V-value domain).
allValuesIn :: Eq a => [GenericValue a] -> [GenericValue a] -> Bool
allValuesIn vs ds = all member vs
  where
    keyed = Set.fromList [k | Just k <- map valueKey ds]
    unkeyed = [d | d <- ds, isNothing (valueKey d)]
    member v = case valueKey v of
      Just k -> k `Set.member` keyed
      Nothing -> v `elem` unkeyed

-- | An ordered stand-in for a first-order value, for 'nubValues'. Two values
-- with keys are '==' exactly when their keys are.
data ValueKey = KBool Bool | KInt Int | KSymbol String | KFloat Double | KUnit
              | KList [ValueKey] | KTuple ValueKey ValueKey
              | KLeft ValueKey | KRight ValueKey | KADT String [ValueKey]
              deriving (Eq, Ord)

valueKey :: GenericValue a -> Maybe ValueKey
valueKey (VBool b) = Just (KBool b)
valueKey (VInt i) = Just (KInt i)
valueKey (VSymbol s) = Just (KSymbol s)
-- NaN is unequal to itself, which an ordered key cannot express.
valueKey (VFloat d) | isNaN d = Nothing
                    | otherwise = Just (KFloat d)
valueKey VUnit = Just KUnit
valueKey (VList l) = KList <$> listKeys l
  where
    listKeys EmptyList = Just []
    listKeys (ListCont x xs) = (:) <$> valueKey x <*> listKeys xs
    listKeys AnyList = Nothing
valueKey (VTuple a b) = KTuple <$> valueKey a <*> valueKey b
valueKey (VEither (Left l)) = KLeft <$> valueKey l
valueKey (VEither (Right r)) = KRight <$> valueKey r
valueKey (VADT c fs) = KADT c <$> mapM valueKey fs
valueKey _ = Nothing

unionMultiValues :: MultiValue -> MultiValue -> MultiValue
-- No values at all, of whatever type: the other arm's set.
unionMultiValues (MultiDiscretes []) b = b
unionMultiValues a (MultiDiscretes []) = a
unionMultiValues MultiContinuous MultiContinuous = MultiContinuous
-- A Float-typed conditional with a continuous arm and an enumerated one (`if c
-- then fst s else 1.0` off a `(Real, ..)` read) has continuous support: the
-- union is the continuous set. Tags carry continuous leaves since task
-- of-annotation-and-auto-derived-enumeration-divergence.
unionMultiValues MultiContinuous (MultiDiscretes _) = MultiContinuous
unionMultiValues (MultiDiscretes _) MultiContinuous = MultiContinuous
unionMultiValues (MultiDiscretes as) (MultiDiscretes bs) = MultiDiscretes (nubValues (as ++ bs))
unionMultiValues (MultiEither ls1 rs1) (MultiEither ls2 rs2) = MultiEither (unionMultiValues ls1 ls2) (unionMultiValues rs1 rs2)
unionMultiValues (MultiTuple ls1 rs1) (MultiTuple ls2 rs2) = MultiTuple (unionMultiValues ls1 ls2) (unionMultiValues rs1 rs2)
unionMultiValues (MultiADT constrs1) (MultiADT constrs2) = MultiADT (map (\cn -> (cn, unionConstr cn)) cNames)
  where
    cNames = nub $ map fst constrs1 ++ map fst constrs2
    -- A constructor only one side lists keeps that side's fields. Zipping
    -- against the absent side's empty list dropped them: the arms of
    -- @if c then Zero else Two 1 False@ unioned to a field-less @Two@, the
    -- enumerated domain held the malformed value @Two@, and the field
    -- accessor died on it (fuzz-admission-oracle-bugs item 1).
    unionConstr cn = case (lookup cn constrs1, lookup cn constrs2) of
      (Just fs1, Just fs2) -> zipWith unionMultiValues fs1 fs2
      (Just fs1, Nothing)  -> fs1
      (Nothing, Just fs2)  -> fs2
      (Nothing, Nothing)   -> []
-- Both operands describe the same RType (they are the two arms of one
-- conditional), so a shape mismatch here is an upstream inconsistency, not a
-- union this function is entitled to widen.
unionMultiValues a b = error ("unionMultiValues: mismatched value-set shapes " ++ show a ++ " and " ++ show b)

-- | Attempt to derive the full MultiValue enumeration for an RType without any explicit
-- annotation. Succeeds for types with a finite, statically-known set of values (Bool, Float
-- as a continuous leaf, and Tuples/Eithers/non-recursive ADTs built from such types). Fails
-- for Int and Symbol (unbounded domains) and for recursive ADTs (would not terminate).
autoDeriveMultiValue :: [ADTDecl] -> RType -> Either String MultiValue
autoDeriveMultiValue adtDecls0 = autoDeriveFrom adtDecls0 []

-- | 'autoDeriveMultiValue', carrying the ADTs being derived on the way down.
-- A directly self-referential field never re-enters (it becomes a
-- 'MultiTypeRef'), so meeting one of those ADTs again is recursion through
-- another type (mutual, @A -> B -> A@), which has no depth to unroll to: it
-- refuses rather than recursing forever (task
-- mutually-recursive-adt-hangs-compiler).
autoDeriveFrom :: [ADTDecl] -> [String] -> RType -> Either String MultiValue
autoDeriveFrom _ _ TFloat = Right MultiContinuous
-- A Float tensor's elements are each continuous (a diagonal Gaussian head);
-- any other element type has no probabilistic plan (decision C of design
-- tensors-in-core-language), which the Validator refuses with its own
-- diagnostic before a plan is ever asked for.
autoDeriveFrom _ _ (TTensor _ TFloat) = Right MultiContinuous
autoDeriveFrom _ _ TBool = Right (MultiDiscretes [VBool True, VBool False])
autoDeriveFrom _ _ TInt = Left "cannot auto-derive an enumeration for Int (unbounded) - specify the values explicitly, e.g. [0,1,2,...,10]"
autoDeriveFrom _ _ TSymbol = Left "cannot auto-derive an enumeration for Symbol - specify the values explicitly"
autoDeriveFrom adtDecls visiting (Tuple a b) = MultiTuple <$> autoDeriveFrom adtDecls visiting a <*> autoDeriveFrom adtDecls visiting b
autoDeriveFrom adtDecls visiting (TEither a b) = MultiEither <$> autoDeriveFrom adtDecls visiting a <*> autoDeriveFrom adtDecls visiting b
autoDeriveFrom adtDecls visiting (TADT name) = case find ((== name) . dataName) adtDecls of
  _ | name `elem` visiting ->
        Left ("cannot auto-derive '" ++ name ++ "', which is mutually recursive with "
              ++ intercalate ", " (reverse (takeWhile (/= name) visiting))
              ++ " - give its MultiValue explicitly")
  Nothing -> Left ("unknown ADT '" ++ name ++ "' referenced in neural declaration")
  Just adt
    | isRecursive adt -> case adtDepth adt of
        -- A recursive type auto-derives to its declared default depth: build the
        -- constructor set with a MultiTypeRef at each self-referential field, then
        -- unroll it with the shared resolver (same one the explicit `of Nx.{...}`
        -- form uses). Without a depth there is no finite enumeration to derive.
        Just d  -> do
          body <- MultiADT <$> mapM deriveConstructorRec (constructors adt)
          return (resolveMultiValueTypeDecl d body (name, body))
        Nothing -> Left ("cannot auto-derive recursive ADT '" ++ name ++ "' without a recursion depth - add `depth N` to its `data` declaration, or give a depth-limited MultiValue explicitly, e.g. 3x." ++ name ++ ".{...}")
    | otherwise -> MultiADT <$> mapM deriveConstructor (constructors adt)
  where
    visiting' = name : visiting
    isRecursive adt = any (any ((== TADT name) . snd) . snd) (constructors adt)
    deriveConstructor (cName, fields) = (,) cName <$> mapM (autoDeriveFrom adtDecls visiting' . snd) fields
    -- A directly self-referential field becomes a MultiTypeRef for the unroller;
    -- every other field auto-derives as usual. (Only direct recursion is detected;
    -- nested `ListOf (TADT name)` or mutual recursion still needs an explicit `of`;
    -- mutual recursion refuses through `visiting`.)
    deriveConstructorRec (cName, fields) = (,) cName <$> mapM deriveField fields
    deriveField (_, TADT n) | n == name = Right (MultiTypeRef name)
    deriveField (_, ft)                 = autoDeriveFrom adtDecls visiting' ft
autoDeriveFrom _ _ ty = Left ("cannot auto-derive a MultiValue for type " ++ show ty ++ " - specify it explicitly")

-- | Resolve "_" (MultiAuto) placeholders within a (possibly partial) MultiValue annotation,
-- recursing alongside the corresponding RType. Leaves everything else untouched.
-- Partial: a placeholder auto-derivation refuses is an 'error' here. Callers
-- that can report a diagnostic use 'resolveMultiAutoE'.
resolveMultiAuto :: [ADTDecl] -> RType -> MultiValue -> MultiValue
resolveMultiAuto adtDecls ty mv = either error id (resolveMultiAutoE adtDecls ty mv)

-- | 'resolveMultiAuto' with its refusal as a value. The message names the slot
-- the refused placeholder sits in (@fst@, @snd.fromRight@, a field name), so
-- @of ([0,1], _)@ over @(Int, Int)@ points at the @_@, not at the whole clause.
-- Only placeholders are filled: every part the annotation writes out is kept
-- exactly as written.
resolveMultiAutoE :: [ADTDecl] -> RType -> MultiValue -> Either String MultiValue
resolveMultiAutoE adtDecls = go [] []
  where
    -- @seen@: the ADTs whose placeholder is being expanded on the way down. A
    -- placeholder over a product or sum is the product or sum of placeholders,
    -- so a refusal deeper down still names its own slot; meeting one of those
    -- ADTs again is mutual recursion, which has no depth to unroll to. A
    -- directly recursive ADT is derived whole: its unrolling (to the `depth N`
    -- of its declaration) is 'autoDeriveMultiValue''s.
    go seen path (Tuple a b) MultiAuto = go seen path (Tuple a b) (MultiTuple MultiAuto MultiAuto)
    go seen path (TEither a b) MultiAuto = go seen path (TEither a b) (MultiEither MultiAuto MultiAuto)
    go seen path ty@(TADT name) MultiAuto
      | name `elem` seen = refuse path ("cannot auto-derive '" ++ name ++ "', which is mutually recursive with "
                                        ++ intercalate ", " (map show (filter (/= name) seen)) ++ " - give its MultiValue explicitly")
      | Just adt <- find ((== name) . dataName) adtDecls
      , not (any (any ((== ty) . snd) . snd) (constructors adt))
      = go (name : seen) path ty (MultiADT [(cn, map (const MultiAuto) fs) | (cn, fs) <- constructors adt])
    go _ path ty MultiAuto = either (refuse path) Right (autoDeriveMultiValue adtDecls ty)
    go seen path (Tuple a b) (MultiTuple l r) = MultiTuple <$> go seen ("fst" : path) a l <*> go seen ("snd" : path) b r
    go seen path (TEither a b) (MultiEither l r) = MultiEither <$> go seen ("fromLeft" : path) a l <*> go seen ("fromRight" : path) b r
    go seen path (TADT name) (MultiADT cs) = MultiADT <$> mapM resolveConstr cs
      where
        fieldsOf cn = case find ((== name) . dataName) adtDecls of
          Just adt -> fromMaybe [] (lookup cn (constructors adt))
          Nothing -> []
        resolveConstr (cn, mvs) = (,) cn <$> zipWithM (\(fn, ft) mv -> go seen (fn : path) ft mv) (fieldsOf cn) mvs
    go _ _ _ mv = Right mv
    refuse path err = Left (if null path then err else err ++ " (at slot " ++ intercalate "." (reverse path) ++ ")")

-- | The one 'MultiValue' a read-logits neural declaration's output is annotated
-- with, as every consumer must read it (task
-- of-annotation-and-auto-derived-enumeration-divergence): the declaration's own
-- clause, else a registry entry for the target type (@neural writeLogits :: T
-- of M@; the order of 'SPLL.AutoNeural.resolvePartitionAnnotation'), else @of
-- _@; and every @_@ is auto-derived in place. The plan
-- engine's layout and Analysis's enumeration tag both come from here, which is
-- what makes "no @of@", "@of _@" and the equivalent explicit clause compile to
-- the same program.
resolveNeuralAnnotation :: [ADTDecl] -> [(RType, MultiValue)] -> NeuralDecl -> Either String MultiValue
resolveNeuralAnnotation adtDecls registry (name, declTy, tag) = case neuralValueType declTy of
  Nothing -> Left ("neural declaration '" ++ name ++ "' is not of the form (input -> T)")
  Just target ->
    let written = fromMaybe MultiAuto (maybe (lookup target registry) Just tag)
    in either (\err -> Left ("neural declaration '" ++ name ++ "': " ++ err)) Right
         (resolveMultiAutoE adtDecls target written)

-- | Unroll a recursive MultiValue to a finite depth. The @(String, MultiValue)@
-- pair is the recursion binder: every 'MultiTypeRef' whose name matches is
-- replaced by the binder's body and the depth decremented. At depth 1 the
-- constructors that would recurse again are dropped; at 0 there is nothing left
-- to unroll. Used by both the explicit @of Nx.{...}@ clause (Parser) and the
-- auto-derivation of a depth-annotated @data@ type ('autoDeriveMultiValue').
resolveMultiValueTypeDecl :: Int -> MultiValue -> (String, MultiValue) -> MultiValue
resolveMultiValueTypeDecl 0 (MultiTypeRef _) _ = error "Cannot recurse, no depth left"
resolveMultiValueTypeDecl 1 (MultiTypeRef _) (declName, MultiADT constrs) = MultiADT (filter (\(_, args) -> not $ any (containsMultiValueTypeRef declName) args) constrs)
resolveMultiValueTypeDecl depthLeft (MultiTypeRef refName) decl@(declName, declVal) | declName == refName = resolveMultiValueTypeDecl (depthLeft - 1) declVal decl
resolveMultiValueTypeDecl _ (MultiDiscretes d) _ = MultiDiscretes d
resolveMultiValueTypeDecl _ MultiContinuous _ = MultiContinuous
resolveMultiValueTypeDecl _ MultiAuto _ = MultiAuto
resolveMultiValueTypeDecl depthLeft (MultiTuple l r) decl =
  MultiTuple (resolveMultiValueTypeDecl depthLeft l decl)
             (resolveMultiValueTypeDecl depthLeft r decl)
resolveMultiValueTypeDecl depthLeft (MultiEither l r) decl =
  MultiEither (resolveMultiValueTypeDecl depthLeft l decl)
              (resolveMultiValueTypeDecl depthLeft r decl)
resolveMultiValueTypeDecl depthLeft (MultiADT cons) decl =
  MultiADT [(cname, map (\mv -> resolveMultiValueTypeDecl depthLeft mv decl) args) |
            (cname, args) <- cons]
-- Only the one binder introduced by `Nx.` (or by the `depth N` auto-derivation)
-- is in scope, and its body has to be the constructor set the last level drops
-- recursive constructors from. Anything else is a reference this unroller
-- cannot close.
resolveMultiValueTypeDecl 1 (MultiTypeRef refName) (_, declVal) =
  error ("Cannot unroll recursion reference '" ++ refName ++ "': its binder is " ++ show declVal ++ ", not a constructor set")
resolveMultiValueTypeDecl _ (MultiTypeRef refName) (declName, _) =
  error ("Unknown recursion reference '" ++ refName ++ "'; the only bound name is '" ++ declName ++ "'")

containsMultiValueTypeRef :: String -> MultiValue -> Bool
containsMultiValueTypeRef _ (MultiDiscretes _) = False
containsMultiValueTypeRef _ MultiContinuous = False
containsMultiValueTypeRef _ MultiAuto = False
containsMultiValueTypeRef n (MultiTypeRef m) = n == m
containsMultiValueTypeRef n (MultiEither l r) = containsMultiValueTypeRef n l || containsMultiValueTypeRef n r
containsMultiValueTypeRef n (MultiTuple l r) = containsMultiValueTypeRef n l || containsMultiValueTypeRef n r
containsMultiValueTypeRef n (MultiADT constrs) = any (\(_, args) -> any (containsMultiValueTypeRef n) args) constrs

-- | The output (target) RType of a read-logits neural declaration's "input -> target"
-- arrow type - i.e. the type a NeuralDecl's MultiValue annotation describes. The input
-- must be admissible ('isNeuralInputType'); the reverse (source -> Symbol) shape has been
-- removed (rejected at validation by 'SPLL.Validator.validateNeuralShape').
neuralValueType :: RType -> Maybe RType
neuralValueType (TArrow inp target) | isNeuralInputType inp = Just target
neuralValueType _ = Nothing

-- | The input RType of a read-logits neural declaration, when it is admissible.
neuralInputType :: RType -> Maybe RType
neuralInputType (TArrow inp _) | isNeuralInputType inp = Just inp
neuralInputType _ = Nothing

-- | The types a neural network may consume (task tensor-type-shaped-neural-inputs;
-- design tensors-in-core-language §3): an opaque @Symbol@ handle, a @Float@, a
-- shaped @Tensor[s] τ@, and tuples of those. @Symbol@ stays a first-class input
-- beside @Tensor@ permanently (decision D7). Every shaped input packs into a flat
-- vector in the order 'SPLL.AutoNeural.inputLayoutString' prints.
isNeuralInputType :: RType -> Bool
isNeuralInputType TSymbol       = True
isNeuralInputType TFloat        = True
isNeuralInputType (TTensor _ e) = isTensorElemType e
isNeuralInputType (Tuple a b)   = isNeuralInputType a && isNeuralInputType b
isNeuralInputType _             = False

-- | Does a type mention a tensor anywhere? Tensor-typed neural /outputs/ are
-- slice S2 of tensors-in-core-language and refused until then.
--
-- A 'TADT' is looked through to its constructors' field types in the given
-- declarations (task neural-output-tensor-check-misses-adt-fields); each ADT
-- is visited once, so recursive and mutually recursive types terminate. An
-- ADT with no declaration contributes no tensor.
containsTensor :: [ADTDecl] -> RType -> Bool
containsTensor decls = go Set.empty
  where
    go _    (TTensor _ _) = True
    go seen (Tuple a b)   = go seen a || go seen b
    go seen (TEither a b) = go seen a || go seen b
    go seen (ListOf a)    = go seen a
    go seen (TArrow a b)  = go seen a || go seen b
    go seen (TADT n)
      | n `Set.member` seen = False
      | otherwise = any (go (Set.insert n seen))
          [ ty | ADTDecl{dataName = d, constructors = cs} <- decls, d == n
               , (_, fields) <- cs, (_, ty) <- fields ]
    go _    _             = False

-- | Whether values of a type can be compared with @==@: a function cannot, nor a
-- theta tree, nor anything that holds one.
hasEquality :: [ADTDecl] -> RType -> Bool
hasEquality decls = go Set.empty
  where
    go seen ty = case ty of
      TArrow _ _  -> False
      TThetaTree  -> False
      Tuple a b   -> go seen a && go seen b
      TEither a b -> go seen a && go seen b
      ListOf a    -> go seen a
      TADT n | n `Set.notMember` seen ->
        and [ go (Set.insert n seen) t
            | ADTDecl{dataName = d, constructors = cs} <- decls, d == n, (_, fields) <- cs, (_, t) <- fields ]
      _ -> True

getRType :: Value -> RType
getRType (VBool _) = TBool
getRType (VInt _) = TInt
getRType (VSymbol _) = TSymbol
getRType (VFloat _) = TFloat
getRType VUnit = TUnit
getRType (VList (ListCont a _)) = ListOf $ getRType a
getRType (VList EmptyList) = NullList
getRType (VTuple t1 t2) = Tuple (getRType t1) (getRType t2)
getRType (VEither (Left a)) = TEither (getRType a) SPLL.Typing.RType.NotSetYet
getRType (VEither (Right a)) = TEither SPLL.Typing.RType.NotSetYet (getRType a)
getRType (VList AnyList) = ListOf SPLL.Typing.RType.NotSetYet
getRType (VThetaTree _) = TThetaTree
getRType (VADT name _) = TADT name
-- A closure's argument and result types are not recoverable from the runtime
-- value, and the marginal wildcards deliberately stand for values of any type.
getRType v@(VClosure {}) = error ("getRType: no return type for " ++ show v)
getRType VAny = error "getRType: ANY is a marginal-query wildcard, not a typed value"
getRType (VAnyExcept _) = error "getRType: ANY-except is a marginal-query wildcard, not a typed value"
getRType (VError e) = error ("getRType: on an error value: " ++ e)
-- A tensor is homogeneous, so its first element names the element type. An
-- empty tensor has no element to read it from (a well-formed shape is never
-- empty: rank 0 and zero extents are refused by the parser).
getRType (VTensor sh (x : _)) = TTensor sh (getRType x)
getRType (VTensor sh []) = error ("getRType: an empty tensor of shape " ++ prettyShape sh ++ " has no element type")

lookupNeural :: String -> [NeuralDecl] -> Maybe (RType, Maybe MultiValue)
lookupNeural name decls = foldr (\(n, r, t) ret -> if n == name then Just (r, t) else ret) Nothing decls

-- Returns explicit functions declared as well as implicit functions from ADTs
getFunctionNames :: Program -> [String]
getFunctionNames p = explicitFs ++ implicitFs
  where
    explicitFs = map fst (functions p)
    implicitFs = implicitFunctionNames (map irADTDecl (adts p))

prettyPrintProg :: Program -> [String]
prettyPrintProg = prettyPrintProgCustomTI prettyFullTypeInfo

prettyPrintProgRTyOnly :: Program -> [String]
prettyPrintProgRTyOnly = prettyPrintProgCustomTI prettyRTypeOnly

prettyPrintProgCustomTI :: (TypeInfo -> String) -> Program -> [String]
prettyPrintProgCustomTI fn (Program decls neuralsDecl adtsDecl _ _) = concatMap prettyPrintADTs adtsDecl ++  concatMap (prettyPrintDecl fn) decls ++ concatMap prettyPrintNeural neuralsDecl

prettyPrintADTs :: ADTDecl  -> [String]
prettyPrintADTs ADTDecl{dataName=name, constructors=constr, adtDepth=d} = ("data " ++ name ++ "::" ++ maybe "" (\n -> " depth " ++ show n) d):map (\rts -> "\n|"++ show rts) constr

prettyPrintNeural :: NeuralDecl -> [String]
prettyPrintNeural (name, ty, range) = l1:l2:(l3 range):[]
  where
    l1 = ("--- Neural: " ++ name ++ "---")
    l2 = ("\t :: " ++ show ty)
    l3 (Just (MultiDiscretes lst)) = ("\t" ++ (show $ length lst))
    l3 (Nothing) = ("\t" ++ show (0 :: Int))
    l3 _ = "prettyprint not implemented"

prettyPrintDecl :: (TypeInfo -> String) -> FnDecl -> [String]
prettyPrintDecl fn (name, expr) = ("--- Function: " ++ name ++ "---") : prettyPrintCustomTI fn expr

prettyFullTypeInfo :: TypeInfo -> String
prettyFullTypeInfo ti = show ti

prettyRTypeOnly :: TypeInfo -> String
prettyRTypeOnly ti = prettyRType (rType ti)

-- | Render an 'RType' in the vocabulary a *user* writes, not the constructor
-- names the solver carries. A type in a diagnostic should be one the reader can
-- find in their own source: @[Object]@, not @ListOf (TADT "Object")@.
prettyRType :: RType -> String
prettyRType (TArrow a b) = "(" ++ prettyRType a ++ ") -> (" ++ prettyRType b ++ ")"
prettyRType (TVarR (SPLL.Typing.RType.TV name)) = name
prettyRType TBool = "Bool"
prettyRType TInt = "Int"
prettyRType TSymbol = "Symbol"
prettyRType TFloat = "Float"
prettyRType TUnit = "()"
prettyRType TThetaTree = "ThetaTree"
prettyRType (ListOf t) = "[" ++ prettyRType t ++ "]"
prettyRType (Tuple a b) = "(" ++ prettyRType a ++ ", " ++ prettyRType b ++ ")"
prettyRType (TEither a b) = "Either " ++ prettyRType a ++ " " ++ prettyRType b
prettyRType (TTensor sh e) = "Tensor" ++ prettyShape sh ++ " " ++ prettyRType e
-- An ADT is named by its `data` declaration, so the name is the whole story.
prettyRType (TADT name) = name
prettyRType NullList = "[]"
-- A part of a pattern's type the pattern says nothing about.
prettyRType NotSetYet = "_"
-- The remainder are solver-internal and have no surface spelling: an
-- unconstrained tuple and a least-upper-bound obligation. Showing the
-- constructor is the honest rendering.
prettyRType other = show other

prettyPrint :: Expr -> [String]
prettyPrint = prettyPrintCustomTI prettyFullTypeInfo

prettyPrintCustomTI :: (TypeInfo -> String) -> Expr -> [String]
prettyPrintCustomTI fn expr =
  fstLine : indented
    where
      childExprs = getSubExprs expr
      indented = map indent $ concatMap (prettyPrintCustomTI fn) childExprs :: [String]
      indent ls = "    " ++ ls
      fstLine = printFlat expr ++ " :: (" ++ fn (getTypeInfo expr) ++ ")"

printFlat :: Expr -> String
printFlat expr = case node expr of
  IfThenElse {} -> "IfThenElse"
  ThetaI _ i -> "Theta_" ++ show i
  Subtree _ i -> "Subtree_" ++ show i
  Constant x -> "Constant (" ++ show x ++ ")"
  Var a -> "Var " ++ a
  InjF (Named fname) _ -> "InjF (" ++ fname ++ ")"
  Lambda name _ -> "\\" ++ name  ++ " -> "
  Apply {} -> "Apply"
  ReadNN name _ -> "ReadNN " ++ name

-- | 'mult'/'multI''s absorbing element, known statically: a literal zero, or
-- an expression whose whole value set (its 'DiscreteValues' tag) is the single
-- value zero -- @4 * 0@ (fuzz-admission-oracle-bugs item 6). Shared by
-- 'SPLL.Typing.ModalityInfer' (which types the product a point mass) and
-- 'SPLL.IRCompiler' (which compiles it as one, instead of inverting a product
-- through a division by zero, which found every value impossible).
isStaticZero :: Expr -> Bool
isStaticZero (Expr _ (Constant v)) = isZeroValue v
isStaticZero (Expr ti _) = case [ mv | DiscreteValues mv <- tags ti ] of
  (MultiDiscretes [v] : _) -> isZeroValue v
  _ -> False

-- | Whether a Float node may evaluate to an infinity, by what is known of it
-- statically: a literal infinity, or a 'DiscreteValues' set holding one
-- (@recip 0.0@, so @x / 0.0@). A product with such a factor is not affine in
-- its other operand: @x * inf@ is a signed infinity, NaN at @x = 0@ (task
-- zero-divisor-probability-disagrees-with-generate), so 'SPLL.Typing.ModalityInfer'
-- gives it no affine form and 'SPLL.IRCompiler' measures it as point masses.
mayBeInfiniteFloat :: Expr -> Bool
mayBeInfiniteFloat (Expr _ (Constant v)) = isInfiniteValue v
mayBeInfiniteFloat (Expr ti _) = case [ mv | DiscreteValues mv <- tags ti ] of
  (MultiDiscretes vs : _) -> any isInfiniteValue vs
  _ -> False

isInfiniteValue :: Value -> Bool
isInfiniteValue (VFloat d) = isInfinite d
isInfiniteValue _ = False

isZeroValue :: Value -> Bool
isZeroValue (VFloat 0) = True
isZeroValue (VInt 0) = True
isZeroValue _ = False

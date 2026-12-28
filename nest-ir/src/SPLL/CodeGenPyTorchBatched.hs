-- | Batched (tensor) PyTorch code generation (design pytorch-tensorizer, M2).
--
-- The scalar backend ('SPLL.CodeGenPyTorch') emits Python that works one query
-- point at a time: @math.exp@, Python floats, @if@ statements. The batched
-- backend emits /branch-free, elementwise/ Python that feeds a whole batch of
-- query points through at once, using @torch.where@ in place of data-dependent
-- @if@ and @torch.*@ in place of @math.*@. Plain broadcasting then batches it
-- for free (the classic probabilistic-circuits compilation style).
--
-- Two facts make this a small backend rather than a rewrite. First, the select
-- pass ('SPLL.IRSelectPass') has already turned every data-dependent, elementwise
-- 'IRIf' in the prob/integ bodies into an 'IRSelect'; here we simply lower those
-- to @torch.where@ instead of desugaring them back to @if@. Second, once every
-- conditional is a select, a prob body is one big /expression/ — there is no
-- statement-level @if:/elif:@ machinery to emit at all (contrast
-- 'SPLL.CodeGenPyTorch.generateStatementBlock'): the body is a let-spine of
-- assignments ending in a @return@.
--
-- Only the /tensor fragment/ is supported (design "Scope"): float/int/bool
-- leaves in fixed-shape tuples, no @VAny@ marginals. A
-- program outside it is refused at compile time with a diagnostic naming the
-- offending construct ('batchedGuard'), in the style of the set-valued-witness
-- refusals.
--
-- Lists, @Either@ arms, ADT constructors and structure-directed recursion /are/
-- in the fragment, via design heterogeneous-batch-inference (M1 lists, M2
-- constructor tags): the host bucketing wrapper
-- (@pythonLibBatched.bucketed@) partitions a batch by structural signature
-- before calling the kernel, so within one call the shape is uniform. That
-- turns every shape-directed test into a plain Python bool, which this backend
-- keeps as a real @if@ statement ('structural', 'hoistStructural') over
-- structure-of-arrays data, and makes list recursion terminate at a
-- bucket-uniform depth. The other half of the dichotomy -- a *value*-dependent
-- branch that chooses between structures -- is served by a second strategy,
-- a per-structure split of the batch at the select ('splitStructureSelects').
-- The same split serves value-dependent recursion: a branch guarding a
-- recursive call is split, so each element recurses as deep as on the scalar
-- backend ('splitGenRecursion' is generate's version). The guard still
-- refuses the shapes the split does not reach ('recOffenders').
module SPLL.CodeGenPyTorchBatched
  ( generateFunctionsBatched
  , generateFunctionsBatchedWith
  , batchedGuard
  , prepBatchedBody
  , usesStructureSplit
  , usesPartialSplit
  , usesSelectDemotion
  , usesPureCallees
  , structural
  , hoistStructural
  , SEnv(..)
  , adtEnv
  , adtEnvWith
  , enumAdtNames
  ) where

import SPLL.IntermediateRepresentation
import SPLL.IRTypeCheck (CheckedIR, checkedEnv)
import SPLL.IR.Value (shapeRank, shapeNumel)
import SPLL.IR.Type (IRType(ITFloat), IRADTDecl(..))
import SPLL.IR.Value (CompilerError, GenericValue(..), GenericList(..), GenericMultiValue(..), multiValueToValueList, multiValueCardinality)
-- 'pyDouble' is shared with the scalar backend for the same reason
-- 'pyMangle' is: it renders a *Python language* literal, not a call into
-- pythonLib.py. The ban below is on 'pyVal', whose hazard is naming runtime
-- constructors that pythonLibBatched.py does not define.
import SPLL.CodeGenPyTorch (envToLUT, normalRefName, replaceCalls, pyMangle, pyDouble, pyAttrBase, groupClassName, irFreeVars, MemoPlan(..), memoPlan, memoDecorate)
import SPLL.IR.ADT (accessorMismatchMessage, fieldAccessorOwners)
import Data.Bifunctor (first)
import Data.List (intercalate, intersect, isSuffixOf, nub, partition, (\\))
import Data.Containers.ListUtils (nubOrd)
import Data.Maybe (fromMaybe, isJust, listToMaybe)
import Control.Monad (foldM)
import Control.Monad.State (State, evalState, get, put)
import qualified Data.Set as Set
import SPLL.IROptimizer (deterministicGens)
import SPLL.IRUtil (allNamesIR)
import SPLL.PythonNesting (tooDeepForPython, spillDeep, adtCallees, renameFree, bindIterable, spillDeepAll, pythonMaxBlocks, valueTooDeep, valuePostfix, valueLeaves, pythonMaxIndent, blockIndent)
import Utils (Supply, demandUniqueNumber, evalSupply)

-- | Entry point mirroring 'SPLL.CodeGenPyTorch.generateFunctions', but for the
-- batched backend and fallible: it runs the fragment guard over every emitted
-- prob/integ/generate body and returns a refusal diagnostic ('Left') if any is
-- outside the tensor fragment. The 'Bool' is the same generate-boilerplate
-- flag.
--
-- Generate ineligibility (recursive, or a still-unsupported shape) is a hard
-- 'Left' here, exactly like forward/integrate (task neural-generate-parity,
-- an explicit choice over keeping M4's per-class stub now that a neural
-- read-logits network's generate is usually eligible). M4 originally made a
-- single class's generate ineligibility degrade to a runtime-raising stub
-- rather than aborting the whole compile, because every neural read-logits
-- group unconditionally had a
-- 'genFun' and batched generate did not yet support any of them -- a hard
-- failure would have broken batched compilation of every neural corpus
-- program the moment generate was attempted at all.
--
-- This has one known, accepted cost in the current corpus: @twiceApplication@
-- (@main = (\f -> f (f Uniform)) (\x -> x * 2.0)@, a nullary higher-order
-- application) has forward/integrate bodies the optimizer beta-reduces down
-- to plain arithmetic, but a *generate* body that still contains a literal,
-- un-reduced 'IRLambda'/'IRApply' -- unrelated to neural read-logits networks, and not
-- something this task's fragment additions cover. Under M4's stub it still
-- contributed forward/integrate coverage to the batched differential; under
-- this hard rule the whole program is refused, dropping it out of batched
-- mode entirely (measured: 92→91 eligible corpus programs, 461→457 points).
-- Accepted per Viktor (2026-07-22) as the honest cost of a hard, uniform
-- contract, rather than special-casing the stub back in for this one shape.
generateFunctionsBatched :: Bool -> CheckedIR -> Either CompilerError [String]
generateFunctionsBatched = generateFunctionsBatchedWith False

-- | 'generateFunctionsBatched', with the recursion memo switched on by the
-- first argument (CLI @--memoRecursion@; 'SPLL.CodeGenPyTorch.memoPlan').
generateFunctionsBatchedWith :: Bool -> Bool -> CheckedIR -> Either CompilerError [String]
generateFunctionsBatchedWith memo genBoil checked =
 let env0 = checkedEnv checked in
  -- A refusal is worded from the mangled environment below; report it in the
  -- names the user wrote ('unmangleDiagnostic').
  first (unmangleDiagnostic pyMangle env0) (emitBatched memo genBoil env0)

emitBatched :: Bool -> Bool -> IREnv -> Either CompilerError [String]
emitBatched memo genBoil env0 = do
      -- Same identifier hygiene as the scalar backend: ADT names that are
      -- Python keywords are mangled in the emitted code, and every IR
      -- reference to them is renamed to match. The declarations keep the
      -- user's names, so 'ctorNames' below -- which is analysis, matched
      -- against IR variable names rather than printed -- is mangled explicitly.
      --
      -- A per-mask variant still carrying a @VAnyExcept@ placeholder is
      -- retired to a runtime refusal of that one mask, as on the scalar
      -- backends ('retireUnrenderableVariants', rendered by 'retiredMethod'),
      -- rather than refusing the whole program.
      let BatchedProgram env@(IREnv funcs adts consts) evals pureNames methods = batchedProgram env0
      let lut = envToLUT env ++ [ (n ++ evalSuffix, n ++ "." ++ evalMethodName) | (n, _) <- evals ]
          -- The recursion memo's decorators, by raw method name (the scalar
          -- backend's 'memoPlan'; the runtime half is pythonLibBatched's
          -- nest_memo, which keys a tensor by identity, so a [B] column is
          -- shared only where the very same tensor recurs).
          decorators raw
            | not memo = []
            | raw `Set.member` memoMembers plan = ["@nest_memo"]
            | raw `Set.member` memoScopes plan = ["@nest_memo_scope"]
            | otherwise = []
          plan = memoPlan env
          -- Every group's generate method, raw (pre-rename) name and body: the
          -- self-contained recursion check ('hasGenCycle') walks these
          -- directly, mirroring 'checkCallGraph's raw-name convention.
          genRaw = [ (n ++ "_gen", e) | IRFunGroup{groupName=n, genFun=Just (e, _)} <- funcs ]
          -- Every group's generate arity, keyed by its *post-LUT* name, used to
          -- thread the batch-size parameter through cross-function generate
          -- calls ('attachBatchCalls'), which runs after the same renaming.
          genArities = [ (fromMaybe raw (lookup raw lut), length (fst (unwrapLambdas e))) | (raw, e) <- genRaw ]
          -- A nullary pure callee is referenced by a bare name, emitted as a call.
          nullaryCalls = [ fromMaybe n (lookup n lut) | (n, e) <- methods, n `elem` pureNames
                                                      , null (fst (unwrapLambdas e)) ]
      -- The ADT-derived name sets every pass below shares: constructor names
      -- (the dichotomy guard's notion of *structure*, M2), the nullary ones
      -- (emitted as instantiations, the same rule and reason as
      -- 'SPLL.CodeGenPyTorch.generateFunctions'' callableNames) and the
      -- @is\<Ctor\>@ predicates ('structural' shape-directed conditions).
      -- Enum collapse (task batched-bucketing-splits-on-nullary-constructors):
      -- an ADT whose constructors are all nullary carries no structure, so its
      -- values are packed into one bucket as a per-element tag tensor and its
      -- @is\<Ctor\>@ tests become per-element masks. That is only sound where
      -- no such test chooses between *structures* (the dichotomy guard) or
      -- guards recursion; rather than predicting that, the program is emitted
      -- with every enum collapsed first, and the fallback is per ADT: a
      -- refusal caused by a collapsed enum's test names that ADT
      -- ('refusalBlame'), which is dropped from the collapsed set (its tags
      -- keyed into the bucket signature exactly as before) and the emission
      -- retried. A refusal no collapsed enum is blamed for re-emits with
      -- nothing collapsed, so its outcome -- refusal or not -- is exactly the
      -- uncollapsed backend's. At most k+1 attempts for k enums, and the
      -- fallback is never worse than the uncollapsed backend.
      let attempt enums = do
            let env' = withPartialCalls lut methods
                         (adtEnvWith enums adts) { sGenNames = map fst genArities
                                                 , sMethodSCCs = methodSCCs lut pureNames methods
                                                 , sNullaryCalls = nullaryCalls }
            () <- checkCallGraph env' pureNames methods
            classes <- mapM (generateClass (groupClassName env) env' lut genArities genRaw pureNames evals decorators) funcs
            return (enums, classes)
          settle enums = case attempt enums of
            Right ok -> Right ok
            Left r
              | blamed@(_:_) <- refusalBlame r `intersect` enums -> settle (enums \\ blamed)
              | null enums -> Left (refusalMessage r)
              | otherwise  -> first refusalMessage (attempt [])
      (enums, classes) <- settle (enumAdtNames adts)
      constLines <- mapM renderConst consts
      let body = generateADTClassesBatched enums adts ++ constLines
             ++ (if null consts then [] else [""])
             ++ concat classes
             ++ ["", "# Example Initialization"]
             ++ map (\IRFunGroup{groupName=n} -> n ++ " = " ++ groupClassName env n ++ "()") funcs
      return $ if genBoil
        then [ "from pythonLibBatched import *"
             , "import torch"
             , "import math"
             , "from torch.nn import Module", "" ] ++ body
        else body

-- | A refusal from the collapsed-enum emission path: the diagnostic, plus the
-- collapsed enumerations ('enumAdtNames') whose @is\<Ctor\>@ tests the refused
-- construct reads -- the ADTs that, keyed back into the bucket signature,
-- could make that test structural and so lift the refusal. Empty when no
-- collapsed enum is involved, which 'generateFunctionsBatched' treats as an
-- ordinary refusal of the program. The blame may over-approximate (it is read
-- off what a condition mentions, not what makes it fail); that costs only
-- collapse, never correctness, since every retry is re-checked in full.
data Refusal = Refusal { refusalBlame :: [String], refusalMessage :: CompilerError }

unblamed :: CompilerError -> Refusal
unblamed = Refusal []

-- | The offender a guard reports: one no collapsed enum is blamed for, if any,
-- since stripping enums cannot lift that refusal; otherwise the first.
pickOffender :: [([String], a)] -> Maybe ([String], a)
pickOffender offs = listToMaybe ([o | o@([], _) <- offs] ++ offs)

-- | The batched twin of 'SPLL.CodeGenPyTorch.generateADTClasses': one Python
-- class per constructor, plus its @is\<Ctor\>@ predicate and field accessors.
-- The constructor tag is structure (part of the bucket signature, uniform
-- within a kernel call), so the predicate answers a plain Python bool; the
-- fields are @[B]@ tensors, so @__eq__@ is elementwise like @T.__eq__@ -- except
-- on a tag mismatch, which is structural and answers a Python @False@.
--
-- The accessors are **guarded**, exactly as the scalar backend's are
-- ('SPLL.CodeGenPyTorch.generateADTAccessor', task
-- @adt-accessor-type-too-permissive@): a read off a sibling constructor
-- refuses with 'SPLL.Typing.AlgebraicDataTypes.accessorMismatchMessage'
-- rather than with whatever torch-land happens to raise (task
-- @batched-adt-accessor-unguarded@).
--
-- The worry that kept this out of that task was that a throw is the wrong
-- shape in a backend whose refusals are a NaN @poison()@ precisely because
-- both arms of a select are evaluated -- so a guard could turn a
-- currently-correct program, one whose wrong-constructor read is selected
-- away, into a crash. That worry does not survive contact with what the guard
-- actually replaces. Where the field name is declared by **one** constructor
-- -- every shape the worry was about -- the guard is strictly weaker than the
-- attribute read it fronts: where @isinstance(x, Ctor)@ is False, the bare
-- @return x.color@ already raised @AttributeError@, because a sibling has no
-- such attribute. Eager evaluation of a masked-away arm crashes today, guarded
-- or not; all that changes is that it crashes in the compiler's own words.
-- (The eager-accessor crash itself is fixed elsewhere and differently, by
-- keeping constructor tests out of expression position -- 'structural', task
-- @batched-ctor-test-not-structural-eager-accessor@.)
--
-- There is exactly one shape where @x.color@ *does* succeed on a sibling, and
-- it is worth being precise about, because there the change is not free: a
-- field name declared by **two** constructors, where both instances carry the
-- attribute, so the bare read is accidentally polymorphic over them. That
-- read is now refused. This is deliberate and is the second half of the task:
-- 'fieldAccessorOwners' resolves such a name first-wins, which is what
-- 'findField' (the interpreter) and 'lookupRType' (the type environment) both
-- already mean, while emitting one @def@ per constructor made Python
-- last-wins. Accessors are therefore emitted once per field *name*, out here
-- rather than inside 'one'.
--
-- So batched loses a leniency the reference semantics never had: the
-- interpreter *errors* on that read, with this very message. Being
-- accidentally more capable than the reference is the divergence this task
-- exists to remove, not a capability worth keeping. The shape itself is now
-- rejected at validation (task adt-sibling-shared-field-accessor-unreachable:
-- a field name may be declared by one constructor only), so no valid program
-- reaches the first-wins resolution any more; it stays as a defensive
-- identity.
--
-- 'throw' is a new name in pythonLibBatched.py, added for this and
-- deliberately raising rather than poisoning: a poison would convert a
-- programmer error into a silent NaN, which is the opposite of what the
-- shared diagnostic is for, and NaN propagation through a @torch.where@ is
-- the failure mode @batched-adt-cdf-refusal-becomes-nan@ had to add a runtime
-- guard for.
generateADTClassesBatched :: [String] -> [IRADTDecl] -> [String]
generateADTClassesBatched enums decls =
  concatMap oneDecl decls
  ++ concatMap (uncurry accessor) (fieldAccessorOwners decls)
  where
    oneDecl d
      | irDataName d `elem` enums = concat (zipWith (enumCtor (irDataName d)) [0 :: Int ..] (map fst (irConstructors d)))
      | otherwise               = concatMap one (irConstructors d)
    -- A constructor of a collapsed (all-nullary) ADT: it carries its ADT's
    -- name and its tag index as class attributes, which is what
    -- 'pythonLibBatched.signature' keys on (one bucket for the whole ADT) and
    -- what '_pack' stacks into an 'EnumBatch' tag tensor. Its test and its
    -- equality then answer a per-element [B] mask against a packed batch, and
    -- a plain Python bool against another single instance.
    enumCtor adtName i rawName =
      let name = pyMangle rawName in
      ["class " ++ name ++ ":"]
      ++ indentOnce ( [ "_enum = " ++ show adtName
                      , "_enum_tag = " ++ show i
                      , ""
                      , "def __init__(self):" ]
                      ++ indentOnce ["self._fields = []"]
                      ++ [ ""
                         , "def __eq__(self, other):" ]
                      ++ indentOnce [ "if isinstance(other, EnumBatch): return other == self"
                                    , "return isinstance(other, " ++ name ++ ")" ])
      ++ [""]
      ++ ["def is" ++ name ++ "(x):"] ++ indentOnce ["return is_ctor(x, " ++ name ++ ")"]
      ++ [""]
    accessor fieldName ctorName =
      ("def " ++ pyMangle fieldName ++ "(x):")
      : indentOnce [ "if not isinstance(x, " ++ pyMangle ctorName ++ "): throw("
                       ++ show (accessorMismatchMessage fieldName ctorName)
                       ++ " + \" Got: \" + type(x).__name__)"
                   , "return x." ++ pyMangle fieldName ]
      ++ [""]
    one (rawName, fieldDecls) =
      let name   = pyMangle rawName
          fields = map (pyMangle . fst) fieldDecls in
      ["class " ++ name ++ ":"]
      ++ indentOnce (("def __init__(self" ++ concatMap (", " ++) fields ++ "):")
           : indentOnce (map (\f -> "self." ++ f ++ " = " ++ f) fields
                         -- Always set _fields, even when empty: the bucketing
                         -- wrapper uses its presence to recognise a
                         -- constructor-tagged value, and a nullary constructor
                         -- is pure tag with nothing to pack.
                         ++ ["self._fields = [" ++ intercalate ", " fields ++ "]"]))
      ++ [""]
      ++ indentOnce ("def __eq__(self, other):"
           : indentOnce (("if not isinstance(other, " ++ name ++ "): return False")
               : [if null fields then "return True"
                  else "return " ++ intercalate " & "
                         -- M4: 'eq', not raw '==' -- a field may be a
                         -- bucket-uniform ANY wildcard (pythonLibBatched.py).
                         [ "eq(self." ++ f ++ ", other." ++ f ++ ")" | f <- fields ]]))
      ++ [""]
      ++ ["def is" ++ name ++ "(x):"] ++ indentOnce ["return isinstance(x, " ++ name ++ ")"]
      ++ [""]

-- | Render a top-level constant binding, refusing one whose shape has no
-- batched representation ('batchedVal').
renderConst :: (String, IRValue) -> Either CompilerError String
renderConst (n, v) = case batchedVal v of
  Just s  -> Right (n ++ " = " ++ s)
  Nothing -> Left ("batched mode: top-level constant " ++ n
                   ++ " has a shape with no batched representation: " ++ show v
                   ++ ". The tensor fragment admits only float/int/bool leaves "
                   ++ "in fixed-shape tuples.")

-- | Emit one function group's class: the prob ('forward'), integ
-- ('integrate'), and generate methods -- all three a hard fragment refusal
-- (task neural-generate-parity: generate's ineligibility used to degrade to a
-- runtime-raising stub per class, M4; it is now a compile-time refusal like
-- forward/integrate, see 'renderGen').
generateClass :: (String -> String) -> SEnv -> [(String, String)] -> [(String, Int)] -> [(String, IRExpr)] -> [String] -> [(String, IRFunDecl)] -> (String -> [String]) -> IRFunGroup -> Either Refusal [String]
generateClass clsName env lut genArities genMethods pureNames evals decorators (IRFunGroup name gen prob integ _ normal doc _ dom variantOf) = do
  let method m raw d
        | Just ls <- retiredMethod variantOf m d = Right ls
        | otherwise = memoDecorate (decorators raw) <$> generateMethod (enterMethod raw env) lut m name d
      -- A pure callee is emitted only where a prob/integ path reaches it
      -- ('pureCallees').
      reached raw = if raw `elem` pureNames then id else const Nothing
  p <- maybe (Right []) (method "forward" (name ++ "_prob")) prob
  i <- maybe (Right []) (method "integrate" (name ++ "_integ")) integ
  nm <- maybe (Right []) (method "normal_params" (normalRefName name)) (reached (normalRefName name) normal)
  ev <- maybe (Right []) (method evalMethodName (name ++ evalSuffix)) (reached (name ++ evalSuffix) (lookup name evals))
  g <- maybe (Right []) (renderGen env lut genArities genMethods name) gen
  let commentLines = map ("# " ++) (lines doc)
      initLine = "class " ++ clsName name ++ "(Module):"
      -- Dense enumeration (M3): rendered domain, and the two extra methods per
      -- inference method whose signature it fits. Purely additive -- `forward`,
      -- `integrate` and `generate` above are byte-identical either way.
      domLines = denseDomainLines dom
      pDense = if null domLines then [] else denseMethods env lut "forward" prob
      iDense = if null domLines then [] else denseMethods env lut "integrate" integ
      -- Emit the domain constant only if something reads it: a finite domain on
      -- a group whose methods all take extra per-point arguments is real, but
      -- has no dense entry point to justify the constant.
      domSection = if null pDense && null iDense then [] else domLines
      -- A group with no emitted method (e.g. a tuple 'component' group
      -- carrying only a normal function no prob/integ path reads) would
      -- otherwise produce a syntactically empty class body. Nothing calls it
      -- ('checkCallGraph'), so a `pass` body keeps the instantiation valid.
      sections = filter (not . null) [domSection, i, iDense, p, pDense, nm, ev, g]
      methodBody = if null sections then ["pass"] else intercalate [""] sections
  return $ commentLines ++ [initLine] ++ indentOnce methodBody

-- ---------------------------------------------------------------------------
-- Dense enumeration mode (design heterogeneous-batch-inference, Component 2 /
-- M3). When the *query* domain is finite, evaluating the kernel once with the
-- whole domain as the batch gives the @[V]@ probability vector, and any query is
-- a gather into it (@pythonLibBatched.dense_query@). The @[V]@ axis is the
-- ordinary batch axis: nothing inside the kernel changes, and the enumeration a
-- program does *internally* (a 'BReduce' over a 'BMap') is a separate axis
-- dense mode sits above rather than replaces.
--
-- Everything here is additive. A domain that cannot be rendered, or a method
-- whose signature does not fit, yields no dense methods -- never a refusal,
-- since that would cost the program its ordinary batched eligibility for the
-- sake of an optional extra entry point.

-- | The class-level @DOMAIN@ constant, or @[]@ when there is no renderable
-- finite domain, or when the domain is larger than 'denseDomainCap'.
denseDomainLines :: Maybe (GenericMultiValue IRExpr) -> [String]
-- Deduplicated: a DiscreteValues tag may enumerate the same value by several
-- routes (tupleDiscreteDistrib's tag lists each tuple 3x), and a repeated slot
-- would cost kernel work for a column nothing distinct reads -- and inflate V,
-- which is what dense_query's dispatch compares the batch against. 'nubOrd'
-- on the rendered literals, not 'nub', so a domain near the cap costs
-- O(V log V) rather than O(V^2).
denseDomainLines dom = case nubOrd <$> (dom >>= withinCap >>= (mapM domainVal . multiValueToValueList)) of
  Just vals@(_:_) ->
    [ "# Dense enumeration domain (design heterogeneous-batch-inference, M3): the"
    , "# " ++ show (length vals) ++ " value(s) a query against this function can take."
    , "DOMAIN = [" ++ intercalate ", " vals ++ "]" ]
  _ -> []
  where
    -- Sized from the symbolic 'MultiValue' before anything is listed: the
    -- listing is the cross product of the slots, so a five-slot scene of
    -- 25-value objects is 25^5 values and listing it is what ran out of
    -- memory (task batched-compile-ooms-on-wide-product-scene). The count is
    -- an upper bound on V (duplicates are removed only after listing).
    withinCap mv = case multiValueCardinality mv of
      Just n | n <= denseDomainCap -> Just mv
      _ -> Nothing

-- | The largest domain a group gets a dense @DOMAIN@ constant and
-- @\<method\>_dense@/@_at@ entry points for. Over it, the group just has no
-- dense methods, which is never a refusal (see the section comment above).
-- Dense mode pays off as a @[V]@ vector a caller reuses across batches, so the
-- cap is generous, but a domain past it would be a source literal of V values
-- in the emitted class and a @[V]@ kernel batch on every dense call.
denseDomainCap :: Integer
denseDomainCap = 65536

-- | Render one domain value as the per-point Python literal @bucketed@ consumes
-- (it packs the leaves into @[B]@ tensors itself). Deliberately separate from
-- 'batchedVal', which answers a different question -- what may appear as a
-- constant *inside* a kernel body -- and must not silently gain cases here.
domainVal :: GenericValue IRExpr -> Maybe String
domainVal v | valueTooDeep v = postfixVal domainVal v
domainVal (VFloat f) = Just (pyDouble f)
domainVal (VInt i)   = Just (show i)
domainVal (VBool b)  = Just (if b then "True" else "False")
domainVal (VTuple a b) = (\x y -> "T(" ++ x ++ ", " ++ y ++ ")") <$> domainVal a <*> domainVal b
domainVal (VEither (Left v))  = (\x -> "Left("  ++ x ++ ")") <$> domainVal v
domainVal (VEither (Right v)) = (\x -> "Right(" ++ x ++ ")") <$> domainVal v
domainVal (VADT cn fs) = (\xs -> pyMangle cn ++ "(" ++ intercalate ", " xs ++ ")") <$> mapM domainVal fs
domainVal _ = Nothing

-- | A constant too deeply nested to spell inline, in postfix for the
-- runtime's @nest_build@ ('SPLL.PythonNesting.valuePostfix'), when every leaf
-- has a spelling under the given renderer.
postfixVal :: (GenericValue IRExpr -> Maybe String) -> GenericValue IRExpr -> Maybe String
postfixVal render v = do
  _ <- mapM render (valueLeaves v)
  return (valuePostfix (fromMaybe (error "postfixVal: every leaf was rendered above") . render) pyMangle v)

-- | @\<method\>_dense@ / @\<method\>_at@ for one inference method, when its
-- signature admits the domain as a batch: the parameters must be exactly the
-- query value, optionally followed by topK's accumulated probability and
-- cutoff (which are shared across the batch and broadcast). A method taking a
-- further per-point argument -- a neural symbol -- is excluded: its dense result would be
-- @[B, V]@, which amortises over nothing.
denseMethods :: SEnv -> [(String, String)] -> String -> Maybe IRFunDecl -> [String]
denseMethods _ _ _ Nothing = []
denseMethods env lut methodName (Just fd)
  | denseArgs (methodArgs env lut fd) =
      [ "def " ++ methodName ++ "_dense(self, *args):"
      ] ++ indentOnce
      [ "# The whole [V] vector: the kernel above, evaluated once with the domain"
      , "# as the batch. Deliberately not cached -- it depends on thetas/weights"
      , "# that nothing here observes changing (see pythonLibBatched)."
      , "return bucketed(self." ++ methodName ++ ", type(self).DOMAIN, *args)" ]
      ++ [ "", "def " ++ methodName ++ "_at(self, samples, *args, dense=None):" ]
      ++ indentOnce
      [ "# Query points answered by gathering into the dense vector when that is"
      , "# the cheaper axis (batch larger than the domain), else by the ordinary"
      , "# kernel. dense=True/False forces the choice."
      , "return dense_query(self." ++ methodName ++ "_dense, self." ++ methodName
        ++ ", type(self).DOMAIN, samples, args, dense)" ]
  | otherwise = []
  where
    denseArgs ["sample"] = True
    denseArgs ["sample", "acc_prob", "top_k_cutoff"] = True
    denseArgs ["sample", "top_k_cutoff"] = True
    denseArgs _ = False

-- | The parameter names 'generateMethod' will emit for a method, without
-- rendering it (or committing to its fragment check succeeding).
methodArgs :: SEnv -> [(String, String)] -> IRFunDecl -> [String]
methodArgs env lut (expr0, _) = fst (unwrapLambdas (prepBatchedBody env (irMap (replaceCalls lut) expr0)))

-- | Emit one method: rewrite cross-function call names to Python @class.method@
-- form (the same @_prob@ → @.forward@ LUT the scalar backend uses), peel the
-- query-type guard and any @isAny@ marginal branches (batched v1 excludes
-- @VAny@), check the residue lies in the tensor fragment, then render it as a
-- let-spine ending in a @return@.
generateMethod :: SEnv -> [(String, String)] -> String -> String -> IRFunDecl -> Either Refusal [String]
generateMethod env lut methodName groupNameStr (expr0, doc) = do
  let expr = irMap (replaceCalls lut) expr0
      (args, body) = unwrapLambdas (prepBatchedBody env expr)
  () <- batchedGuardBlamed env groupNameStr methodName body
  let l1 = "def " ++ methodName ++ "(self" ++ concatMap (", " ++) args ++ "):"
      docLines = map ("# " ++) (lines doc)
      ctx = Just (groupNameStr ++ "." ++ methodName)
      -- class, def, and the split kernel's def
      bodyIndent = if usesSplit body then 3 else 2
      plain = batchedBlock ctx env body
      (hoisted, block)
        | bodyIndent + blockIndent plain <= pythonMaxIndent = ([], plain)
        | otherwise = extractHoisted (batchedBlock ctx env { sHoistDeeperThan = Just hoistIndentThresholdB } body)
      -- A body with a per-structure split point runs as a local kernel under
      -- the runtime's retry wrapper ('splitStructureSelects').
      split = [ "def " ++ splitKernelName ++ "(" ++ intercalate ", " args ++ "):" ]
              ++ indentOnce block
              ++ [ "return " ++ splitRetryName ++ "(" ++ intercalate ", " (splitKernelName : args) ++ ")" ]
  return $ docLines ++ [l1] ++ indentOnce (hoisted ++ if usesSplit body then split else block)

-- ---------------------------------------------------------------------------
-- Hoisting deeply nested blocks (task python-nesting-limits-stress-test), the
-- batched counterpart of 'SPLL.CodeGenPyTorch.generateMethodBody': CPython
-- refuses a line indented 100 levels deep, and the batched emitter indents
-- once per structural @if@ arm, per ANY-test arm ('anyIfAssign', two levels)
-- and per spilled loop -- a query on a 100-wide tuple nests an ANY test per
-- component and did not load. A method is rendered as before and measured;
-- only past 'pythonMaxIndent' is it regenerated with 'sHoistDeeperThan' set,
-- so every module that loaded before is byte-identical. While hoisting, a
-- block deeper than 'hoistIndentThresholdB' becomes a closure-converted local
-- function (its free IR variables are its parameters), and the block one call,
-- @name = _hN(a, b)@ or @return _hN(a, b)@, run exactly where the block ran.
--
-- The functions must be flat, at the top of the method, since a @def@ body is
-- an indentation level of its own. This emitter threads no state but the
-- name supply, so a hoisted function's lines travel up inside the statement
-- lists, each prefixed with 'hoistMark' (outer blocks only indent them, and
-- the next hoist passes them on unchanged), and 'generateMethod' moves them
-- to the method's top ('extractHoisted').
-- ---------------------------------------------------------------------------

-- | How deep (in indentation levels) a block may be before 'hoistBlockB' cuts
-- it out while hoisting is on, as the scalar backend's threshold.
hoistIndentThresholdB :: Int
hoistIndentThresholdB = 32

-- | The prefix of a hoisted function's lines while they travel up to the
-- method's top. Never part of emitted Python.
hoistMark :: Char
hoistMark = '\1'

isHoisted :: String -> Bool
isHoisted l = take 1 (dropWhile (== ' ') l) == [hoistMark]

-- | Split a method body into its hoisted functions' lines (unmarked, at
-- their own relative indentation) and the rest.
extractHoisted :: [String] -> ([String], [String])
extractHoisted ls =
  let (hs, rest) = partition isHoisted ls
  in (map (drop 1 . dropWhile (== ' ')) hs, rest)

-- | Hoist one emitted block, the rendering of the IR @src@, into a local
-- function if hoisting is on and the block is deeper than allowed. @target@
-- is the variable the block assigns, or 'Nothing' for a block that returns.
hoistBlockB :: SEnv -> IRExpr -> Maybe String -> [String] -> Supply [String]
hoistBlockB env src target stmts = case sHoistDeeperThan env of
  Just limit | blockIndent rest > limit -> do
    n <- demandUniqueNumber
    let fn = "_h" ++ show n
        params = [ v | v <- irFreeVars src, '.' `notElem` v
                     , v `notElem` (sNullaryCtors env ++ sNullaryCalls env) ]
        call = fn ++ "(" ++ intercalate ", " params ++ ")"
        def = ("def " ++ call ++ ":") : indentOnce (rest ++ maybe [] (\t -> ["return " ++ t]) target)
    return (inner ++ map (hoistMark :) def
            ++ [maybe ("return " ++ call) (\t -> t ++ " = " ++ call) target])
  _ -> return stmts
  where (inner, rest) = partition isHoisted stmts

-- | A per-mask variant's method that 'retireUnrenderableVariants' replaced by
-- a bare refusal: it raises that refusal's own message (the same text the
-- scalar Python backend raises), keeping the parameters the dispatcher calls
-- it with. Rendered here rather than as the generic 'IRError' @poison()@,
-- whose NaN would surface through @check_result@ as an unmasked-poison
-- diagnostic that names the wrong cause.
retiredMethod :: Maybe String -> String -> IRFunDecl -> Maybe [String]
retiredMethod (Just _) methodName (expr, _)
  | (args, IRError msg) <- unwrapLambdas expr =
      Just [ "def " ++ methodName ++ "(self" ++ concatMap (", " ++) args ++ "):"
           , "    return throw(" ++ show msg ++ ")" ]
retiredMethod _ _ _ = Nothing

unwrapLambdas :: IRExpr -> ([String], IRExpr)
unwrapLambdas (IRLambda name rest) = (name : otherNames, plainTree)
  where (otherNames, plainTree) = unwrapLambdas rest
unwrapLambdas anyNode = ([], anyNode)

indentOnce :: [String] -> [String]
indentOnce = map ("    " ++)


-- ---------------------------------------------------------------------------
-- Generate (milestone M4, extended by task neural-generate-parity):
-- rand()/randn() take a batch shape, and a random `if` becomes a select over
-- per-element draws -- both arms of a select are drawn independently for the
-- whole batch and combined by the same mask machinery prob/integ already use,
-- which is exactly as correct here: each element ends up with one arm's
-- *fresh, independent* draw, so the result is the same mixture distribution
-- as the scalar generate, just with (harmless) extra randomness drawn for the
-- untaken arm.
--
-- A neural read-logits network's own generate body ('SPLL.AutoNeural.makeGenRec') draws
-- from its output distribution: an inverse-CDF categorical draw for a
-- discrete/categorical leaf ('BCategoricalIndex' over one 'IRSample'
-- 'IRUniform', lowered to one cumsum by 'categorical_index' -- it was a chain of
-- nested 'IRIf's, one per value, until task neural-categorical-sampler-nests-v-deep)
-- and a Gaussian reparameterisation
-- (@mu + sample*sigma@, 'IRSample' 'IRNormal') for a continuous leaf, composed
-- over @IRConstruct TgTuple@ for tuples. Every node 'makeGenRec' emits is in
-- the tensor fragment ('emittable' below), so removing the blanket
-- @isNeuralReadLogitsGroup@ exclusion this milestone had was sufficient. What
-- remains excluded -- 'EitherPlan' (@IRConstruct TgLeft@/@TgRight@
-- construction has no tensor representation) and 'ADTPlan' (ADTs are refused
-- for the whole batched compile already, see 'generateFunctionsBatched') --
-- is refused by the same
-- 'batchedGuard' forward/integrate already goes through, which is no loss:
-- a read-logits network with an Either/ADT-shaped output already fails to batch-compile at
-- all, since its *probability* reader ('SPLL.AutoNeural.makeProb') hits the
-- same excluded constructs.
-- ---------------------------------------------------------------------------

-- | The batch-size parameter threaded through every generate method and every
-- cross-function generate call. Reserved-looking (matches the compiler's own
-- "_r0"/"_t0"/"cse_0" internal-name convention) so it can never collide with a
-- user-chosen SPLL parameter name (e.g. a helper function genuinely
-- parameterised as @dist n = ...@).
batchNVar :: String
batchNVar = "_batchN"

-- | Render one group's generate method as a real batched @def generate@, or
-- refuse the whole compile ('Left') if it is not eligible.
--
-- Two shapes are excluded, each with its own diagnostic:
--
--   1. Recursive generate (a cycle in the generate-only call graph,
--      'hasGenCycle') whose recursion sits under a value-dependent branch
--      'splitGenRecursion' could not split: both-arm-eager select semantics
--      would recurse forever at *runtime*. A split one recurses per element
--      as deep as the scalar generate does (task
--      batched-value-dependent-recursion); a recursion that builds a list is
--      stubbed instead ('heterogeneousGenStub').
--   2. Any other construct outside the tensor fragment ('batchedGuard', same
--      as forward/integrate): lists, ADTs, Either dispatch (including a
--      neural read-logits network's own 'EitherPlan'/'ADTPlan' output shape -- see the
--      header comment above), etc.
renderGen :: SEnv -> [(String, String)] -> [(String, Int)] -> [(String, IRExpr)] -> String -> IRFunDecl -> Either Refusal [String]
renderGen env0 lut genArities genRaw groupNameStr (expr0, doc)
  | recursive, producesStructure env (lookup rawName genRaw) = Right (heterogeneousGenStub groupNameStr)
  | otherwise =
      let expr = irMap (attachBatchCall genArities . replaceCalls lut) expr0
          (args, body) = unwrapLambdas (prepGenBody env expr)
      in case pickOffender (recOffenders scc env Nothing body) of
           Just (_, why) -> Left $ unblamed $ "batched mode: " ++ groupNameStr ++ "'s generate "
             ++ why ++ ". A recursive generate is admitted when every value-dependent "
             ++ "branch guarding its recursion can be split (each half of the batch "
             ++ "runs only the arm it takes; see 'splitGenRecursion')."
           Nothing -> case batchedGuardBlamed env groupNameStr "generate" body of
             -- Drawing a *structurally heterogeneous* sample -- a value-dependent
             -- branch between two shapes -- is the same Component 4 situation as
             -- the recursive list case above: the shapes are the output, so there
             -- is nothing to bucket on. Stub it rather than refusing the whole
             -- program, whose inference over such samples buckets fine. A refusal
             -- blamed on a collapsed enum is passed up instead: with that ADT
             -- keyed back into the signature the body may emit for real, which
             -- beats a stub.
             Left r | null (refusalBlame r), structureBranch env body -> Right (heterogeneousGenStub groupNameStr)
                    | otherwise -> Left r
             Right () ->
               let l1 = "def generate(self" ++ concatMap (", " ++) (args ++ [batchNVar]) ++ "):"
                   docLines = map ("# " ++) (lines doc)
               in Right (docLines ++ [l1] ++ indentOnce (batchedBlock (Just (groupNameStr ++ ".generate")) env body))
  where
    rawName   = groupNameStr ++ "_gen"
    recursive = hasGenCycle genRaw rawName
    -- The generate methods this one's recursion runs through, by raw and by
    -- emitted (@group.generate@) name: the calls 'splitGenRecursion' splits
    -- the batch above, and 'recOffenders' judges.
    scc = sccIn lut genRaw rawName
    env = env0 { sRecCallees = scc }

-- | A generate that draws a /structurally heterogeneous/ sample -- a recursion
-- that builds a structure (a list, an Either arm or an ADT constructor), or a
-- value-dependent branch between two shapes -- is the
-- one case where the batch's shapes are the *output* rather than an input to
-- partition on, so there is no bucket to run it in. That is design
-- heterogeneous-batch-inference's Component 4 (per-element dynamic iteration),
-- explicitly deferred there pending a driving program.
--
-- This is the single, narrow exception to the hard-refusal rule task
-- neural-generate-parity established (see 'generateFunctionsBatched'): without
-- it, admitting list-valued *inference* (M1) would buy nothing, because every
-- list-valued corpus program also has a generate function, and a whole-program
-- refusal on it would keep the program out of batched mode entirely. It is
-- scoped by construction to a recursion that constructs a structure, so
-- @twiceApplication@ (the accepted cost of the hard rule) is unaffected.
heterogeneousGenStub :: String -> [String]
heterogeneousGenStub groupNameStr =
  [ "# Batched generate for " ++ groupNameStr ++ " is not available: it draws a"
  , "# structurally heterogeneous sample (its shape is decided per element), which"
  , "# is design heterogeneous-batch-inference Component 4. Inference *over* such"
  , "# samples batches fine -- the bucketing wrapper partitions by shape -- but"
  , "# drawing them cannot, because the shapes are the output."
  , "def generate(self, *args, **kwargs):"
  , "    raise NotImplementedError(\"batched generate: " ++ groupNameStr
      ++ " draws a structurally heterogeneous sample \""
  , "                              \"(list length / constructor tag decided per element); that is design "
      ++ "heterogeneous-batch-inference Component 4 (per-element dynamic iteration).\")"
  ]

-- | Does this body contain a /value-dependent/ branch whose arms have different
-- structure -- the shape the dichotomy guard refuses? In a generate body that
-- means the drawn sample's structure is itself random.
structureBranch :: SEnv -> IRExpr -> Bool
structureBranch env e = here e || any (structureBranch env) (getIRSubExprs e)
  where here (IRSelect _ t f) = listValued env t || listValued env f
        here (IRIf c t f)     = not (structural env c)
                             && (listValued env t || listValued env f)
        here _                = False

-- | Does this generate body construct a structure -- a list, an @Either@ arm
-- or an ADT constructor? A recursion that does draws a sample whose shape is
-- decided per element, which neither bucketing nor 'splitGenRecursion' can
-- return as one batch ('heterogeneousGenStub').
producesStructure :: SEnv -> Maybe IRExpr -> Bool
producesStructure _   Nothing  = False
producesStructure env (Just e) = go e
  where go x = case x of
          IRConstruct TgCons _  -> True
          IRConstruct TgLeft _  -> True
          IRConstruct TgRight _ -> True
          IRConst (VList _)     -> True
          IRConst (VEither _)   -> True
          IRConst (VADT _ _)    -> True
          IRVar n | n `elem` sCtors env -> True
          _                     -> any go (getIRSubExprs x)

-- | Is there a cycle reachable from @root@ in the call graph restricted to
-- generate methods (@_gen@-suffixed names only, mirroring 'checkCallGraph's
-- restriction to its own method universe)? Same grey/black DFS shape as
-- 'checkCallGraph's 'walk' (a black memo of nodes already proven acyclic, so a
-- diamond-shaped call graph -- shared helpers called from several branches --
-- is not re-explored once per incoming path), specialised to a single root and
-- a plain 'Bool' rather than threading an 'Either' diagnostic.
hasGenCycle :: [(String, IRExpr)] -> String -> Bool
hasGenCycle genMethods root = fst (walk [] [] root)
  where
    callees = graphCallees genMethods
    walk grey black n
      | n `elem` grey  = (True, black)
      | n `elem` black = (False, black)
      | otherwise      = let (cyclic, black') = walkAny (n : grey) black (callees n)
                          in (cyclic, n : black')
    walkAny _    black []     = (False, black)
    walkAny grey black (c:cs) =
      let (cyclic, black') = walk grey black c
      in if cyclic then (True, black') else walkAny grey black' cs

-- | Call-graph edges for a DFS restricted to a given method universe: every
-- 'IRVar' name referenced by @n@'s body that is itself a member of the
-- universe. Shared by 'checkCallGraph' (prob/integ) and 'hasGenCycle'
-- (generate) -- the two graphs differ only in which methods populate
-- @methods@, not in how an edge is read off a body.
graphCallees :: [(String, IRExpr)] -> String -> [String]
graphCallees methods name =
  maybe [] (filter (`elem` map fst methods) . allVarNames) (lookup name methods)

-- | Thread the batch-size parameter through one cross-function generate call:
-- a bare nullary reference (@IRVar name@, the compiler's convention for
-- calling a zero-argument function) becomes @name(_batchN)@, and a *complete*
-- application (all of the callee's declared arguments already supplied, per
-- @arities@) gets one more argument appended, e.g. @dist(0.3)@ becomes
-- @dist(0.3, _batchN)@. Both shapes reduce to the same check via
-- 'collectApplyChain' (a bare 'IRVar' collects zero args), matched by exact
-- arity. Applied bottom-up (fused into the same 'irMap' pass as
-- 'replaceCalls', so cross-function names are already renamed at each node),
-- so an inner complete call is rewritten before an outer node (which might
-- itself be a different complete call) is examined.
attachBatchCall :: [(String, Int)] -> IRExpr -> IRExpr
attachBatchCall arities e
  | (IRVar name, callArgs) <- collectApplyChain e
  , Just ar <- lookup name arities
  , length callArgs == ar
  = IRApply e (IRVar batchNVar)
attachBatchCall _ e = e

-- ---------------------------------------------------------------------------
-- Body preparation: strip the constructs batched v1 does not represent.
-- ---------------------------------------------------------------------------

-- | Normalise a prob/integ body for batched emission, under the outer parameter
-- lambdas:
--
--   1. strip the root query-type guard (@IRConformsTo@ 'IRIf') — its @isinstance@
--      check is meaningless on a tensor, and the fragment guard supplants it at
--      compile time;
--   2. constant-fold trivially-decidable selects/ifs;
--   3. push selects through tuple construction so every 'IRSelect' arm is a
--      scalar tensor (a @torch.where@ cannot select whole Python @T@ objects).
--   4. hoist structural (shape-directed) 'IRIf's out of expression positions,
--      so each becomes a real Python @if@ statement (design
--      heterogeneous-batch-inference, Component 1) — an @isAny@ check is one
--      of these (Component 3/M4: ANY-ness is itself a structural marker, so
--      whether a given slot is a wildcard is bucket-uniform, just like a list
--      length or constructor tag).
--
-- A prob/integ body additionally gets its value-dependent structure selects
-- split ('splitStructureSelects'), between steps 2 and 3; a generate body
-- ('prepGenBody') does not, since its conditions draw randomness. It gets
-- 'splitGenRecursion' there instead, which branches a recursive generator's
-- batch once per guarding condition without re-running anything.
prepBatchedBody :: SEnv -> IRExpr -> IRExpr
prepBatchedBody = prepBody True

-- | 'prepBatchedBody' for a generate body: no per-structure split.
prepGenBody :: SEnv -> IRExpr -> IRExpr
prepGenBody = prepBody False

prepBody :: Bool -> SEnv -> IRExpr -> IRExpr
prepBody split env = go []
  where
    go ps (IRLambda n b) = IRLambda n (go (n : ps) b)
    go ps e =
      hoistStructural env (distributeSelects env (splitIf ps (foldConst (demoteStructuralSelects env (stripRootGuard e)))))
    splitIf ps | split     = splitPartialBranches env ps . splitStructureSelects env
               | otherwise = splitGenRecursion env ps

-- | Turn back into an 'IRIf' every 'IRSelect' whose condition is 'structural'.
--
-- 'SPLL.IRSelectPass' retags a conditional by syntax alone (its tensor
-- fragment), so it cannot see that a condition is shape-directed when the
-- shape probe is one 'structural' recognises but the fragment admits: the
-- emptiness test @sample == []@, a constructor-test predicate, or a name
-- 'let'-bound to either. A select over such a condition is lowered to an eager
-- @torch.where@, and so is every select over a name bound to it, so the arm
-- the probe exists to rule out runs on the bucket it rules out. The draw
-- binding of a list element compiles its witness guard to exactly this
-- (@let cse_0 = sample == [] in let cse_1 = select (not cse_0) True False in
-- ... select cse_1 (... head sample ...) 0.0@), and the eager arm read the
-- head of the empty tail (task
-- batched-draw-bound-list-element-reads-empty-tail).
--
-- Bottom-up within a condition, so a select nested in it is demoted before
-- the condition is judged; 'let' scopes are threaded, so a name bound to a
-- demoted (now structural) value makes the selects it guards structural too.
demoteStructuralSelects :: SEnv -> IRExpr -> IRExpr
demoteStructuralSelects env e = case e of
  IRLambda n b  -> IRLambda n (demoteStructuralSelects env b)
  IRLetIn n v b ->
    let v' = demoteStructuralSelects env v
    in IRLetIn n v' (demoteStructuralSelects (bindS env n v') b)
  IRBuiltin BMap [IRLambda n b, t] ->
    IRBuiltin BMap [ IRLambda n (demoteStructuralSelects (bindMap env n t) b)
                   , demoteStructuralSelects env t ]
  IRSelect c t f
    | let c' = demoteStructuralSelects env c
    , structural env c' ->
        IRIf c' (demoteStructuralSelects env t) (demoteStructuralSelects env f)
  _ -> irDescend (demoteStructuralSelects env) e

-- ---------------------------------------------------------------------------
-- Per-structure split at a select (task batched-value-dependent-structure-
-- select; design heterogeneous-batch-inference, "Bucketing strategies").
--
-- Shape-signature bucketing makes every /input/-structure test bucket-uniform.
-- A value-dependent select whose arms are different structures -- isLeft's
-- inverse @if sample then Left ANY else Right ANY@, or @if u < 0.4 then left u
-- else right 1.0@ -- chooses a structure from a per-element value, which no
-- input signature fixes. The second strategy splits the batch at the select
-- instead: the condition is bound through 'splitUniformName', which answers a
-- plain Python bool when the condition agrees across the call and otherwise
-- raises; the method body runs under 'splitRetryName', which catches that,
-- splits its arguments by the condition's value and re-runs the body on each
-- half, scattering the two results back into input order. Inside a half the
-- condition is uniform, so the select is a structural Python @if@ and only the
-- legal arm runs.
--
-- Re-running the prefix of the body on each half is exact because a prob/integ
-- body is a pure function of its arguments; a generate body is not (it would
-- redraw the condition), and is never split ('prepGenBody'). Termination:
-- a split happens only on a mixed condition, so both halves are non-empty and
-- strictly smaller than the call that split.
-- ---------------------------------------------------------------------------

-- | The runtime function a split condition is bound through
-- (@pythonLibBatched.split_uniform@), and the method-level retry wrapper
-- (@pythonLibBatched.split_retry@).
splitUniformName, splitRetryName :: String
splitUniformName = "split_uniform"
splitRetryName   = "split_retry"

-- | The local name of a split method's kernel ('generateMethod').
splitKernelName :: String
splitKernelName = "_split_kernel"

-- | Does the batched backend split any prob/integ body of this environment
-- at a structure select? The impact census ('CertifiedCensus') keys on it:
-- the split is runtime code no IR construct names.
--
-- Judged uncollapsed: collapse only ever leaves a split-eligible select
-- unsplit (its blamed condition), and the uncollapsed retry makes that
-- condition structural, so neither emits a split there.
usesStructureSplit :: IREnv -> Bool
usesStructureSplit = anyInferenceBody (\senv body -> usesSplit (prepBatchedBody senv body))

-- | Does the batched backend split any prob/integ body of this environment
-- at a branch with a partial arm ('splitPartialBranches')? The impact census
-- ('CertifiedCensus') keys on it, like 'usesStructureSplit': the IR carries an
-- 'IRIf' there, and the module runs its arms as closures on halves of the
-- batch (@split_branch@), which no IR construct names.
usesPartialSplit :: IREnv -> Bool
usesPartialSplit = anyInferenceBody (\senv body -> splitBranchName `elem` allVarNames (prepBatchedBody senv body))

-- | Does the batched backend demote any select of a prob/integ body of this
-- environment back to a structural @if@ ('demoteStructuralSelects')? The
-- impact census ('CertifiedCensus') keys on it, like 'usesStructureSplit':
-- the IR carries an 'IRSelect' there, which the fuzz arms certify as an eager
-- @torch.where@, while the module emits a Python @if@ the arms never compared
-- (task batched-draw-bound-list-element-reads-empty-tail).
usesSelectDemotion :: IREnv -> Bool
usesSelectDemotion = anyInferenceBody (\senv body -> demoteStructuralSelects senv body /= body)

-- | Does a prob/integ path of this environment call a pure callee
-- ('pureCallees': a helper's @normal_params@, or a recursive deterministic
-- helper's forward evaluator)? The impact census ('CertifiedCensus') keys on
-- it: the fuzz arms compare prob/integ bodies only, so a method body reached
-- from one is code they never certified.
usesPureCallees :: IREnv -> Bool
usesPureCallees env0 = not (null pureNames)
  where BatchedProgram _ _ pureNames _ = batchedProgram env0

-- | Does a predicate hold of any prob/integ body of this environment, or of a
-- pure callee one reaches ('pureCallees'), as the batched backend names it?
anyInferenceBody :: (SEnv -> IRExpr -> Bool) -> IREnv -> Bool
anyInferenceBody p env0 =
  or [ p (enterMethod n senv) body | (n, body) <- methods, isEmittedMethod n || n `elem` pureNames ]
  where
    BatchedProgram (IREnv _ adts _) _ pureNames methods = batchedProgram env0
    senv = withPartialCalls [] methods (adtEnv adts) { sMethodSCCs = methodSCCs [] pureNames methods }

-- | A program as the batched backend sees it: identifiers mangled, per-mask
-- variants that cannot render retired, deterministic generators inlined or
-- turned into forward evaluators ('inlineDetGenCalls'), and the pure callees
-- its prob/integ paths reach ('pureCallees'), over the whole method universe
-- ('programMethods').
--
-- Fields: the environment, the reached forward evaluators by group name, the
-- reached pure callees by raw name, and every method by raw name.
data BatchedProgram = BatchedProgram IREnv [(String, IRFunDecl)] [String] [(String, IRExpr)]

batchedProgram :: IREnv -> BatchedProgram
batchedProgram env0 = BatchedProgram env evals pureNames (programMethods funcs evals)
  where
    (env@(IREnv funcs _ _), allEvals) =
      inlineDetGenCalls (mangleUserIdentifiers pyMangle (renameADTIdentifiers pyMangle (retireUnrenderableVariants "batched Python" env0)))
    pureNames  = pureCallees funcs allEvals
    evals = [ e | e@(n, _) <- allEvals, (n ++ evalSuffix) `elem` pureNames ]

-- | Does this prepared body contain a split point?
usesSplit :: IRExpr -> Bool
usesSplit body = splitUniformName `elem` allVarNames body

-- | Rewrite every value-dependent select whose arms differ in structure (the
-- dichotomy guard's 'structureSelect') into a structural 'IRIf' over a
-- split-bound condition: @select c t f@ becomes
-- @let _spN = split_uniform(c) in if _spN then t else f@.
--
-- Three shapes are left alone, so the guard still refuses them:
--
--   * a condition that draws randomness (only a generate body could; this pass
--     never runs on one, the check is a backstop);
--   * a condition reading a collapsed enumeration's constructor test
--     ('enumBlame'): the guard's blame on it makes 'generateFunctionsBatched'
--     retry with that ADT uncollapsed, which makes the test bucket-uniform
--     without any split;
--   * a select inside a 'BMap' body, which renders as a comprehension
--     element with no statement position for the split's binding.
splitStructureSelects :: SEnv -> IRExpr -> IRExpr
splitStructureSelects env0 e0 = evalState (go env0 e0) (0 :: Int)
  where
    go env e = case e of
      IRLambda n b  -> IRLambda n <$> go env b
      IRLetIn n v b -> IRLetIn n <$> go env v <*> go (bindS env n v) b
      IRBuiltin BMap [l@(IRLambda _ _), t] -> (\t' -> IRBuiltin BMap [l, t']) <$> go env t
      IRSelect c t f -> sel env c t f (IRSelect c t f)
      IRIf c t f | not (structural env c) -> sel env c t f (IRIf c t f)
      _ -> irDescendM (go env) e
    sel env c t f orig
      | listValued env t || listValued env f
          || undescendingRecCall env t || undescendingRecCall env f
      , null (enumBlame env c)
      , batchPure env c = do
          c' <- go env c
          t' <- go env t
          f' <- go env f
          k  <- get
          put (k + 1)
          let n = "_sp" ++ show k
          return (IRLetIn n (IRApply (IRVar splitUniformName) c') (IRIf (IRVar n) t' f'))
      | otherwise = irDescendM (go env) orig

-- | The runtime function a recursive generator's guarding branch is emitted
-- through (@pythonLibBatched.gen_branch@, 'splitGenRecursion').
genBranchName :: String
genBranchName = "gen_branch"

-- | Split a generate body's batch at every value-dependent branch guarding a
-- call into its own recursive component ('sRecCallees') -- the generate twin
-- of 'splitStructureSelects', for a recursion whose depth each element
-- decides for itself (task batched-value-dependent-recursion). An eager
-- @torch.where@ would run the recursive arm for every element, so the
-- recursion would never stop; split, each element runs only the arm it takes,
-- so it recurses exactly as deep as its scalar generate would.
--
-- A generate body may not be re-run the way 'split_retry' re-runs a
-- prob/integ kernel: its condition is a fresh draw. So the condition is
-- evaluated once and let-bound, and the two arms become closures that
-- 'genBranchName' runs on the two halves of the batch:
--
-- > select c t f
-- >   ==>  let _gmN = c in gen_branch(_gmN, _batchN, \_batchN v.. -> t, \_batchN v.. -> f, v..)
--
-- where @v..@ are the arms' free local variables (parameters and enclosing
-- @let@s, each a @[_batchN]@ tensor or a batch-shared value). The runtime
-- slices each to its half, and the arm's own @_batchN@ is the half's size, so
-- the draws inside it are drawn for that half only. A condition that agrees
-- across the batch (a Python bool, @dice@'s @x == 1.0@) runs one arm and slices
-- nothing.
splitGenRecursion :: SEnv -> [String] -> IRExpr -> IRExpr
splitGenRecursion env0 params e0 = evalState (go env0 params e0) (0 :: Int)
  where
    go env locals e = case e of
      IRLambda n b  -> IRLambda n <$> go env (n : locals) b
      IRLetIn n v b -> IRLetIn n <$> go env locals v <*> go (bindS env n v) (n : locals) b
      IRSelect c t f -> branch env locals c t f e
      IRIf c t f | not (structural env c) -> branch env locals c t f e
      _ -> irDescendM (go env locals) e
    branch env locals c t f orig
      | undescendingRecCall env t || undescendingRecCall env f
          || partialArm env t || partialArm env f = do
          c' <- go env locals c
          t' <- go env locals t
          f' <- go env locals f
          k  <- get
          put (k + 1)
          let m    = "_gm" ++ show k
              free = [ v | v <- irFreeVars (IRConstruct TgTuple [t', f'])
                         , v `elem` locals, v /= batchNVar ]
              arm a = foldr IRLambda a (batchNVar : free)
          return (IRLetIn m c' (foldl IRApply (IRVar genBranchName)
                    ([IRVar m, IRVar batchNVar, arm t', arm f'] ++ map IRVar free)))
      | otherwise = irDescendM (go env locals) orig

-- | The runtime function a prob/integ body's partial branch is emitted
-- through (@pythonLibBatched.split_branch@, 'splitPartialBranches').
splitBranchName :: String
splitBranchName = "split_branch"

-- | Split a prob/integ body's batch at every value-dependent branch with a
-- /partial/ arm ('partialArm'): one that raises outside its domain, which an
-- eager @torch.where@ would evaluate on the elements that do not take it,
-- where the interpreter and both scalar backends never evaluate it (task
-- batched-conditional-evaluates-a-partial-arm). @if k == 0 then head xs else
-- nth (k - 1) (tail xs)@ is the shape every list index has: eagerly, the
-- recursion runs past the end of the list and its @head@ raises.
--
-- The condition is evaluated once, and the arms become closures that
-- 'splitBranchName' runs on the half of the batch that takes each, scattering
-- the two results back -- 'splitGenRecursion's mechanism, which unlike
-- 'splitStructureSelects' re-runs nothing, so a branch costs the same arm
-- work the eager select did:
--
-- > if c then t else f
-- >   ==>  split_branch(c, \_batchN v.. -> t, \_batchN v.. -> f, v..)
--
-- @v..@ are the arms' free local variables, each sliced to the half; the
-- leading parameter is a placeholder (an IR lambda cannot be nullary) the
-- runtime passes @None@ for. A condition that agrees across the call -- a
-- Python bool, or a mask that is all one way -- runs the one arm it takes on
-- the whole batch and slices nothing.
--
-- Runs after 'splitStructureSelects', so it only sees what that pass left:
-- an arm choosing a structure is never split here (its dichotomy refusal, and
-- the enum blame that retries it uncollapsed, stand). 'IRSelect' is left
-- alone: the select pass only builds one over the tensor fragment, which has
-- no partial node, and the IR contract forbids a partial select arm
-- ('SPLL.IRTypeCheck.inferExpr'). A branch inside a 'BMap' body is left
-- alone too, as in 'splitStructureSelects'.
splitPartialBranches :: SEnv -> [String] -> IRExpr -> IRExpr
splitPartialBranches env0 params e0 = evalState (go env0 params e0) (0 :: Int)
  where
    go env locals e = case e of
      IRLambda n b  -> IRLambda n <$> go env (n : locals) b
      IRLetIn n v b -> IRLetIn n <$> go env locals v <*> go (bindS env n v) (n : locals) b
      IRBuiltin BMap [l@(IRLambda _ _), t] -> (\t' -> IRBuiltin BMap [l, t']) <$> go env locals t
      IRIf c t f
        | not (structural env c)
        , partialArm env t || partialArm env f
        , not (listValued env t || listValued env f)
        , batchPure env c -> do
            c' <- go env locals c
            t' <- go env locals t
            f' <- go env locals f
            let free = [ v | v <- irFreeVars (IRConstruct TgTuple [t', f']), v `elem` locals ]
                arm a = foldr IRLambda a (batchNVar : free)
            return (foldl IRApply (IRVar splitBranchName) ([c', arm t', arm f'] ++ map IRVar free))
      _ -> irDescendM (go env locals) e

-- | Does evaluating this expression risk raising outside its domain? A list
-- head or tail (an empty list), an @Either@ payload (the other arm), a field
-- of a multi-constructor ADT ('sAccessors'), or a call to a method that holds
-- one ('sPartialCalls'). Within a bucket the structure is uniform, but whether
-- such a node raises can still depend on which elements reach it, through a
-- recursion whose depth each element decides (@nth k xs@). An index at a
-- runtime key is not partial here: @nn_gather@ and @tensor_index@ clamp it,
-- for exactly this reason.
--
-- Conservative: a partial node under a guard of its own inside the arm still
-- counts. Over-approximating costs only a split where the eager select was
-- safe, never a wrong answer.
partialArm :: SEnv -> IRExpr -> Bool
partialArm env e = here || any (partialArm env) (getIRSubExprs e)
  where
    here = case e of
      IRDestruct ac _ -> ac `elem` [AcHead, AcTail, AcFromLeft, AcFromRight]
      IRVar n -> n `elem` sAccessors env || n `elem` sPartialCalls env
      _ -> False

-- | Record in 'sPartialCalls' the methods that may raise outside their domain
-- ('partialArm' on the body, to a fixpoint over the call graph), by raw name
-- and by their @lut@ rename.
withPartialCalls :: [(String, String)] -> [(String, IRExpr)] -> SEnv -> SEnv
withPartialCalls lut methods env = env { sPartialCalls = names ++ [ r | Just r <- map (`lookup` lut) names ] }
  where
    names = fixpoint []
    fixpoint known =
      let env' = env { sPartialCalls = known }
          known' = [ m | (m, b) <- methods, m `elem` known || partialArm env' b ]
      in if length known' == length known then known else fixpoint known'

-- | Strip a root query-type guard @if (sample conforms) then body else error@,
-- taking the conforming arm. Leaves a guard-less body untouched.
stripRootGuard :: IRExpr -> IRExpr
stripRootGuard (IRIf (IRConformsTo _ _) body _) = body
stripRootGuard e = e

-- | Constant-fold selects/ifs whose guard is already a literal: a literal-mask
-- select picks an arm; equal arms collapse. Bottom-up so inner folds expose
-- outer ones.
foldConst :: IRExpr -> IRExpr
foldConst = irMap f
  where
    f (IRSelect (IRConst (VBool True))  t _) = t
    f (IRSelect (IRConst (VBool False)) _ e) = e
    f (IRIf     (IRConst (VBool True))  t _) = t
    f (IRIf     (IRConst (VBool False)) _ e) = e
    f e = e

-- | Push a /tuple-valued/ select into per-component selects, so @torch.where@
-- only ever selects scalar tensors:
-- @select c (T a b) (T x y)  ->  T (select c a x) (select c b y)@.
--
-- An arm is tuple-valued when, after peeling its @let@-spine, it is an
-- @IRConstruct TgTuple@ (the whole-result guard @select c (let … in T p (T d
-- i)) (T 0 …)@ is exactly this shape). Projection is pushed through the
-- let-spine ('projTuple'), so each component select carries the bindings it
-- needs; the optimizer's own field-splitting already duplicates such spines,
-- so this only mirrors that.
--
-- A *structural* 'IRIf' is deliberately excluded: 'hoistStructural' (below)
-- turns it into a real Python @if@/@else@, which assigns a whole tuple object
-- directly and has none of @torch.where@'s per-leaf restriction, so pushing it
-- through here would only duplicate the arms' whole subtree for nothing. That
-- duplication is not just wasted work: an arm that is itself (or contains) a
-- recursive call under an ANY guard (design heterogeneous-batch-inference,
-- Component 3/M4) gets re-invoked once per tuple leaf every distribution
-- pushes through, and since the arm recurses, each level's fan-out multiplies
-- the next level's — a recursive list program's compile-time-fine, four-leaf
-- 'PResult' duplication (already the accepted 'anySafe' cost, see
-- @docs/semiring-presult-internals.md@) turns into runtime-exponential blowup
-- in the recursion depth. distributeSelects therefore needs 'SEnv' -- the same
-- structural-name tracking 'hoistStructural' uses -- purely to make this one
-- exclusion, since a value-dependent 'IRIf' still needs the same treatment an
-- 'IRSelect' does.
distributeSelects :: SEnv -> IRExpr -> IRExpr
distributeSelects env0 e0 = evalState (go env0 e0) (0 :: Int)
  where
    go env (IRLambda n b)  = IRLambda n <$> go env b
    go env (IRLetIn n v b) = IRLetIn n <$> go env v <*> go (bindS env n v) b
    go env (IRBuiltin BMap [IRLambda n b, t]) =
      (\b' t' -> IRBuiltin BMap [IRLambda n b', t']) <$> go (bindMap env n t) b <*> go env t
    go env (IRSelect c t f) | tupleValued t || tupleValued f = split env IRSelect c t f
    go env (IRIf c t f) | not (structural env c), tupleValued t || tupleValued f =
      split env IRIf c t f
    go env e = irDescendM (go env) e

    -- Splitting copies the condition into both component selects, and an
    -- arm's let-spine (or a non-literal tuple arm) into both projections. That
    -- is only a duplicated computation while what is copied is pure; a copied
    -- random draw is a second, independent draw, so the two components of one
    -- sampled tuple would disagree (task
    -- batched-generate-destructured-draw-double-sample: @draw (a, b) = if
    -- Uniform < 0.5 then (True, True) else (False, False)@ drew the coin once
    -- per component). An impure condition or arm is therefore bound once,
    -- above the split, and the copies read the binding. Hoisting an arm's
    -- bindings above the select is sound here because both arms of a value
    -- select are evaluated anyway (@torch.where@ is eager); its binders are
    -- renamed fresh so the sibling arm cannot capture them. A pure condition
    -- is copied exactly as before, so prob/integ bodies emit unchanged.
    --
    -- What remains of the arms' let-spines is pure, and is then hoisted above
    -- the select too when that captures nothing ('hoistArmSpines'), so the
    -- spines are not copied into every component select: copying them made
    -- a chain of nested tuple-valued selects emit 4^N code (task
    -- batched-codegen-exponential-in-nested-enum-ifs).
    --
    -- An arm that is not itself a tuple (under its spine) but holds one, such
    -- as a further select of two tuples, is distributed first. Projecting a
    -- component out of it would otherwise copy the whole arm into every
    -- component select, and that arm's own selects with it. A block closed by
    -- two nested guards, @if live then (if kept then block else pruned) else
    -- impossible@ ('SPLL.Semiring.closeResultWith' under topK), is that shape
    -- at every level of a nested if, and emitted 4^N code (docs-repo task
    -- slow-tier-memory-regression-2026-12-05-dispatch). Distributed, the arm
    -- is a spine over a tuple, which the spine hoisting below handles.
    split env mk c t0 f0 = do
      t <- if tupleValued t0 then return t0 else go env t0
      f <- if tupleValued f0 then return f0 else go env f0
      (bc, c') <- shareExpr c
      (bt, t1) <- shareArm t
      (bf, f1) <- shareArm f
      let (bs, t', f') = fromMaybe ([], t1, f1) (hoistArmSpines c' t1 f1)
          parts = IRConstruct TgTuple
            [ mk c' (projTuple True t')  (projTuple True f')
            , mk c' (projTuple False t') (projTuple False f') ]
      go env (foldr (uncurry IRLetIn) parts (bc ++ bt ++ bf ++ bs))

    fresh = do
      k <- get
      put (k + 1)
      return ("_ds" ++ show k)

    shareExpr e
      | atomicIR e || batchPure env0 e = return ([], e)
      | otherwise = do
          n <- fresh
          return ([(n, e)], IRVar n)

    shareArm a
      | batchPure env0 a = return ([], a)
      | otherwise = hoist a
    hoist (IRLetIn n v b) = do
      n' <- fresh
      (bs, b') <- hoist (renameFree n n' b)
      return ((n', v) : bs, b')
    hoist a@(IRConstruct TgTuple _) = return ([], a)
    hoist a = shareExpr a

    atomicIR (IRVar _)   = True
    atomicIR (IRConst _) = True
    atomicIR _           = False

-- | Does evaluating this expression draw randomness? An 'IRSample', or a
-- reference to a generator: by its raw @_gen@ name ('isEffectfulVar') or by
-- the post-rename name a batched generate body calls it by ('sGenNames').
-- The batched counterpart of 'isPure', which only knows the raw names.
batchPure :: SEnv -> IRExpr -> Bool
batchPure env e = case e of
  IRSample _ -> False
  IRVar n    -> not (isEffectfulVar n) && n `notElem` sGenNames env
  _          -> all (batchPure env) (getIRSubExprs e)

-- | Lift the let-spines of a tuple-valued select's two arms above the select,
-- returning the bindings (true arm's first) and the two bare arms, when doing
-- so captures nothing: no binder of either spine may name anything in the
-- condition or in the other arm. The check is scope-blind ('allNamesIR'), so
-- it is conservative and linear; a clash returns 'Nothing'.
--
-- This is what keeps 'distributeSelects' linear in nesting depth. Projecting
-- through a spine copies the spine into every component select, and a spine
-- holding a further tuple-valued select copies /that/ one's spines again, so
-- a chain of N nested such selects (a nested if over an enumerated latent,
-- each arm a four-leaf 'PResult') emitted 4^N code (task
-- batched-codegen-exponential-in-nested-enum-ifs). Hoisting is semantics
-- preserving here because both select forms this is applied to -- an
-- 'IRSelect' and a value-dependent 'IRIf' -- are emitted as @torch.where@,
-- which evaluates both arms eagerly anyway: every binding was computed
-- before, now it is computed once instead of once per tuple leaf (which also
-- means a draw in a spine is no longer drawn independently per leaf).
hoistArmSpines :: IRExpr -> IRExpr -> IRExpr -> Maybe ([(String, IRExpr)], IRExpr, IRExpr)
hoistArmSpines c t f
  | null tB && null fB                     = Nothing
  | any (`Set.member` cN) (tB ++ fB)       = Nothing
  | any (`Set.member` allNamesIR f) tB     = Nothing
  | any (`Set.member` allNamesIR t) fB     = Nothing
  | otherwise = Just (tBinds ++ fBinds, t', f')
  where
    (tBinds, t') = peelSpine t
    (fBinds, f') = peelSpine f
    tB = map fst tBinds
    fB = map fst fBinds
    cN = allNamesIR c
    peelSpine (IRLetIn n v b) = let (bs, e) = peelSpine b in ((n, v) : bs, e)
    peelSpine e               = ([], e)

-- | Does this expression evaluate to a tuple (an @IRConstruct TgTuple@, under
-- its let-spine)?
--
-- This predicate gates whether 'distributeSelects' pushes a select through
-- the tuple's components at all -- not just accepted by 'batchedExpr's
-- unconditional catch-all further down. Missing the case leaves the select
-- undistributed, and 'torchWhere' then hands the runtime's @where_anchored@
-- two whole Python @T@ objects; it selects those leaf by leaf (task
-- batched-guarded-select-over-tuple-result), which is how an arm that only
-- /evaluates/ to a tuple (a CSE name, a hoisted @_hsN@, a call, a tuple
-- constant) is served. Splitting here keeps the leaves visible to the
-- emitted code, so a literal tuple arm still goes this way. Found via the design
-- ir-reengineering S1e landing: 'packResult' (Semiring.hs) switching to
-- 'IRConstruct TgTuple' made this the shape of every probability-mode
-- function's own result tuple, which is exactly what a whole-result
-- 'IRSelect' guard selects between.
tupleValued :: IRExpr -> Bool
tupleValued (IRLetIn _ _ b)         = tupleValued b
tupleValued (IRConstruct TgTuple _) = True
tupleValued _                       = False

-- | Project the first (@fst=True@) or second component out of a tuple-valued
-- expression, pushing the projection through the let-spine so bindings stay
-- in scope. Falls back to 'IRDestruct AcFst'/'AcSnd' for a non-literal tuple
-- -- a generic runtime projection, not a shape-specific rebuild.
projTuple :: Bool -> IRExpr -> IRExpr
projTuple fstp (IRLetIn n v b)               = IRLetIn n v (projTuple fstp b)
projTuple True  (IRConstruct TgTuple [a, _]) = a
projTuple False (IRConstruct TgTuple [_, b]) = b
projTuple True  e                            = IRDestruct AcFst e
projTuple False e                            = IRDestruct AcSnd e

-- ---------------------------------------------------------------------------
-- Structural (shape-directed) control flow -- design
-- heterogeneous-batch-inference, Component 1.
--
-- The tensorizer's dichotomy: *value*-dependent branching is per element and
-- becomes a @torch.where@ (the select pass has already retagged those);
-- *structure*-dependent branching -- "is this list empty?", "which constructor
-- is this?" -- has no tensor representation at all. It does not need one:
-- the host bucketing wrapper ('bucketed' in pythonLibBatched.py) partitions the
-- batch by structural signature before calling the kernel, so within one call
-- every sample has the same shape, every structural test has the same answer
-- for the whole bucket, and it can stay ordinary Python control flow over
-- structure-of-arrays data.
--
-- So the batched backend needs to *recognise* structural conditions, keep them
-- as real @if@ statements, and refuse the shapes where the dichotomy does not
-- hold (a value-dependent branch that chooses between different structures).
-- ---------------------------------------------------------------------------

-- | What every pass over a batched body needs to know about names. One value is
-- built per program by 'adtEnv' and threaded through analysis and emission
-- alike, so the two can never disagree about whether a given node is structure.
--
-- Only 'sBound' and 'sEnumDeps' vary as a body is walked ('bindS'); the
-- ADT-derived sets are fixed for the whole program.
data SEnv = SEnv
  { -- | Names @let@-bound to a structurally-determined (batch-independent,
    -- Python-bool) value.
    sBound        :: [String]
    -- | Every constructor name: a value tagged with one is /structure/, which
    -- is what the dichotomy guard refuses to select between.
  , sCtors        :: [String]
    -- | The nullary constructors, which 'batchedExpr' emits as instantiations
    -- rather than as bare class references.
  , sNullaryCtors :: [String]
    -- | The @is\<Ctor\>@ predicate names, which 'structural' recognises as
    -- shape-directed conditions.
  , sCtorPreds    :: [String]
    -- | The predicates left out of 'sCtorPreds' by enum collapse, each with
    -- its ADT: what 'enumBlame' reads a refusal's blame off.
  , sEnumPreds    :: [(String, String)]
    -- | Names @let@-bound to a value reading collapsed predicates, with the
    -- ADTs they read ('enumBlame' through a CSE'd condition).
  , sEnumDeps     :: [(String, [String])]
    -- | The post-rename names generate bodies call other groups' generate
    -- methods by: references to them draw randomness ('batchPure').
  , sGenNames     :: [String]
    -- | Every prob/integ method's recursive strongly connected component, by
    -- raw method name: the members it calls that can call it back, by both
    -- their raw and their post-rename (@group.forward@) names
    -- ('methodSCCs'). 'enterMethod' reads the current method's entry into
    -- 'sRecCallees'.
  , sMethodSCCs   :: [(String, [String])]
    -- | The current method's recursive callees ('enterMethod'): a
    -- value-dependent branch guarding a call to one of them, which does not
    -- descend into a list tail, is split ('splitStructureSelects').
  , sRecCallees   :: [String]
    -- | The post-rename names of the nullary pure callees ('pureCallees'): a
    -- prob/integ path references one by a bare 'IRVar' (there is no nullary
    -- 'IRApply'), which 'batchedExpr' emits as a call.
  , sNullaryCalls :: [String]
    -- | The field accessors of the ADTs with more than one constructor: a
    -- read off a sibling constructor raises, so an arm holding one is
    -- partial ('partialArm').
  , sAccessors    :: [String]
    -- | The methods whose bodies may raise outside their domain -- a partial
    -- destructor or index, or a call to another such method -- by raw and by
    -- post-rename name ('partialMethods'): a call to one is partial too.
  , sPartialCalls :: [String]
    -- | The ADT constructors, tests and accessors, which a spill may move
    -- ('SPLL.PythonNesting.adtCallees').
  , sAdtCalls     :: [String]
    -- | How many loop blocks (a spilled @for@, an inlined comprehension)
    -- enclose the code being emitted in its code object
    -- ('comprehensionBlockB', task python-nesting-limits-stress-test).
  , sBlockDepth   :: Int
    -- | When set, a statement block nested deeper than this many indentation
    -- levels is hoisted into a local function ('hoistBlockB'). Set only while
    -- regenerating a method whose plain rendering is indented deeper than
    -- CPython accepts ('generateMethod').
  , sHoistDeeperThan :: Maybe Int
  }

-- | The environment for one program: nothing bound yet, and the three name sets
-- its ADT declarations contribute.
--
-- The predicate spelling is @\"is\" ++ mangled@, matching both
-- 'generateADTClassesBatched' (which prints it) and
-- 'SPLL.IntermediateRepresentation.adtIdentifierRenaming' (which renames IR
-- references to it) -- the constructor is mangled first, then prefixed.
adtEnv :: [IRADTDecl] -> SEnv
adtEnv = adtEnvWith []

-- | 'adtEnv' with the named ADTs /collapsed/ ('enumAdtNames'): their
-- constructor tests are left out of 'sCtorPreds', so 'structural' no longer
-- treats them as bucket-uniform and they are emitted as per-element masks.
-- Their constructors stay in 'sCtors': a value-dependent choice /between/ two
-- such constructors still has no @torch.where@ form, and the dichotomy guard
-- keeps refusing it -- blaming the ADT whose test the condition reads
-- ('enumBlame'), which is what sends 'generateFunctionsBatched' to retry with
-- that ADT uncollapsed.
adtEnvWith :: [String] -> [IRADTDecl] -> SEnv
adtEnvWith enums decls = SEnv
  { sBound        = []
  , sCtors        = [ pyMangle cn        | d <- decls, (cn, _)  <- irConstructors d ]
  , sNullaryCtors = [ pyMangle cn        | d <- decls, (cn, []) <- irConstructors d ]
  , sCtorPreds    = [ "is" ++ pyMangle cn | d <- decls, irDataName d `notElem` enums
                                          , (cn, _)  <- irConstructors d ]
  , sEnumPreds    = [ ("is" ++ pyMangle cn, irDataName d) | d <- decls, irDataName d `elem` enums
                                                        , (cn, _) <- irConstructors d ]
  , sEnumDeps     = []
  , sGenNames     = []
  , sMethodSCCs   = []
  , sRecCallees   = []
  , sNullaryCalls = []
  , sAccessors    = [ pyMangle f | d <- decls, length (irConstructors d) > 1
                                 , (_, fields) <- irConstructors d, (f, _) <- fields ]
  , sPartialCalls = []
  , sAdtCalls     = adtCallees pyMangle decls
  , sBlockDepth   = 0
  , sHoistDeeperThan = Nothing
  }

-- | The collapsed enumerations whose @is\<Ctor\>@ tests this expression reads,
-- directly or through a @let@-bound name ('sEnumDeps'). Collapse only ever
-- changes a verdict by dropping those tests from 'sCtorPreds', so a condition
-- reading none of them is judged exactly as it is uncollapsed; that is what
-- lets an empty blame stand for "not caused by collapse".
enumBlame :: SEnv -> IRExpr -> [String]
enumBlame env0 = nub . go env0
  where
    go env e = case e of
      IRVar n       -> [adt | Just adt <- [lookup n (sEnumPreds env)]]
                    ++ fromMaybe [] (lookup n (sEnumDeps env))
      IRLetIn n v b -> go env v ++ go (bindS env n v) b
      _             -> concatMap (go env) (getIRSubExprs e)

-- | The ADTs whose constructors are all nullary (@data Color = Red | Green |
-- Blue@): pure enumerations, whose constructor tag is a value rather than a
-- structure. Product types and primitives are already one bucket per shape;
-- these are the one kind of sum type that can be too (task
-- batched-bucketing-splits-on-nullary-constructors). Keyed by the declared
-- (unmangled) name, which is what 'generateADTClassesBatched' also sees.
enumAdtNames :: [IRADTDecl] -> [String]
enumAdtNames decls =
  [ irDataName d | d <- decls, not (null (irConstructors d)), all (null . snd) (irConstructors d) ]

-- | Is this expression's value fixed by the sample's /shape/ alone, hence a
-- plain Python value that is constant across a bucket?
--
-- The only primitive shape probe the compiler emits is a comparison against the
-- empty-list constant (@sample == []@, @tail (tail sample) == []@) -- which the
-- batched 'InferenceList.__eq__' answers with a Python bool precisely when the
-- lengths differ or both are empty. Boolean combinations of those, constants,
-- and previously-bound structural names are structural too. Everything else --
-- notably any comparison against a *non-empty* list, which compares leaves
-- elementwise -- is treated as per-element.
structural :: SEnv -> IRExpr -> Bool
structural env e = case e of
  IRConst _         -> True
  IRVar n           -> n `elem` sBound env
  -- An Either tag test is pure structure: which arm a value is in is part of
  -- its signature, so it is uniform across a bucket (M2).
  -- 'PredefinedFunctions' builds 'isLeftFwd'/'isRightFwd' as 'IRDestruct
  -- AcIsLeft'/'AcIsRight', so this is the tag test's only spelling: without
  -- it, the tag test silently stops being recognised as structural and falls
  -- through to the 'batchedExpr' torch.where catch-all -- eagerly evaluating
  -- a 'fromLeft'/'fromRight' on the wrong-tagged bucket half, the same
  -- failure mode 'batched-cse-lifts-fromleft-above-its-guard' already names.
  IRDestruct AcIsLeft _  -> True
  IRDestruct AcIsRight _ -> True
  -- ANY-ness is itself a structural marker (design heterogeneous-batch-
  -- inference, Component 3/M4): whether a slot is a wildcard is part of its
  -- bucket signature ('pythonLibBatched.signature'), so uniform within a
  -- bucket the same way a list length or an Either tag is. Unconditional --
  -- unlike the tag test above, 'OpIsAny' needs no companion check on its
  -- argument, because every position ANY can occupy is already keyed into the
  -- bucket signature by construction. The one exception, a scalar leaf that
  -- @bucketed@ packed mixed, answers a mask; 'anyIfAssign' and the
  -- @any_cond@ expression form emit a bare ANY test so that a mask works.
  IRUnaryOp OpIsAny _ -> True
  -- The float test of a type-variable leaf's comparison
  -- ('SPLL.IRCompiler.leafEqIR'): a slot's dtype is part of its tensor, so
  -- uniform across the call, and the arm it rules out ('isclose' on a bool
  -- tensor) is illegal to evaluate eagerly.
  IRConformsTo ITFloat _ -> True
  IROp OpEq a b     | isEmptyListConst a || isEmptyListConst b -> True
  IROp OpAnd a b    -> structural env a && structural env b
  IROp OpOr  a b    -> structural env a && structural env b
  IRUnaryOp OpNot a -> structural env a
  IRLetIn n v b     -> structural (bindS env n v) b
  -- Any other operator over structural operands is bucket-uniform too: its
  -- operands are the same Python value for the whole call, so it is. The
  -- compiler routinely builds a guard this way -- a constructor test compared
  -- with a constant (@True == isOne(h)@), the arm weight it selects
  -- (@if cse then 1.0 else 0.0@), and the zero test on that weight
  -- (@isclose(w, 0.0)@) that guards the arm reading the constructor's fields.
  -- Without this case each of them fell through to a @torch.where@, which
  -- evaluated the sibling constructor's accessor eagerly (task
  -- batched-ctor-test-behind-eq-evaluates-accessor).
  IROp _ a b        -> structural env a && structural env b
  -- A conditional whose guard and both arms are themselves structural is a
  -- structural value: CSE routinely names a structural condition through
  -- exactly this idiom (`let cse_0 = (if isLeft(sample) then True else
  -- False) in ...`), and without this case 'bindS' judged the *value*
  -- non-structural (despite the binding's own condition, 'IRDestruct AcIsLeft', being
  -- recognised) and dropped `cse_0` from 'sBound' -- so every later use of
  -- `cse_0` as a guard fell through to the 'batchedExpr' torch.where catch-all,
  -- which evaluates both arms eagerly and reached an unguarded `fromLeft` on a
  -- `Right` bucket (task batched-cse-lifts-fromleft-above-its-guard).
  IRIf c t f        -> structural env c && structural env t && structural env f
  -- An ADT constructor test is the same fact as the Either tag test above:
  -- which constructor a value carries is part of its bucket signature, so the
  -- emitted @is\<Ctor\>@ answers a plain Python bool ('generateADTClassesBatched')
  -- that is uniform across the call. Recognising it is what keeps a sibling
  -- constructor's field accessor out of a masked-away @torch.where@ arm, which
  -- would evaluate it eagerly and raise (task
  -- batched-ctor-test-not-structural-eager-accessor).
  _ | (IRVar n, [_]) <- collectApplyChain e
    , n `elem` sCtorPreds env -> True
  -- A split-bound condition ('splitStructureSelects'): the runtime answers it
  -- as a Python bool, re-running the body on each half of a batch where it is
  -- mixed, so it is uniform across every call that gets past it.
  IRApply (IRVar n) _ | n == splitUniformName -> True
  -- A field of a bucket-uniform value is bucket-uniform: a payload read off
  -- an enumerated domain constant ('bindMap'), say.
  IRDestruct _ a    -> structural env a
  -- A tensor of structural elements (an enumeration domain of constants, bound
  -- once and read by position), and its element at a structural position (a
  -- loop index over 'BIota', 'bindMap'): the same Python value for the whole
  -- call (task grid-constraint-network-enumerated-jointly).
  IRBuiltin (BTensor _) es -> all (structural env) es
  IRBuiltin (BIndex _) [t, k] -> structural env t && structural env k
  _                 -> False

-- | Extend the structural environment with a @let@ binding (shadowing a
-- previously-structural name that is rebound to a per-element value).
bindS :: SEnv -> String -> IRExpr -> SEnv
bindS env n v = bound { sEnumDeps = [(n, deps) | not (null deps)]
                                 ++ filter ((/= n) . fst) (sEnumDeps env) }
  where
    deps = enumBlame env v
    bound | structural env v = env { sBound = nub (n : sBound env) }
          | otherwise        = env { sBound = filter (/= n) (sBound env) }

-- | Extend the structural environment with a tensor map's binder: one
-- element of the mapped tensor per comprehension step. When that tensor is a
-- literal of constants -- an enumeration domain, which is what every 'BMap'
-- the compiler builds maps over -- each element is a compile-time Python value,
-- the same for the whole batch, so the binder is structure and a select it
-- alone decides is a Python conditional rather than a @torch.where@
-- (@Right(w) if w == 1 else Left(())@ over an enumerated @Maybe@, task
-- batched-value-dependent-structure-select). Any other tensor shadows the
-- name as per-element.
bindMap :: SEnv -> String -> IRExpr -> SEnv
bindMap env n t
  | IRBuiltin (BTensor _) elems <- t, all isConst elems = env { sBound = nub (n : sBound env) }
  -- the positions of an axis, a loop index: plain Python ints
  | IRBuiltin (BIota _) [] <- t = env { sBound = nub (n : sBound env) }
  | otherwise = env { sBound = filter (/= n) (sBound env) }
  where isConst (IRConst _) = True
        isConst _           = False

isEmptyListConst :: IRExpr -> Bool
isEmptyListConst (IRConst (VList EmptyList)) = True
isEmptyListConst _                           = False

-- | Does this expression evaluate to a /structure/ (a list or an @Either@ arm)?
-- Used by the dichotomy guard: a
-- per-element branch (a select, or a residual value-dependent 'IRIf') may not
-- choose between two structures, because @torch.where@ has nothing to select
-- with -- that is precisely the "structure-dependent branching" the bucketing
-- wrapper exists to eliminate, and a program that still contains one after
-- bucketing is outside the fragment.
listValued :: SEnv -> IRExpr -> Bool
listValued env e = case e of
  IRConst (VList _)   -> True
  -- See the matching note on 'structural' above for why these arms are not
  -- optional.
  IRConstruct TgCons _  -> True
  IRDestruct AcTail _   -> True
  IRConstruct TgLeft _  -> True
  IRConstruct TgRight _ -> True
  IRConst (VEither _) -> True
  IRLetIn _ _ b       -> listValued env b
  IRIf _ t f          -> listValued env t || listValued env f
  IRSelect _ t f      -> listValued env t || listValued env f
  IRConst (VADT _ _)  -> True
  -- An ADT constructor: a bare nullary one (`Heads`) is a reference to the
  -- emitted class, an applied one is a call to it. Either way it builds a
  -- constructor-tagged value, which is structure.
  _ | (IRVar n, _) <- collectApplyChain e -> n `elem` sCtors env
  _                   -> False

-- | Lift every structural 'IRIf' out of expression position into a @let@-bound
-- temporary at the nearest enclosing statement position, so the emitter can
-- render it as a Python @if@ statement block. Arms of a structural @if@ are
-- themselves statement positions, so nothing is ever hoisted /out/ of an arm --
-- which matters: the arm's guard is often what makes evaluating it legal at all
-- (@head sample@ under @if sample != []@).
--
-- Expressions containing no structural @if@ are returned untouched, so this is a
-- no-op for every program in the original (non-heterogeneous) tensor fragment.
hoistStructural :: SEnv -> IRExpr -> IRExpr
hoistStructural env0 top = evalState (stmt env0 top) 0
  where
    -- Statement position: the binding forms keep their shape, everything else
    -- collects hoisted bindings and wraps them around itself.
    stmt :: SEnv -> IRExpr -> State Int IRExpr
    stmt env (IRLambda n b)   = IRLambda n <$> stmt env b
    stmt env (IRLetIn n v b)  = IRLetIn n <$> stmt env v <*> stmt (bindS env n v) b
    stmt env (IRConstruct TgTuple [a, b]) =
      (\a' b' -> IRConstruct TgTuple [a', b']) <$> stmt env a <*> stmt env b
    stmt env (IRIf c t f)
      | structural env c      = IRIf c <$> stmt env t <*> stmt env f
    stmt env e = do
      (e', binds) <- expr env e
      return (foldr (\(n, v) acc -> IRLetIn n v acc) e' binds)

    -- Expression position: replace each structural if by a fresh name.
    expr :: SEnv -> IRExpr -> State Int (IRExpr, [(String, IRExpr)])
    expr env e
      | not (hasStructuralIf env e) = return (e, [])
      | hoistable = do
          e' <- stmt env e
          i  <- get
          put (i + 1)
          let n = "_hs" ++ show i
          return (IRVar n, [(n, e')])
      | otherwise = do
          results <- mapM (expr env) (getIRSubExprs e)
          return (rebuild e (map fst results), concatMap snd results)
      where
        -- A structural if is lifted whole; so is a let-binding spine containing
        -- one, because lifting out of it would move the hoisted binding out of
        -- the scope of the let's own name.
        hoistable = case e of
          IRIf c _ _ -> structural env c
          IRLetIn{}  -> True
          _          -> False

    -- Put rewritten children back, in the order 'getIRSubExprs' produced them.
    rebuild e subs = evalState (irDescendM (const pop) e) subs
      where pop = do { xs <- get; case xs of { (y:ys) -> put ys >> return y; [] -> return (IRConst (VBool False)) } }

-- | Does a structural 'IRIf' occur anywhere in this expression (with @let@
-- scopes threaded, so a name bound to a shape probe counts)?
-- 'IRBuiltin BMap [IRLambda n body, t]' is a scope boundary this predicate
-- must not see through: 'body' renders as a Python comprehension element
-- ('batchedExpr'), a single expression with no place for a hoisted
-- statement-level @if@/@_hsN =@ binding to live, and @n@ (the comprehension's
-- own bound name) is not in scope outside it either way. A structural if
-- inside 'body' still renders correctly where it sits (an ANY check there is
-- always false in practice, since a 'BMap' domain is a compile-time-enumerated
-- literal list, never a runtime-ANY-carrying sample) — it is only *hoisting*
-- it out that would be wrong, so this stops the search at the boundary rather
-- than refusing anything.
hasStructuralIf :: SEnv -> IRExpr -> Bool
hasStructuralIf env e = case e of
  IRIf c t f | structural env c -> True
             | otherwise        -> any (hasStructuralIf env) [c, t, f]
  IRLetIn n v b -> hasStructuralIf env v || hasStructuralIf (bindS env n v) b
  IRBuiltin BMap [IRLambda _ _, t] -> hasStructuralIf env t
  -- An inner lambda renders as a Python @lambda@ (a single expression), so a
  -- structural if in its body stays a conditional expression there: hoisting
  -- it out would evaluate it eagerly, outside the scope of the lambda's own
  -- parameters ('splitGenRecursion's arms are exactly such lambdas).
  IRLambda _ _  -> False
  _             -> any (hasStructuralIf env) (getIRSubExprs e)

-- ---------------------------------------------------------------------------
-- Call-graph guard: recursion and non-emitted-method calls
-- ---------------------------------------------------------------------------

-- | Batched mode admits cross-function calls (the neural read-logits pattern:
-- @main_prob@ → @readLogits_prob@ → a network invocation), but only to functions
-- it actually emits from a prob/integ path -- the @forward@ (@_prob@) and
-- @integrate@ (@_integ@) methods. It refuses a prob/integ call reaching a
-- @generate@/@normal@ method (a different compiled artifact entirely -- e.g.
-- scalar @factorial@'s prob path), and a recursion that both-arm-eager
-- evaluation would not terminate ('recOffenders': a recursive call under a
-- value-dependent branch the batch is not split at).
--
-- This check is unchanged by generate's own admission (M4, 'renderGen'):
-- generate is now sometimes emitted, but it is checked and rendered
-- independently (per class, best-effort) rather than through this hard,
-- whole-program graph -- see 'hasGenCycle' for its own, separate cycle check.
--
-- A call to a generator that draws nothing and does not recurse never reaches
-- this check: 'inlineDetGenCalls' has already beta-reduced it into the caller
-- (that is what admits @flip@, whose prob path evaluates @flip_gen@ forward).
checkCallGraph :: SEnv -> [String] -> [(String, IRExpr)] -> Either Refusal ()
checkCallGraph env pureNames methods = do
    () <$ foldM (walk []) [] roots
    mapM_ checkRecursion [ (n, env', prepBatchedBody env' b)
                         | (n, b) <- methods, admitted n, let env' = enterMethod n env ]
  where
    admitted n = isEmittedMethod n || n `elem` pureNames
    roots    = [n | (n, _) <- methods, isEmittedMethod n]
    callees  = graphCallees methods
    -- Only a call into the caller's own strongly connected component is
    -- recursion; an entry call from outside it (@main = rec@) is bounded by
    -- the callee's own recursion, judged in the callee's body.
    checkRecursion (n, env', body) = case pickOffender (recOffenders (sRecCallees env') env' Nothing body) of
      Nothing           -> Right ()
      Just (blame, why) -> Left $ Refusal blame $ "batched mode: " ++ n ++ " " ++ why
                     ++ ". Recursion is admitted when every value-dependent branch "
                     ++ "guarding it is split (the batch re-run per half, so each "
                     ++ "element recurses exactly as deep as on the scalar backend), "
                     ++ "or when it descends into a list tail (design "
                     ++ "heterogeneous-batch-inference, Component 1)."
    -- DFS with a grey path (cycle detection) and a black memo (already proven
    -- clean, so a shared sub-DAG is not re-walked).
    walk grey black name
      | name `elem` grey  = Right black   -- a cycle: admissibility is 'checkRecursion's call
      | name `elem` black = Right black
      | not (admitted name) =
          Left $ unblamed $ "batched mode: a prob/integ path calls " ++ name
              ++ ", which is not a forward/integrate method (a prob/integ path may only "
              ++ "call forward/integrate methods, Gaussian parameters and deterministic "
              ++ "helpers; a random generator is compiled separately -- see design "
              ++ "pytorch-tensorizer)."
      | otherwise = do
          black' <- foldM (walk (name : grey)) black (callees name)
          Right (name : black')

-- | Inline, into every prob/integ body, each call to a /deterministic,
-- non-recursive/ generate method (task batched-prob-path-calls-helper-generate).
--
-- The IR compiler legitimately evaluates a deterministic helper through its
-- @_gen@ method from a probability path: @d c = (m c) ++ (0 - (m c))@
-- compiles @d@'s probability to a comparison against @m_gen(c) + -(m_gen(c))@,
-- since @m@'s value is fixed once @c@ is. The scalar backends just emit that
-- call. 'checkCallGraph' cannot: a batched @generate@ is a different artifact
-- (it takes a trailing batch size and draws per element), so a prob/integ
-- path may only call forward/integrate methods. For a generator that draws no
-- randomness at all, though, the call is just a pure function of its
-- arguments, and beta-reducing it into the caller is exact -- the inlined body
-- is ordinary deterministic IR that the fragment guard judges like any other.
--
-- Deterministic is 'deterministicGens' (the same whole-program purity fixed
-- point the IR compiler's generate-backed-inference check uses), and
-- non-recursive is 'hasGenCycle' -- inlining a recursive helper would not
-- terminate. An application (or a bare reference to a nullary generator) is
-- inlined; extra arguments are re-applied to the result, and a partial
-- application becomes a lambda over the parameters it leaves open. A bare
-- reference to a generator with parameters is left alone, and so is any call
-- to a random generator: this narrows no refusal it does not lift.
--
-- Every binder in the inlined body, parameters included, gets a fresh
-- @_inlN_@-prefixed name, so an inlined copy can neither capture nor shadow a
-- caller's name, nor collide with a second copy of itself in the same scope.
--
-- A deterministic generator that /is/ recursive (@factorial@, or a fold over a
-- neural read's ADT fields such as @numRed (rest s)@) cannot be inlined. It
-- becomes a forward evaluator instead (task
-- batched-prob-path-calls-recursive-helper-gen): its generate body, emitted
-- as an ordinary forward-style method (@evaluate@, 'evalSuffix') that takes no
-- batch size, and every prob/integ/normal reference to @f_gen@ is renamed to
-- @f_eval@. Being a pure function of its arguments, the evaluator gets the
-- prob/integ treatment in full -- including the per-structure split, whose
-- re-run is exact for a pure body -- so its recursion is admitted by the same
-- rule as a recursive @_prob@ ('recOffenders'). The second component is every
-- such evaluator, by group name; 'pureCallees' keeps the ones a prob/integ
-- path reaches.
inlineDetGenCalls :: IREnv -> (IREnv, [(String, IRFunDecl)])
inlineDetGenCalls (IREnv funcs adts consts) = (IREnv funcs' adts consts, evals)
  where
    (funcs', evals) = evalState ((,) <$> mapM goGroup funcs <*> mapM goEval evalGroups) 0
    genRaw = [ (n ++ "_gen", e) | IRFunGroup{groupName=n, genFun=Just (e, _)} <- funcs ]
    det    = deterministicGens funcs
    inlinable = [ (n, e) | (n, e) <- genRaw, n `Set.member` det, not (hasGenCycle genRaw n) ]
    evalGroups = [ (n, d) | IRFunGroup{groupName=n, genFun=Just d} <- funcs
                          , let raw = n ++ "_gen", raw `Set.member` det, hasGenCycle genRaw raw ]
    toEval = irMap (\x -> case x of
                       IRVar v | Just n <- lookup v [ (n ++ "_gen", n) | (n, _) <- evalGroups ]
                               -> IRVar (n ++ evalSuffix)
                       _ -> x)
    goGroup g = do
      p <- traverse goDecl (probFun g)
      i <- traverse goDecl (integFun g)
      nm <- traverse goDecl (normalFun g)
      return g{probFun = p, integFun = i, normalFun = nm}
    goEval (n, d) = (\d' -> (n, d')) <$> goDecl d
    goDecl (e, doc) = (\e' -> (toEval e', doc)) <$> inl e
    -- Top-down: a call site is replaced by its (renamed) body, which is then
    -- itself traversed, so a helper calling another deterministic helper is
    -- inlined transitively. Terminates because every inlined name is acyclic.
    inl :: IRExpr -> State Int IRExpr
    inl e
      | (IRVar n, args) <- collectApplyChain e
      , Just body <- lookup n inlinable
      , let (params, inner) = unwrapLambdas body
      , not (null args) || null params = do
          -- A partial application (@map (add h) qs@) is inlined too, as a
          -- lambda over the parameters it leaves open: the helper draws
          -- nothing, so the closure is the same pure function its lambda
          -- spelling @\x -> x + h@ is (task map-lambda-over-shared-draw-refused).
          let (now, extra) = splitAt (length params) args
              open = drop (length now) params
          k <- get
          put (k + 1)
          let fresh v = "_inl" ++ show k ++ "_" ++ v
              -- An atomic argument (a variable or a literal) is substituted
              -- for its parameter; anything else is let-bound once, so it is
              -- evaluated once however often the helper reads it. Substitution
              -- is capture-free: every binder of the body was just renamed.
              atomic a = case a of { IRVar _ -> True; IRConst _ -> True; _ -> False }
              (subst, bind) = partition (atomic . snd) (zip params now)
              body' = irMap (\x -> case x of
                                IRVar v | Just a <- lookup v [(fresh p, a) | (p, a) <- subst] -> a
                                _ -> x) (renameBound fresh params inner)
              bound = foldr (\(v, a) b -> IRLetIn (fresh v) a b) (foldr (IRLambda . fresh) body' open) bind
          inl (foldl IRApply bound extra)
      | otherwise = irDescendM inl e

-- | Rename every binder of an expression (and its bound occurrences) with
-- @fresh@, treating the given names as already bound. Free variables -- other
-- functions, constructors, globals -- are left untouched.
renameBound :: (String -> String) -> [String] -> IRExpr -> IRExpr
renameBound fresh = go
  where
    go bound e = case e of
      IRVar v | v `elem` bound -> IRVar (fresh v)
      IRLetIn n v b -> IRLetIn (fresh n) (go bound v) (go (n : bound) b)
      IRLambda n b  -> IRLambda (fresh n) (go (n : bound) b)
      _             -> irDescend (go bound) e

-- | Why a recursive call site is /not/ admissible, if it is not. A call to a
-- member of the caller's own strongly connected component (@scc@,
-- 'methodSCCs') terminates in batched mode exactly when it does on the scalar
-- backend, provided each element reaches it along the control path it takes
-- there. Two kinds of branch preserve that:
--
--   * a structural (shape-directed) @if@, uniform within a bucket, and a
--     split-bound one ('splitStructureSelects'), uniform within each half of
--     the batch it re-runs: either is a real Python @if@, so the call runs
--     only for the elements that take its arm;
--   * any branch at all, when the call descends into the tail of a list
--     argument: the bucket's uniform length bounds the depth even when both
--     arms are evaluated eagerly (design heterogeneous-batch-inference,
--     Component 1).
--
-- What is left is a call under a value-dependent branch the split pass did
-- not reach -- an eager @torch.where@ arm, which would run the call for every
-- element whether or not it takes that arm, and so not terminate.
--
-- @guarded@ tracks the enclosing value-dependent branches: 'Nothing' outside
-- any, otherwise the collapsed enums ('enumBlame') their conditions read --
-- uncollapsing them could make the branch structural, so they are the
-- offence's blame. @env@ tracks which names hold structural values
-- ('structural').
recOffenders :: [String] -> SEnv -> Maybe [String] -> IRExpr -> [([String], String)]
recOffenders scc env guarded e = case e of
  IRLetIn n v b -> recOffenders scc env guarded v
                ++ recOffenders scc (bindS env n v) guarded b
  IRIf c t f
    | structural env c -> concatMap (recOffenders scc env guarded) [c, t, f]
    | otherwise        -> valueBranch c t f
  IRSelect c t f       -> valueBranch c t f
  _ | (IRVar n, args) <- collectApplyChain e, n `elem` scc ->
       [ (nub blame, "calls " ++ n ++ " recursively under a value-dependent branch "
         ++ "the batch is not split at, so both-arm-eager select semantics would not "
         ++ "terminate")
       | Just blame <- [guarded], not (any hasTailDescent args) ]
    ++ concatMap (recOffenders scc env guarded) args
  _ -> concatMap (recOffenders scc env guarded) (getIRSubExprs e)
  where
    valueBranch c t f =
      let arms = Just (fromMaybe [] guarded ++ enumBlame env c)
      in recOffenders scc env guarded c
      ++ recOffenders scc env arms t
      ++ recOffenders scc env arms f

-- | Does this expression call a member of the current method's recursive
-- component ('sRecCallees'), or a recursive forward evaluator
-- ('recursiveEvaluators'), without descending into a list tail -- a call
-- whose termination needs every value-dependent branch above it split?
--
-- An evaluator is judged at every call site, not only inside its own cycle:
-- an eager @torch.where@ arm would run it on elements the scalar backend
-- never passes it, and a value recursion like @cnt n = if n == 0 then 0 else
-- cnt (n - 1) + 1@ does not terminate on those (@main x = if x < 0 then
-- Normal else Normal + cnt x@ at @x = -1@).
undescendingRecCall :: SEnv -> IRExpr -> Bool
undescendingRecCall env e = case collectApplyChain e of
  (IRVar n, args) | n `elem` sRecCallees env || n `elem` recursiveEvaluators env ->
    not (any hasTailDescent args) || any (undescendingRecCall env) args
  _ -> any (undescendingRecCall env) (getIRSubExprs e)

-- | The recursive forward evaluators ('inlineDetGenCalls'), by raw and by
-- post-rename name: every member of an evaluator's non-empty recursive
-- component ('sMethodSCCs').
recursiveEvaluators :: SEnv -> [String]
recursiveEvaluators env = concat [ scc | (m, scc) <- sMethodSCCs env, evalSuffix `isSuffixOf` m ]

-- | Does this argument expression take the tail of a list anywhere?
hasTailDescent :: IRExpr -> Bool
hasTailDescent (IRDestruct AcTail _) = True
hasTailDescent e                     = any hasTailDescent (getIRSubExprs e)

groupMethods :: IRFunGroup -> [(String, IRExpr)]
groupMethods (IRFunGroup n gen prob integ enc normal _ _ _ _) =
     [(n ++ "_gen",    b) | Just (b, _) <- [gen]]
  ++ [(n ++ "_prob",   b) | Just (b, _) <- [prob]]
  ++ [(n ++ "_integ",  b) | Just (b, _) <- [integ]]
  ++ [(n ++ "_writeLogits", b) | Just (b, _) <- [enc]]
  ++ [(normalRefName n, b) | Just (b, _) <- [normal]]

-- | Every method of a program by raw name, the forward evaluators
-- ('inlineDetGenCalls') included: the universe the call-graph guard walks.
programMethods :: [IRFunGroup] -> [(String, IRFunDecl)] -> [(String, IRExpr)]
programMethods funcs evals =
  concatMap groupMethods funcs ++ [ (n ++ evalSuffix, b) | (n, (b, _)) <- evals ]

-- | The raw name a group's forward evaluator ('inlineDetGenCalls') is
-- referenced by, as a suffix of the group name, and the Python method it is
-- emitted as. Not @eval@: that is 'torch.nn.Module.eval'.
evalSuffix, evalMethodName :: String
evalSuffix     = "_eval"
evalMethodName = "evaluate"

-- | The /pure callees/ a prob/integ path reaches, by raw name: the Gaussian
-- parameters of a helper (@f_normal@, emitted as @normal_params@; task
-- batched-prob-path-calls-helper-normal-params) and the forward evaluators of
-- recursive deterministic generators (@f_eval@, 'inlineDetGenCalls'). Each is
-- a deterministic function of its arguments, so it is an ordinary batched
-- method a kernel may call. Only reachable ones are emitted: a normal or
-- evaluator body nothing in prob/integ reads is never judged, so it cannot
-- cost a program its eligibility.
pureCallees :: [IRFunGroup] -> [(String, IRFunDecl)] -> [String]
pureCallees funcs evals = filter (`elem` candidates) (reach [] roots)
  where
    methods    = programMethods funcs evals
    candidates = [ normalRefName n | IRFunGroup{groupName=n, normalFun=Just _} <- funcs ]
              ++ [ n ++ evalSuffix | (n, _) <- evals ]
    roots      = [ n | (n, _) <- methods, isEmittedMethod n ]
    reach seen []     = seen
    reach seen (n:ns)
      | n `elem` seen = reach seen ns
      | otherwise     = reach (n : seen) (graphCallees methods n ++ ns)

-- | Every prob/integ method's, and every pure callee's, recursive strongly
-- connected component: the methods it reaches that reach it back (itself
-- included when it is directly or mutually recursive), by raw name and,
-- through @lut@, by the name an emitted body calls it by. A method on no
-- cycle has an empty component.
methodSCCs :: [(String, String)] -> [String] -> [(String, IRExpr)] -> [(String, [String])]
methodSCCs lut pureNames methods =
  [ (m, sccIn lut methods m) | (m, _) <- methods, isEmittedMethod m || m `elem` pureNames ]

-- | The recursive strongly connected component of @m@ in the call graph of
-- @methods@ ('graphCallees'), by raw name and by its @lut@ rename.
sccIn :: [(String, String)] -> [(String, IRExpr)] -> String -> [String]
sccIn lut methods m = scc ++ [r | Just r <- map (`lookup` lut) scc]
  where
    scc       = [n | n <- reachable m, m `elem` reachable n]
    callees   = graphCallees methods
    reachable = go [] . callees
      where go seen []     = seen
            go seen (n:ns)
              | n `elem` seen = go seen ns
              | otherwise     = go (n : seen) (callees n ++ ns)

-- | The environment for preparing one method's body: its recursive callees
-- ('sRecCallees') read off 'sMethodSCCs' by its raw name.
enterMethod :: String -> SEnv -> SEnv
enterMethod raw env = env { sRecCallees = fromMaybe [] (lookup raw (sMethodSCCs env)) }

-- | The roots of the call-graph guard ('checkCallGraph'): the forward and
-- integrate methods. The other targets a prob/integ path may reach are its
-- 'pureCallees'. Generate has its own, separate admission rule
-- ('renderGen'/'hasGenCycle').
isEmittedMethod :: String -> Bool
isEmittedMethod n = ("_prob" `isSuffixOf` n) || ("_integ" `isSuffixOf` n)

-- | Every 'IRVar' name occurring anywhere in an expression (call-graph edges
-- are these names filtered to the function universe).
allVarNames :: IRExpr -> [String]
allVarNames e = [n | IRVar n <- [e]] ++ concatMap allVarNames (getIRSubExprs e)

-- ---------------------------------------------------------------------------
-- Fragment guard
-- ---------------------------------------------------------------------------

-- | Refuse a body that uses a construct outside the batched tensor fragment,
-- with a diagnostic naming the first offender. Runs on the already-prepared
-- body (guard/isAny stripped), so the only nodes it should see are the ones
-- 'batchedExpr' knows how to emit.
batchedGuard :: SEnv -> String -> String -> IRExpr -> Either CompilerError ()
batchedGuard env groupNameStr methodName body =
  first refusalMessage (batchedGuardBlamed env groupNameStr methodName body)

-- | 'batchedGuard' with the refusal's blame ('Refusal'): only the dichotomy
-- guard's structure-choosing @if@ can be collapse's doing, blamed on the
-- enums its condition reads; 'emittable' and the select case do not consult
-- the constructor predicates at all.
batchedGuardBlamed :: SEnv -> String -> String -> IRExpr -> Either Refusal ()
batchedGuardBlamed env0 groupNameStr methodName body =
  case pickOffender (offenders env0 body) of
    Nothing           -> Right ()
    Just (blame, why) -> Left $ Refusal blame $
      "batched mode: " ++ groupNameStr ++ "'s " ++ methodName
      ++ " uses a construct outside the tensor fragment: " ++ why
      ++ ". The tensor fragment (design pytorch-tensorizer) admits only "
      ++ "float/int/bool leaves in fixed-shape tuples -- no lists, ADTs, "
      ++ "Either dispatch, recursion, or marginal (ANY) queries."
  where
    offenders env e = [([], reason e) | not (emittable e)]
                   ++ [ (selectBlame env e, structureSelectReason) | structureSelect env e ]
                   ++ case e of
                        IRLetIn n v b -> offenders env v ++ offenders (bindS env n v) b
                        -- A tensor map's binder is an IRLambda, which the
                        -- fragment otherwise refuses as data-dependent
                        -- application. Here it is a compile-time unroll over a
                        -- static extent -- exactly what the retired IREnumSum
                        -- did with a Varname field -- so the walk goes through
                        -- it to the body, skipping the lambda node itself
                        -- (design ir-tensor-values).
                        IRBuiltin BMap [IRLambda n b, t] ->
                          offenders (bindMap env n t) b ++ offenders env t
                        -- A list map's binder is likewise a per-element leaf
                        -- of the spine (never a compile-time constant).
                        IRBuiltin BMapList [IRLambda n b, t] ->
                          offenders (bindMap env n t) b ++ offenders env t
                        _             -> concatMap (offenders env) (getIRSubExprs e)
    -- The dichotomy guard (design heterogeneous-batch-inference): a per-element
    -- branch may not choose between two *structures*. Bucketing removes the
    -- structural branches whose condition is shape-directed; one whose condition
    -- is value-dependent has no tensor form at all (torch.where cannot select
    -- between lists of different length). 'splitStructureSelects' has already
    -- turned the ones it can into structural ifs over a split condition; what
    -- reaches here is refused rather than emitted as something that dies at
    -- run time.
    structureSelect env (IRSelect _ t f) = listValued env t || listValued env f
    structureSelect env (IRIf c t f)     = not (structural env c)
                                        && (listValued env t || listValued env f)
    structureSelect _   _                = False
    selectBlame env (IRIf c _ _) = enumBlame env c
    selectBlame _   _            = []
    structureSelectReason =
      "a value-dependent branch (select) whose arms have different structure; "
      ++ "torch.where cannot select between structures -- only shape-directed "
      ++ "branching is bucketable (design heterogeneous-batch-inference)"

-- | The binder names of a (possibly curried) lambda and its innermost body.
unwrapLambdaNames :: IRExpr -> ([String], IRExpr)
unwrapLambdaNames (IRLambda n b) = let (ns, r) = unwrapLambdaNames b in (n : ns, r)
unwrapLambdaNames e              = ([], e)

-- | Is this node one the batched expression emitter handles?
emittable :: IRExpr -> Bool
emittable e = case e of
  IRIf{}         -> True   -- defensive: a residual if lowers like a select
  IRSelect{}     -> True
  IROp{}         -> True
  IRUnaryOp{}    -> True   -- includes OpIsAny (M4: compiles to a structural check)
  -- Only the float test 'structural' admits; the root query-type guard is
  -- stripped before this check ('stripRootGuard'), and any other shape test
  -- stays refused.
  IRConformsTo ITFloat _ -> True
  IRConst v      -> isJust (batchedVal v)   -- scalar/tuple leaves only; see 'batchedVal'
  IRVar{}        -> True
  IRLetIn{}      -> True
  -- An inner lambda is a Python closure over [B] leaves, uniform within a bucket
  -- (task batched-refuses-list-map: a list map's integrate keeps its let-bound
  -- derivative lambdas). Rendered by 'batchedExpr' as @(lambda a, b: ...)@.
  IRLambda{}     -> True
  -- Both spaces: the log-space leaves lower to pythonLibBatched's
  -- log_density_*/log_cumulative_* (task batched-log-space-density-and-cdf-leaves).
  IRDensity{}    -> True
  IRCumulative{} -> True
  IRApply{}      -> True   -- network call / cross-function read-logits call (M2b)
  IRBuiltin BListIndex _ -> True   -- logit-vector slice or per-element gather (M2b)
  -- List map (design ir-reengineering, slice S2 -- formerly IRMap). Within a
  -- shape bucket the cons spine is uniform Python structure over [B] leaves
  -- (the reason 'IRHead'/'IRTail'/'IRCons' are admitted), so a map is a Python
  -- walk ('mapList') whose function runs on [B] leaves. The function is a
  -- literal lambda or a name bound to one (the probability and integrate
  -- variants map their let-bound inverse lambdas), both Python closures.
  IRBuiltin BMapList [_, _] -> True
  -- Enumerated sums used to have three arms here, gating the enum axis on
  -- 'scalarDiscreteMulti' and refusing the log-space one outright. Task
  -- retire-irenumsum removed the constructors: an enumerated sum is now a
  -- 'BReduce' over a 'BMap' over a 'BTensor' of the domain, admitted by the
  -- blanket 'IRBuiltin' case below. The gate is not lost -- the domain's
  -- values are ordinary 'IRConst' children of the 'BTensor', and 'batchedVal'
  -- refuses each composite one for the same reason 'scalarDiscreteMulti' did.
  -- The log-space refusal genuinely is gone: @BReduce ROpLogSumExp@ is
  -- admitted here and 'tensor_logsumexp' in @pythonLibBatched.py@ implements
  -- it, so @--batched --logSpace@ compiles and answers correctly (checked on
  -- the corpus by the @BatchedLogSpace@ sweep).
  IRIsPossible mv _ -> scalarDiscreteMulti mv  -- membership over a scalar enum (M2b)
  -- The tensor builtins (design ir-tensor-values). All four are emittable: a
  -- tensor is a Python list of [B] tensors, uniform across a bucket, and its
  -- shape is static, so a map is a bucket-uniform unroll and a reduce/index is
  -- one kernel over the [E, B] stack. Nothing here is value-dependent
  -- branching, which is the only thing the batched backend cannot bucket.
  IRBuiltin{}    -> True
  -- Refusal arm, emitted as a NaN 'poison()' constant (M3). Usually an
  -- enclosing torch.where selects it away, but not always: an ADT-valued
  -- program's cdf() body ('SPLL.IRCompiler.compareValueExpr's @TADT@ case) is
  -- an 'IRError' with nothing above it to select from, so the poison reaches
  -- the top-level return as-is. 'batchedBlock' routes every such return
  -- through 'check_result' (pythonLibBatched.py) so that case raises a
  -- diagnostic instead of silently answering NaN (task
  -- batched-adt-cdf-refusal-becomes-nan) -- this predicate stays permissive
  -- either way, since refusing 'IRError' outright would also reject the
  -- ordinary selected-away arms the poison mechanism exists for.
  IRError{}      -> True
  IRSample{}     -> True   -- a fresh random draw, batched via rand(n)/randn(n) (M4);
                           -- only ever produced by a generate body, never prob/integ
  -- Structure-of-arrays list access (design heterogeneous-batch-inference, M1):
  -- within a shape bucket a list is a fixed-length Python spine whose leaves are
  -- [B] tensors, so head/tail/cons are the same Python operations the scalar
  -- backend emits -- they are shape operations, uniform across the bucket.
  --
  -- Either dispatch (M2): the tag is part of the shape signature, so within a
  -- bucket `isinstance(x, Left)` is a bucket-uniform Python bool and the arm
  -- accessor is always the legal one.
  --
  -- Every 'ConTag' and every 'Accessor' (list cons/head/tail, tuple fst/snd,
  -- either left/right/fromLeft/fromRight/isLeft/isRight, theta/subtree) is
  -- 'True', so both constructors collapse to a flat answer rather than
  -- repeating it fourteen times over.
  IRConstruct{}  -> True
  IRDestruct{}   -> True
  _              -> False

-- | Render a constant as batched Python, or 'Nothing' if its shape has no
-- batched representation.
--
-- This deliberately does /not/ reuse the scalar backend's
-- 'SPLL.CodeGenPyTorch.pyVal', and that is the whole point: @pyVal@ is total
-- over @IRValue@ against the *scalar* @pythonLib.py@, so it happily names
-- whatever runtime constructor the scalar library has, whether or not
-- @pythonLibBatched.py@ defines it (when this was written it defined none of
-- the list classes, @Left@/@Right@ or the ADT constructors). Emitting one it lacks
-- produces batched Python that dies with a @NameError@ at run time instead of
-- being refused at compile time. Borrowing @pyVal@ here was a live defect, not
-- a hypothetical one: six corpus programs (the @planEnumCont*@ family,
-- @planEnumInlineBool@, @autoNeuralWriteLogitsTupleDiscrete@) passed 'batchedGuard'
-- and emitted @indexOf(..., ConsInferenceList(True, ...))@ — the enum-index
-- lookup 'SPLL.AutoNeural.indexOf' builds over a 'VList' constant, which the
-- old blanket @IRConst{} -> True@ admitted. The list survives to codegen
-- whenever 'SPLL.IROptimizer.indexmagic' cannot fold it away (it only fired
-- for a @[0..n]@ naturals list then; it folds every constant scalar
-- enumeration since task batched-bool-enum-index, and at -O0 the call
-- survives and resolves to @pythonLibBatched.indexOf@).
--
-- Since then the batched runtime has grown its own counterparts, each case
-- below admitted only once @pythonLibBatched.py@ defines its spelling: the
-- list classes (heterogeneous-batch-inference M1, and non-empty constants in
-- task batched-refuses-list-constants-with-data), @Left@/@Right@ (M2),
-- @'ANY'@/@AnyInferenceList()@ (M4) and the ADT classes this module emits.
-- @pyVal@ itself is still not reused.
--
-- Keeping this partial, and gating 'IRConst' on it in 'emittable', makes the
-- whole class of defect a compile-time refusal by construction rather than one
-- predicate per call site. The module does not import @pyVal@ at all, so the
-- compiler enforces that.
batchedVal :: IRValue -> Maybe String
-- A constant nested past 'SPLL.PythonNesting.valueTooDeep' is spelled flat,
-- for the runtime's @nest_build@ (task python-nesting-limits-stress-test).
batchedVal v | valueTooDeep v = postfixVal batchedVal v
batchedVal (VFloat f) = Just (pyDouble f)
batchedVal (VInt i)   = Just (show i)
batchedVal (VBool b)  = Just (if b then "True" else "False")
-- The empty-list constant is pure structure: both the shape probe
-- (@sample == []@) and a fixed-length list's spine terminator need it (design
-- heterogeneous-batch-inference, M1).
batchedVal (VList EmptyList) = Just "EmptyInferenceList()"
-- A non-empty list constant is spelled as the runtime's own cons structure
-- (task batched-refuses-list-constants-with-data). Its length is a
-- compile-time fact, so it is uniform across every bucket, and its leaves are
-- constants, which broadcast against the [B] leaves of a batched sample
-- exactly as a scalar constant does ('InferenceList.__eq__' compares
-- elementwise through 'eq'). A choice /between/ two list constants on a
-- per-element condition stays refused: 'listValued' calls any list constant
-- structure, so admitting the constant cannot put one inside a @torch.where@.
batchedVal (VList (ListCont x xs)) = do
  x'  <- batchedVal x
  xs' <- batchedVal (VList xs)
  return ("ConsInferenceList(" ++ x' ++ ", " ++ xs' ++ ")")
-- A wildcard list -- "any length, any content" -- is pure structure (its own
-- bucket, M4), same spelling as the scalar backend's.
batchedVal (VList AnyList) = Just "AnyInferenceList()"
-- An Either constant is a tag plus a payload: the tag is structure (uniform
-- across the bucket), the payload is whatever it is (M2).
batchedVal (VEither (Left v))  = ("Left("  ++) . (++ ")") <$> batchedVal v
batchedVal (VEither (Right v)) = ("Right(" ++) . (++ ")") <$> batchedVal v
batchedVal (VTuple a b) = do
  a' <- batchedVal a
  b' <- batchedVal b
  return ("T(" ++ a' ++ ", " ++ b' ++ ")")
-- A bare wildcard (M4): pure structure, its own bucket -- 'pyVal'-compatible
-- so a query-point literal survives the shared Bucketed rendering path
-- unchanged. 'VAnyExcept' (a wildcard excluding specific values, used only in
-- narrower marginal-exclusion contexts) is a known, deliberate gap: it is not
-- just an ANY-flavoured structural marker (the exclusion set matters to
-- enumeration semantics elsewhere), so it stays refused, same as before.
-- Unit is pure structure, spelled @None@ as in the scalar backend's @pyVal@
-- and in '_pack''s unit-payload arm; @signature@ buckets it as @'U'@ and
-- @None == None@ holds at a query point.
batchedVal VUnit = Just "None"
batchedVal VAny = Just "'ANY'"
-- An ADT constant (task batched-backend-refuses-neural-adt-constants): unlike
-- a list or an Either, its runtime counterpart is not a library name but a
-- class this module emits itself ('generateADTClassesBatched'), under the
-- same 'pyMangle'd spelling, so the instantiation always resolves. The
-- compiler manufactures these while enumerating a neural ADT read's domain
-- (the 'BTensor' an enumerated sum maps over), where each one is a single
-- compile-time value, not a batch: an unrolled map term binds it, the
-- emitted @is\<Ctor\>@ answers a plain bool on it (@is_ctor@'s single-instance
-- case for a collapsed enumeration, @isinstance@ otherwise), and comparing a
-- packed batch against it is the elementwise @__eq__@ both class shapes
-- already define. A choice /between/ two such constants on a per-element
-- condition stays refused -- 'listValued' calls an ADT constant structure --
-- so admitting the constant cannot put one inside a @torch.where@.
batchedVal (VADT cn fs) =
  (\xs -> pyMangle cn ++ "(" ++ intercalate ", " xs ++ ")") <$> mapM batchedVal fs
batchedVal _ = Nothing

-- | 'batchedVal' for the emitters, which run only on a body 'batchedGuard' has
-- already accepted. A 'Nothing' here means the guard and the emitter have
-- drifted apart, so it fails the same way the emitter's own catch-all node case
-- does rather than emitting a name the batched runtime lib does not define.
batchedValOrDie :: IRValue -> String
batchedValOrDie v = fromMaybe
  (error ("batched PyTorch codegen: constant with no batched representation: " ++ show v))
  (batchedVal v)

-- | A 'MultiValue' that is a flat enumeration of scalar values — the only shape
-- 'IRIsPossible' — the one remaining 'MultiValue'-carrying node — may have. Its
-- emitter renders each enumerated value individually as an elementwise
-- @x in {..}@ mask, so a composite 'MultiValue' would need a composite constant
-- — refused by 'batchedVal' for the reasons given there. Tuple leaves are
-- excluded here (rather than deferred to 'batchedVal') because @is_member@ is
-- not known to behave correctly on a structure-of-arrays @T@; widening that
-- needs a test, not an assumption.
--
-- The composite-'MultiValue' direction is not reachable from a real program
-- (an Either/ADT-shaped read-logits network trips the Either tag test or the ADT-declaration bail
-- first), so its positive control is the synthetic-IR row in
-- @TestInternals.batchedRefusalUnitTests@ rather than a corpus program.
scalarDiscreteMulti :: GenericMultiValue IRExpr -> Bool
scalarDiscreteMulti (MultiDiscretes vs) = not (null vs) && all isScalarV vs
  where isScalarV (VInt _)   = True
        isScalarV (VBool _)  = True
        isScalarV (VFloat _) = True
        isScalarV _          = False
scalarDiscreteMulti _ = False

-- | A human-readable name for an unsupported node, for the refusal diagnostic.
-- Only nodes 'emittable' rejects can reach here, so there is no row for the
-- list/Either constructs heterogeneous M1/M2 admitted.
reason :: IRExpr -> String
reason e = case e of
  IRApply{}       -> "function application (IRApply); a call did not inline"
  IRIsPossible{}  -> "membership check (IRIsPossible) over a non-scalar enumeration"
  IRConformsTo{}  -> "type-conformance check (IRConformsTo)"
  -- 'VAny'/'VList AnyList' are admitted by 'batchedVal' (M4); 'VAnyExcept' is
  -- the one ANY-flavoured sentinel that stays refused (see 'batchedVal').
  IRConst (VAnyExcept _) -> "marginal ANY-except sentinel (IRConst VAnyExcept); marginal queries are outside the tensor fragment"
  IRConst v       -> "constant with no batched representation (" ++ show v
                     ++ "); the batched runtime lib defines no counterpart for it "
                     ++ "(see batchedVal), so only float/int/bool leaves in "
                     ++ "fixed-shape tuples are admitted"
  -- Unreachable while 'emittable' admits every 'IRConstruct'/'IRDestruct';
  -- named explicitly rather than left to the catch-all below, matching every
  -- other case in this function.
  IRConstruct{}   -> irPrintFlat e
  IRDestruct{}    -> irPrintFlat e
  _               -> irPrintFlat e

-- ---------------------------------------------------------------------------
-- Emission
-- ---------------------------------------------------------------------------

-- | Render a prepared body as a Python statement block: a spine of @let@
-- bindings emitted as assignments, ending in a single @return@. No @if:@ blocks
-- are ever emitted -- every conditional is a @torch.where@ expression. The
-- result tuple's components are lifted to assignments (like the scalar backend's
-- 'SPLL.CodeGenPyTorch.generateStatementBlock') so a deep world-sum spine stays
-- a sequence of statements rather than one pathologically long expression.
--
-- @ctx@, when present, names the method every @return@ statement in this body
-- belongs to (@"GroupName.methodName"@) and routes the returned value through
-- @check_result@ (pythonLibBatched.py) rather than returning it bare. A
-- structural if/else can have more than one @return@ (one per shape-directed
-- branch, see below), so this has to be a property threaded through the
-- recursion rather than something a caller could bolt on to a single call site
-- afterwards.
--
-- This exists because a refusal arm ('IRError', emitted as a NaN @poison()@,
-- see 'emittable') is not always behind a @torch.where@ that would select it
-- away: 'SPLL.IRCompiler.compareValueExpr's @TADT@ case answers @IRError@
-- unconditionally, so a @cdf()@ query on an ADT-valued program has *no* select
-- to hide behind and the poison reaches the return as-is (task
-- batched-adt-cdf-refusal-becomes-nan). @check_result@ turns that poison into a
-- raised diagnostic instead of a silently wrong number, without teaching this
-- guard a static reachability analysis of which 'IRError's are dominated by a
-- select and which are not. It recognises a poison by its NaN payload and
-- returns any other NaN: a genuine NaN (a NaN argument or literal) is a value
-- the interpreter answers with (task
-- batched-normal-params-nan-guard-raises-where-interpreter-answers).
batchedBlock :: Maybe String -> SEnv -> IRExpr -> [String]
batchedBlock ctx env e = evalSupply (blockM ctx env e)

-- | 'batchedBlock' with the method's fresh-name supply threaded through, for
-- the temporaries of a spilled line ('batchedLine').
blockM :: Maybe String -> SEnv -> IRExpr -> Supply [String]
blockM ctx env (IRLetIn name val body) =
  (++) <$> batchedAssign env name val <*> blockM ctx (bindS env name val) body
-- A structural (shape-directed) if is real Python control flow: within a shape
-- bucket its condition is a plain Python bool, so only one arm runs -- which is
-- what makes structure-directed recursion terminate and what keeps an arm that
-- is illegal for this shape (e.g. `head sample` on an empty list) unevaluated.
blockM ctx env e@(IRIf c _ _) | Just _ <- anyTest c = do
  -- An ANY test may answer a per-element mask ('anyIfAssign'), so both arms
  -- may run: bind the result and return it, rather than returning from an arm.
  n <- demandUniqueNumber
  let r = "_ar" ++ show n
  ss <- batchedAssign env r e
  return (ss ++ [returnStmt ctx r])
blockM ctx env (IRIf c t f) | structural env c = do
  (cs, cond) <- structuralLine env c
  ts <- blockM ctx env t >>= hoistBlockB env t Nothing
  fs <- blockM ctx env f >>= hoistBlockB env f Nothing
  return (cs ++ ["if " ++ cond ++ ":"] ++ indentOnce ts ++ ["else:"] ++ indentOnce fs)
blockM ctx env (IRConstruct TgTuple [f, s]) = do
  r0 <- batchedAssign env "_r0" f
  r1 <- batchedAssign env "_r1" s
  return (r0 ++ r1 ++ [returnStmt ctx "T(_r0, _r1)"])
blockM ctx env e = do
  (stmts, x) <- batchedLine env e
  return (stmts ++ [returnStmt ctx x])

-- | One @return@ statement, optionally routed through the runtime NaN guard.
-- See 'batchedBlock's header for why this can't just wrap a call site instead.
returnStmt :: Maybe String -> String -> String
returnStmt Nothing expr     = "return " ++ expr
returnStmt (Just ctx) expr  = "return check_result(" ++ expr ++ ", " ++ show ctx ++ ")"

-- | Emit a let binding as one or more assignment statements, splitting a
-- let-spine and a tuple construction into separate statements so sharing and
-- statement form are preserved down the tree.
batchedAssign :: SEnv -> String -> IRExpr -> Supply [String]
batchedAssign env name (IRLetIn innerName innerVal body) =
  (++) <$> batchedAssign env innerName innerVal
       <*> batchedAssign (bindS env innerName innerVal) name body
batchedAssign env name (IRIf c t f)
  | Just (e, pos) <- anyTest c = if pos then anyIfAssign env name e t f else anyIfAssign env name e f t
batchedAssign env name (IRIf c t f) | structural env c = do
  (cs, cond) <- structuralLine env c
  ts <- batchedAssign env name t >>= hoistBlockB env t (Just name)
  fs <- batchedAssign env name f >>= hoistBlockB env f (Just name)
  return (cs ++ ["if " ++ cond ++ ":"] ++ indentOnce ts ++ ["else:"] ++ indentOnce fs)
batchedAssign env name (IRConstruct TgTuple [f, s]) = do
  a <- batchedAssign env (name ++ "_0") f
  b <- batchedAssign env (name ++ "_1") s
  return (a ++ b ++ [name ++ " = T(" ++ name ++ "_0, " ++ name ++ "_1)"])
batchedAssign env name e = do
  (stmts, x) <- batchedLine env e
  return (stmts ++ [name ++ " = " ++ x])

-- | An @if isAny(e)@ statement. Within a bucket an ANY test is a Python bool,
-- except at a scalar leaf of the query that @bucketed@ packed as a /mixed/
-- column, ANY in some rows and a value in the others
-- (@pythonLibBatched.isAny@ then answers the per-element mask; task
-- batched-compiles-compound-guesswho-posterior). That is how queries differing
-- only in which slots are ANY share one call. So the arms are emitted in
-- sequence, not as @if@/@else@: a Python-bool test runs the one arm it takes,
-- exactly as before, and a mask runs both over the whole batch and merges
-- them per element (@any_merge@):
--
-- > _amN = isAny(e)
-- > if _amN is not False:
-- >     <then arm into name>
-- > if _amN is not True:
-- >     if _amN is not False:
-- >         _atN = name
-- >     <else arm into name>
-- >     if _amN is not False:
-- >         name = any_merge(_amN, _atN, name)
--
-- Each arm appears once, so nesting does not grow the code. The else arm runs
-- on the ANY rows at the value @bucketed@ filled them with (another row's
-- value at that leaf, so in its domain), and the merge discards it there.
anyIfAssign :: SEnv -> String -> IRExpr -> IRExpr -> IRExpr -> Supply [String]
anyIfAssign env name e t f = do
  n <- demandUniqueNumber
  let m = "_am" ++ show n
      saved = "_at" ++ show n
  (es, test) <- batchedLine env (IRUnaryOp OpIsAny e)
  ts <- batchedAssign env name t >>= hoistBlockB env t (Just name)
  fs <- batchedAssign env name f >>= hoistBlockB env f (Just name)
  return (es ++ [m ++ " = " ++ test, "if " ++ m ++ " is not False:"] ++ indentOnce ts
          ++ ["if " ++ m ++ " is not True:"]
          ++ indentOnce ([ "if " ++ m ++ " is not False:" ] ++ indentOnce [saved ++ " = " ++ name]
                         ++ fs
                         ++ [ "if " ++ m ++ " is not False:" ] ++ indentOnce [name ++ " = " ++ anyMergeName ++ "(" ++ m ++ ", " ++ saved ++ ", " ++ name ++ ")"]))

-- | A condition that is an ANY test, @isAny e@ or its negation: the operand,
-- and whether the test is positive.
anyTest :: IRExpr -> Maybe (IRExpr, Bool)
anyTest (IRUnaryOp OpIsAny e) = Just (e, True)
anyTest (IRUnaryOp OpNot c) = fmap not <$> anyTest c
anyTest _ = Nothing

-- | The runtime merge of an ANY test's two arms under a mask ('anyIfAssign').
anyMergeName, anyCondName :: String
anyMergeName = "any_merge"
anyCondName = "any_cond"

-- | Render one line's expression, as 'SPLL.CodeGenPyTorch.liftedLine' does for
-- the scalar backend (task batched-enum-comprehension-exceeds-parser-nesting):
-- as before, unless that is nested deeper than CPython accepts
-- ('tooDeepForPython'). Then its deep strict, pure subterms are let-bound into
-- @_sN@ temporaries first ('SPLL.PythonNesting.spillDeep', the same walk and
-- admission rules as the scalar backend), and the residual is rendered with
-- them in scope. Every module that parsed before is byte-identical. Returns
-- the prefix statements and the rendered expression.
--
-- What reaches this in practice is an enumerated @draw@'s mass,
-- @tensor_sum([body for b in xs])@: nested ifs over the latent make the body a
-- walrus/tuple let chain about ten brackets per @if@, so ~20 of them are past
-- the limit, and the comprehension is spilled whole as a loop
-- ('batchedSpillStatement'). Each binding is threaded into the environment
-- ('bindS'), so a spilled structural value still renders as one.
batchedLine :: SEnv -> IRExpr -> Supply ([String], String)
batchedLine env e
  | not (tooDeepForPython rendered) = return ([], rendered)
  | otherwise = do
      spilled <- spillWith =<< spillDeep (sNullaryCtors env ++ sNullaryCalls env ++ sGenNames env) (sAdtCalls env) e
      case spilled of
        Just out -> return out
        -- The pure strict spill cannot get the line under the limit: bind in
        -- evaluation order whatever it takes ('SPLL.PythonNesting.spillDeepAll'),
        -- with every conditional this emitter renders as a @torch.where@
        -- spelled as the 'IRSelect' it is ('selectify'), so its arms count as
        -- evaluated. Failing that too, emit as before rather than loop.
        Nothing -> fromMaybe ([], rendered) <$> (spillWith =<< spillDeepAll True (selectify env e))
  where
    rendered = batchedExpr env e
    -- 'Nothing' when there is nothing to bind or the residual line is still
    -- too deep.
    spillWith (binds, e')
      | null binds = return Nothing
      | otherwise = do
          let step (acc, en) (n, v) = do
                ss <- batchedSpillStatement en n v
                return (acc ++ ss, bindS en n v)
          (stmts, env') <- foldM step ([], env) binds
          (stmts', x) <- batchedLine env' e'
          return (if tooDeepForPython x then Nothing else Just (stmts ++ stmts', x))

-- | Render a structural @if@ statement's condition, as 'batchedLine' renders a
-- line (task python-nesting-limits-stress-test): as before, unless it nests
-- deeper than CPython accepts (a deep accessor chain of the sample, a shape
-- probe of a long list), then with its deep strict, pure subterms bound
-- first, and failing that with every deep strict subterm bound in order
-- ('SPLL.PythonNesting.spillDeepAll', reading @and@/@or@ as the lazy Python
-- operators 'structuralCond' emits). The condition stays 'structuralCond''s.
structuralLine :: SEnv -> IRExpr -> Supply ([String], String)
structuralLine env c
  | not (tooDeepForPython rendered) = return ([], rendered)
  | otherwise = do
      spilled <- spillWith =<< spillDeep (sNullaryCtors env ++ sNullaryCalls env ++ sGenNames env) (sAdtCalls env) c
      case spilled of
        Just out -> return out
        Nothing -> fromMaybe ([], rendered) <$> (spillWith =<< spillDeepAll False c)
  where
    rendered = structuralCond env c
    spillWith (binds, c')
      | null binds = return Nothing
      | otherwise = do
          let step (acc, en) (n, v) = do
                ss <- batchedSpillStatement en n v
                return (acc ++ ss, bindS en n v)
          (stmts, env') <- foldM step ([], env) binds
          (stmts', x) <- structuralLine env' c'
          return (if tooDeepForPython x then Nothing else Just (stmts ++ stmts', x))

-- | Spell every conditional 'batchedExpr' renders as a @torch.where@ -- one
-- that is neither an ANY test nor structural -- as the 'IRSelect' it is, so
-- the spill sees both arms as evaluated (task python-nesting-limits-stress-test).
-- The rendering is the same ('torchWhere' either way). The environment is
-- threaded as 'batchedExpr' threads it, so a condition is judged structural
-- exactly where the emitter judges it so.
selectify :: SEnv -> IRExpr -> IRExpr
selectify env e = case e of
  IRIf c t f
    | Nothing <- anyTest c, not (structural env c) -> IRSelect (go c) (go t) (go f)
  IRLetIn n v b -> IRLetIn n (go v) (selectify (bindS env n v) b)
  IRBuiltin BMap [IRLambda n b, t] -> IRBuiltin BMap [IRLambda n (selectify (bindMap env n t) b), go t]
  IRBuiltin BMapList [IRLambda n b, t] -> IRBuiltin BMapList [IRLambda n (selectify (bindMap env n t) b), go t]
  IRLambda _ _ ->
    let (names, rest) = unwrapLambdaNames e
        env' = env { sBound = filter (`notElem` names) (sBound env) }
    in foldr IRLambda (selectify env' rest) names
  _ -> irDescend go e
  where go = selectify env

-- | Emit one spill binding. A comprehension -- an enumeration's list of @[B]@
-- tensors, one per domain element -- becomes the loop
--
-- > name = []
-- > for _vN in <list>:
-- >     <body as statements, into _eN>
-- >     name.append(_eN)
--
-- which builds the same list in the same order, so the consumer
-- (@tensor_sum@, @tensor_index@, ...) stacks the same @[E, B]@ tensor. The body
-- goes through 'batchedAssign' with the loop variable bound as the
-- comprehension's was ('bindMap'), so its lets become statements, its
-- structural ifs @if@/@else@ blocks with the lets inside their arms, its
-- selects the same @torch.where@s, and each resulting line is measured and
-- spilled on its own. The loop variable is renamed to a fresh @_vN@, because a
-- @for@ target, unlike a comprehension's, lands in the function's scope.
-- Anything else is an ordinary assignment.
batchedSpillStatement :: SEnv -> String -> IRExpr -> Supply [String]
batchedSpillStatement env name e@(IRBuiltin BMap [IRLambda _ _, _])
  | sBlockDepth env + 1 > pythonMaxBlocks = do
      -- One loop block too many for this code object: the loop goes into a
      -- local function of its own, defined and called in place, whose blocks
      -- start over (as 'SPLL.CodeGenPyTorch.generateSpillStatement' does).
      n <- demandUniqueNumber
      let fn = "_b" ++ show n
          params = [ x | x <- irFreeVars e, '.' `notElem` x, x `notElem` (sNullaryCtors env ++ sNullaryCalls env) ]
          call = fn ++ "(" ++ intercalate ", " params ++ ")"
      loop <- batchedSpillStatement env { sBlockDepth = 0 } name e
      return (("def " ++ call ++ ":") : indentOnce (loop ++ ["return " ++ name]) ++ [name ++ " = " ++ call])
batchedSpillStatement env name (IRBuiltin BMap [IRLambda v body, t]) = do
  (tStmts, tt) <- batchedLine env t
  n <- demandUniqueNumber
  let loopVar = "_v" ++ show n
      elemVar = "_e" ++ show n
  let body' = renameFree v loopVar body
      bodyEnv = bindMap env { sBlockDepth = sBlockDepth env + 1 } loopVar t
  bodyStmts <- batchedAssign bodyEnv elemVar body' >>= hoistBlockB bodyEnv body' (Just elemVar)
  return (tStmts ++ [name ++ " = []", "for " ++ loopVar ++ " in " ++ tt ++ ":"]
          ++ indentOnce (bodyStmts ++ [name ++ ".append(" ++ elemVar ++ ")"]))
-- A lambda, which only the order-preserving fallback binds
-- ('SPLL.PythonNesting.spillDeepAll'), becomes a local function whose body is
-- statements, as the scalar backend's let-bound lambdas do; its parameters
-- are per-element, as 'batchedExpr''s lambda case binds them.
batchedSpillStatement env name e@(IRLambda _ _) = do
  let (names, rest) = unwrapLambdaNames e
      env' = env { sBound = filter (`notElem` names) (sBound env), sBlockDepth = 0 }
  body <- blockM Nothing env' rest
  return (("def " ++ name ++ "(" ++ intercalate ", " names ++ "):") : indentOnce body)
batchedSpillStatement env name e = batchedAssign env name e

-- | Render a comprehension, one loop block, with the environment its body
-- sees: in place, or, past 'pythonMaxBlocks' ("too many statically nested
-- blocks"; comprehensions are inlined into their function since CPython
-- 3.12), as a lambda of its own called on the spot, a fresh code object whose
-- blocks start over (task python-nesting-limits-stress-test). Below the limit
-- the text is unchanged.
comprehensionBlockB :: SEnv -> (SEnv -> String) -> String
comprehensionBlockB env render
  | d + 1 > pythonMaxBlocks = "(lambda: " ++ render env { sBlockDepth = 1 } ++ ")()"
  | otherwise = render env { sBlockDepth = d + 1 }
  where d = sBlockDepth env

-- | Emit a /structural/ condition ('structural') as a plain Python bool
-- expression, rather than the tensor form 'batchedExpr' would give it. The
-- value is a Python bool by construction (a bucket-uniform shape fact), and a
-- Python @if@ should see it as one: @not(x) and not(y)@, not
-- @logical_not(x) & ...@, which would only work by 0-d tensor
-- truthiness. It also keeps the failure mode honest — if this ever runs on
-- something that is secretly per-element, torch raises "Boolean value of Tensor
-- with more than one element is ambiguous" instead of silently picking a branch
-- for the whole bucket.
structuralCond :: SEnv -> IRExpr -> String
structuralCond env e = case e of
  IRUnaryOp OpNot a -> "not(" ++ structuralCond env a ++ ")"
  IROp OpAnd a b    -> "(" ++ structuralCond env a ++ " and " ++ structuralCond env b ++ ")"
  IROp OpOr  a b    -> "(" ++ structuralCond env a ++ " or "  ++ structuralCond env b ++ ")"
  _                 -> batchedExpr env e

-- | Emit an expression as branch-free, elementwise Python. Every conditional is
-- a @torch.where@; math functions and boolean operators are their tensor twins.
batchedExpr :: SEnv -> IRExpr -> String
batchedExpr _env (IRConst v)   = batchedValOrDie v
-- A nullary ADT constructor is referred to by a bare 'IRVar', but the emitted
-- name is a *class*: it never satisfies an @is\<Ctor\>@ predicate and never
-- compares equal to an instance. Instantiate it, exactly as the scalar backend's
-- callableNames does.
batchedExpr env (IRVar name)
  | name `elem` sNullaryCtors env = "(" ++ name ++ ")()"
  | name `elem` sNullaryCalls env = "(" ++ name ++ ")()"
  | otherwise                     = name
batchedExpr env (IROp OpApprox l r) = "isclose(" ++ batchedExpr env l ++ ", " ++ batchedExpr env r ++ ")"
batchedExpr env (IROp OpAnd l r)    = "(" ++ batchedExpr env l ++ " & " ++ batchedExpr env r ++ ")"
batchedExpr env (IROp OpOr l r)     = "(" ++ batchedExpr env l ++ " | " ++ batchedExpr env r ++ ")"
-- OpDiv is gradient-unsafe (division by zero in a masked-away arm yields NaN
-- gradients); route it through the double-where 'safe_div' (design M3).
batchedExpr env (IROp OpDiv l r)    = "safe_div(" ++ batchedExpr env l ++ ", " ++ batchedExpr env r ++ ")"
-- The prefix forms of pythonLibBatched (task batched-int-mult-inverse-no-intdiv):
-- multI's inverse divides under a guard every torch.where arm evaluates.
batchedExpr env (IROp OpIntDiv l r) = "safe_intdiv(" ++ batchedExpr env l ++ ", " ++ batchedExpr env r ++ ")"
batchedExpr env (IROp OpMod l r)    = "safe_mod(" ++ batchedExpr env l ++ ", " ++ batchedExpr env r ++ ")"
batchedExpr env (IROp OpMax l r)    = "elem_max(" ++ batchedExpr env l ++ ", " ++ batchedExpr env r ++ ")"
batchedExpr env (IROp op l r)       = "(" ++ batchedExpr env l ++ " " ++ batchedOp op ++ " " ++ batchedExpr env r ++ ")"
batchedExpr env (IRUnaryOp OpNot e) = "logical_not(" ++ batchedExpr env e ++ ")"
batchedExpr env (IRUnaryOp OpNeg e) = "(-(" ++ batchedExpr env e ++ "))"
batchedExpr env (IRUnaryOp OpExp e) = "torch.exp(astensor(" ++ batchedExpr env e ++ "))"
-- OpLog is gradient-unsafe (log of a non-positive value in a masked-away arm
-- yields NaN gradients); route it through the double-where 'safe_log' (M3).
batchedExpr env (IRUnaryOp OpLog e) = "safe_log(" ++ batchedExpr env e ++ ")"
-- astensor: these are total on tensors but reject a plain Python float, which a
-- fully constant-folded subexpression (e.g. a literal theta scale) can still be.
batchedExpr env (IRUnaryOp OpAbs e) = "torch.abs(astensor(" ++ batchedExpr env e ++ "))"
batchedExpr env (IRUnaryOp OpSign e) = "sign(" ++ batchedExpr env e ++ ")"
-- M4: bucket-uniform (see 'structural'), so this is a plain Python bool at
-- run time, not a per-element mask -- 'isAny' in pythonLibBatched.py.
batchedExpr env (IRUnaryOp OpIsAny e) = "isAny(" ++ batchedExpr env e ++ ")"
-- A plain Python bool, like 'isAny': see the 'IRConformsTo' row of 'structural'.
-- A number literal is parenthesised before the method call
-- (@0.is_floating_point()@ does not parse; 'pyAttrBase').
batchedExpr env (IRConformsTo ITFloat e) =
  let x = batchedExpr env e
  in "(isinstance(" ++ x ++ ", float) or (torch.is_tensor(" ++ x ++ ") and " ++ pyAttrBase x ++ ".is_floating_point()))"
-- A value-to-constant lookup -- @x == k0 ? v0 : x == k1 ? v1 : .. : d@ with
-- constant keys and arms, which is what 'SPLL.IROptimizer.indexOfChain' folds a
-- read-logits network's value-to-slot lookup into for a non-contiguous domain
-- -- is one flat runtime call instead of a select per key: the chain was V
-- @where_anchored@s deep on one line, and CPython refuses a module nested over
-- 200 brackets (task batched-table-domain-lookup-nests-v-deep).
batchedExpr env e
  | isSelectLike e, Just (x, rows, d) <- tableSelect env e = tableSelectCall env x rows d
  where isSelectLike IRSelect{} = True
        isSelectLike IRIf{}     = True
        isSelectLike _          = False
batchedExpr env (IRSelect c t f) = torchWhere env c t f
-- A structural if left in expression position is Python's own lazy
-- conditional expression, not a @torch.where@: its condition is a plain bool
-- and the arm it rules out is often illegal to evaluate at all. 'hoistStructural'
-- lifts every such if to a statement, except inside a 'BMap' body, which is a
-- comprehension element with nowhere to put one. That is exactly where an
-- enumerated neural ADT read lands (task
-- batched-backend-refuses-neural-adt-constants): the map variable is one
-- domain constant, @isNil o@ is structural, and the else arm reads @color o@
-- -- which, through an eager @torch.where@, raised the accessor's mismatch
-- diagnostic on the @Nil@ term.
-- An ANY test in expression position is 'anyIfAssign' as an expression: the
-- arms are thunks, so a Python-bool test runs one and a mask runs both and
-- merges them (@any_cond@), each arm written once.
batchedExpr env (IRIf c t0 f0)
  | Just (e, pos) <- anyTest c
  , let (t, f) = if pos then (t0, f0) else (f0, t0) =
  anyCondName ++ "(isAny(" ++ batchedExpr env e ++ "), (lambda: " ++ batchedExpr env t
  ++ "), (lambda: " ++ batchedExpr env f ++ "))"
batchedExpr env (IRIf c t f)
  | structural env c = "(" ++ batchedExpr env t ++ " if " ++ structuralCond env c
                       ++ " else " ++ batchedExpr env f ++ ")"
  | otherwise        = torchWhere env c t f
-- A fresh random draw (M4): the whole batch's worth at once, shape [_batchN].
-- Both arms of an enclosing select draw independently (see the M4 header
-- comment above 'batchNVar'), so this is correct even under eager both-arm
-- evaluation.
batchedExpr _env (IRSample IRNormal)  = "randn(" ++ batchNVar ++ ")"
batchedExpr _env (IRSample IRUniform) = "rand(" ++ batchNVar ++ ")"
-- A density/cumulative leaf in either space: the log-space one is the native
-- log-pdf/log-cdf ('log_density_*'/'log_cumulative_*' in pythonLibBatched.py),
-- never the log of the linear one, which would underflow in a deep tail.
batchedExpr env (IRDensity d sp e)    = spacePrefix sp ++ "density_" ++ batchedDist d ++ "(" ++ batchedExpr env e ++ ")"
batchedExpr env (IRCumulative d sp e) = spacePrefix sp ++ "cumulative_" ++ batchedDist d ++ "(" ++ batchedExpr env e ++ ")"
-- A call chain: the raw network invocation @net(sym)@ (returning a @[B, n]@
-- logit tensor) or a cross-function read-logits call @readLogits.forward(logits, sample)@
-- (the function name already rewritten to @class.method@ form by the LUT).
-- A split branch ('splitPartialBranches', 'splitGenRecursion'): each arm is a
-- closure re-binding the free variables it reads to their half of the batch.
-- A half of a bucket has the bucket's structure, so a name the enclosing
-- scope holds as structural ('sBound') stays structural inside the arm,
-- unlike an ordinary lambda's parameters.
batchedExpr env e@(IRApply _ _)
  | (IRVar fn, args) <- collectApplyChain e
  , fn == splitBranchName || fn == genBranchName =
      fn ++ "(" ++ intercalate ", " (map armExpr args) ++ ")"
  where
    armExpr a@(IRLambda _ _) = let (names, rest) = unwrapLambdaNames a
                               in "(lambda " ++ intercalate ", " names ++ ": " ++ batchedExpr env rest ++ ")"
    armExpr a = batchedExpr env a
batchedExpr env e@(IRApply _ _) =
  let (fn, args) = collectApplyChain e
  in batchedExpr env fn ++ "(" ++ intercalate ", " (map (batchedExpr env) args) ++ ")"
-- Indexing a @[B, n]@ logit tensor. A constant logit slot is the last-axis
-- select @out[..., i]@ (dim 0 stays the batch); a per-element index (a @[B]@
-- @sample@ tensor) is a batched gather @nn_gather(out, idx)@.
batchedExpr env (IRBuiltin BListIndex [l, IRConst (VInt i)]) =
  "(" ++ batchedExpr env l ++ ")[..., " ++ show i ++ "]"
batchedExpr env (IRBuiltin BListIndex [l, idx]) =
  "nn_gather(" ++ batchedExpr env l ++ ", " ++ batchedExpr env idx ++ ")"
-- A membership test @x in {v0, ..}@ over a scalar enumeration (e.g. \"is the
-- residual @c - a@ a valid digit?\" in MNIST addition). Rendered as an
-- elementwise @[B]@ bool mask via 'is_member', which evaluates @x@ once.
batchedExpr env (IRIsPossible multiVal expr) =
  "is_member(" ++ batchedExpr env expr ++ ", ["
    ++ intercalate ", " (map (batchedValOrDie . valueToIR) (multiValueToValueList multiVal)) ++ "])"
-- The tensor builtins (design ir-tensor-values). 'BTensor' and 'BMap' produce
-- a Python list of [B] tensors: a map's body is arbitrary IR, so it is
-- evaluated once per element, which is how an enumeration unrolls. The
-- vectorization is in the consumers -- 'BReduce' and 'BIndex' stack that list
-- into one [E, B] tensor and run a single kernel, instead of the E-1
-- sequential adds a Python `sum` over tensors performs, or the E-arm
-- torch.where cascade an if-chain read compiles to. That stacking is the
-- "tensor of primitive lowers to a real tensor" specialization; here an
-- element is always a [B] tensor, so it always applies.
--
-- Rank 1 and axis 0 only, as in the scalar backends: the [E, B] stack already
-- spends the one axis torch is given, and the batch is the other.
batchedExpr env (IRBuiltin (BTensor sh) elems)
  | shapeRank sh == 1 = "[" ++ intercalate ", " (map (batchedExpr env) elems) ++ "]"
  | otherwise = error (batchedRankUnsupported "BTensor" (shapeRank sh))
-- The element positions are plain Python ints: an index is the same in every
-- row of the batch, so it needs no batch axis.
batchedExpr _ (IRBuiltin (BIota sh) [])
  | shapeRank sh == 1 = "list(range(" ++ show (shapeNumel sh) ++ "))"
  | otherwise = error (batchedRankUnsupported "BIota" (shapeRank sh))
batchedExpr env (IRBuiltin BMap [IRLambda name body, t]) = comprehensionBlockB env $ \inner ->
  bindIterable ("_it_" ++ name) (batchedExpr env t)
    (\it -> "[" ++ batchedExpr (bindMap inner name t) body ++ " for " ++ name ++ " in " ++ it ++ "]")
-- List map over a bucketed cons spine: the runtime's 'mapList' with the lambda
-- rendered as a Python @lambda@. The binder is per-element ('bindMap' on a
-- non-literal), so a structural test on it is not mistaken for shape.
batchedExpr env e@(IRLambda _ _) =
  let (names, rest) = unwrapLambdaNames e
      env' = env { sBound = filter (`notElem` names) (sBound env) }
  in "(lambda " ++ intercalate ", " names ++ ": " ++ batchedExpr env' { sBlockDepth = 0 } rest ++ ")"
batchedExpr env (IRBuiltin BMapList [IRLambda name body, t]) =
  "mapList(lambda " ++ name ++ ": " ++ batchedExpr (bindMap env { sBlockDepth = 0 } name t) body
    ++ ", " ++ batchedExpr env t ++ ")"
batchedExpr env (IRBuiltin BMapList [f, t]) =
  "mapList(" ++ batchedExpr env f ++ ", " ++ batchedExpr env t ++ ")"
batchedExpr env (IRBuiltin BMap [f, t]) =
  "list(map(" ++ batchedExpr env f ++ ", " ++ batchedExpr env t ++ "))"
batchedExpr env (IRBuiltin (BReduce op 0) [t]) =
  batchedReduceOp op ++ "(" ++ batchedExpr env t ++ ")"
batchedExpr env (IRBuiltin (BIndex 0) [t, k]) =
  "tensor_index(" ++ batchedExpr env t ++ ", " ++ batchedExpr env k ++ ")"
-- Elementwise zip (task categorical-product-ov-fusion). A batched "tensor" is
-- a Python list of [B] tensors, so this is a comprehension over 'zip' and each
-- pair combines with the ordinary batched binary operator -- which broadcasts
-- over the batch axis by itself.
--
-- The loop names are fixed rather than generated: a Python 3 comprehension has
-- its own scope, so a nested 'BZip' (the agreement fusion emits one) shadows
-- safely instead of leaking.
--
-- Restricted to the arithmetic operands, which is the whole set the fusion
-- emits. The rest are refused by name rather than routed through 'batchedOp':
-- 'OpDiv' and the comparisons have bespoke gradient-safe lowerings in the
-- scalar 'IROp' cases above ('safe_div', 'isclose', mask logic), and silently
-- picking the raw operator here would reintroduce exactly the NaN-gradient
-- bug those exist to prevent.
batchedExpr env (IRBuiltin (BZip op) [a, b])
  | op `elem` [OpPlus, OpMult, OpSub] = comprehensionBlockB env $ \_ ->
      bindIterable "_itz" ("zip(" ++ batchedExpr env a ++ ", " ++ batchedExpr env b ++ ")")
        (\it -> "[(_za " ++ batchedOp op ++ " _zb) for _za, _zb in " ++ it ++ "]")
  | otherwise = error ("batched PyTorch codegen: BZip " ++ show op ++ " is not supported; "
                       ++ "only the arithmetic operands (OpPlus, OpMult, OpSub) have a "
                       ++ "gradient-safe elementwise lowering.")
-- Inverse-CDF categorical draw (task neural-categorical-sampler-nests-v-deep):
-- a [B] index tensor from one cumsum over the logit slice.
batchedExpr env (IRBuiltin (BCategoricalIndex start n) [u, w]) =
  "categorical_index(" ++ batchedExpr env u ++ ", " ++ batchedExpr env w ++ ", "
    ++ show start ++ ", " ++ show n ++ ")"
batchedExpr _ (IRBuiltin (BReduce _ ax) _) = error (batchedAxisUnsupported "BReduce" ax)
batchedExpr _ (IRBuiltin (BIndex ax) _) = error (batchedAxisUnsupported "BIndex" ax)
batchedExpr _ e@(IRBuiltin b args) =
  error ("batched PyTorch codegen: malformed tensor builtin " ++ show b ++ " with "
         ++ show (length args) ++ " arguments: " ++ irPrintFlat e)
batchedExpr env (IRLetIn name val body) =
  "((" ++ name ++ " := " ++ batchedExpr env val ++ "), "
  ++ batchedExpr (bindS env name val) body ++ ")[1]"
-- Structure-of-arrays list access (design heterogeneous-batch-inference, M1):
-- the spine is a Python object, uniform across the bucket; the leaves are [B]
-- tensors. These are exactly the scalar backend's forms.
-- Structure-of-arrays list access (design heterogeneous-batch-inference, M1):
-- the spine is a Python object, uniform across the bucket; the leaves are [B]
-- tensors. Either: the same forms the scalar backend emits. The tag test is
-- structural, so it only ever ends up in a Python `if`, never in a
-- torch.where mask.
batchedExpr env (IRConstruct TgTuple [a, b]) = "T(" ++ batchedExpr env a ++ ", " ++ batchedExpr env b ++ ")"
batchedExpr env (IRConstruct TgCons [a, b])  =
  "ConsInferenceList(" ++ batchedExpr env a ++ ", " ++ batchedExpr env b ++ ")"
batchedExpr env (IRConstruct TgLeft [a])     = "Left(" ++ batchedExpr env a ++ ")"
batchedExpr env (IRConstruct TgRight [a])    = "Right(" ++ batchedExpr env a ++ ")"
batchedExpr env (IRDestruct AcFst e)         = "(" ++ batchedExpr env e ++ ")[0]"
batchedExpr env (IRDestruct AcSnd e)         = "(" ++ batchedExpr env e ++ ")[1]"
batchedExpr env (IRDestruct AcHead e)        = "(" ++ batchedExpr env e ++ ")[0]"
batchedExpr env (IRDestruct AcTail e)        = "(" ++ batchedExpr env e ++ ")[1:]"
batchedExpr env (IRDestruct AcFromLeft e)    = "fromLeft(" ++ batchedExpr env e ++ ")"
batchedExpr env (IRDestruct AcFromRight e)   = "fromRight(" ++ batchedExpr env e ++ ")"
batchedExpr env (IRDestruct AcIsLeft e)      = "isinstance(" ++ batchedExpr env e ++ ", Left)"
batchedExpr env (IRDestruct AcIsRight e)     = "isinstance(" ++ batchedExpr env e ++ ", Right)"
batchedExpr env (IRDestruct (AcTheta i) e)   = "(" ++ batchedExpr env e ++ ")[0][" ++ show i ++ "]"
batchedExpr env (IRDestruct (AcSubtree i) e) = "(" ++ batchedExpr env e ++ ")[1][" ++ show i ++ "]"
-- A refusal/error arm has no batched value; emit a NaN poison constant. Usually
-- an enclosing torch.where selects it away (design M3); a poison that survives
-- selection into the output shows up as NaN, caught by the value differential.
-- But not every 'IRError' sits behind a select -- an ADT-valued program's
-- cdf() body is one unconditionally (task batched-adt-cdf-refusal-becomes-nan)
-- -- so 'batchedBlock' additionally routes the top-level return through
-- 'check_result' (pythonLibBatched.py), turning a poison that reaches it
-- unmasked into a raised diagnostic instead of a silent NaN. The poison is a
-- NaN with a payload of its own, so the guard leaves a genuine NaN alone.
batchedExpr _env (IRError _) = "poison()"
batchedExpr _ e = error ("batched PyTorch codegen: unexpected node " ++ irPrintFlat e)

-- | Recognise a select chain that maps one pure scrutinee through a constant
-- table: at least 'tableSelectMinKeys' guards @x == k_i@ against the same @x@,
-- each picking a constant arm @v_i@, falling through to a constant default.
-- Each level is an 'IRSelect' or an 'IRIf' whose guard is not 'structural' --
-- the two forms 'torchWhere' renders (a read-logits body never goes through
-- the select pass, so its chain is still 'IRIf').
-- Keys must be scalar constants of one kind, and arms plus default scalar
-- constants of one kind, so the runtime can build each as one tensor. The
-- scrutinee must be pure: the chain evaluated it once per key, the table call
-- evaluates it once. Shorter chains (a Bool domain, a two-value table) keep
-- their 'where_anchored' form.
tableSelect :: SEnv -> IRExpr -> Maybe (IRExpr, [(IRValue, IRValue)], IRValue)
tableSelect env e0 = do
  (x, rows, d) <- go Nothing e0
  if length rows >= tableSelectMinKeys && isPure x
       && sameKind (map fst rows) && sameKind (d : map snd rows)
    then Just (x, rows, d) else Nothing
  where
    go mx e
      | Just (IROp OpEq a b, IRConst v, rest) <- level e
      , Just (x, k) <- scrutinee a b, maybe True (== x) mx, scalar k, scalar v = do
          (_, rows, d) <- go (Just x) rest
          return (x, (k, v) : rows, d)
    go (Just x) (IRConst d) | scalar d = Just (x, [], d)
    go _ _ = Nothing
    level (IRSelect c t f) = Just (c, t, f)
    level (IRIf c t f) | not (structural env c) = Just (c, t, f)
    level _ = Nothing
    scrutinee a (IRConst k) = Just (a, k)
    scrutinee (IRConst k) b = Just (b, k)
    scrutinee _ _ = Nothing
    scalar (VInt _) = True
    scalar (VBool _) = True
    scalar (VFloat _) = True
    scalar _ = False
    kind (VInt _) = 0 :: Int
    kind (VBool _) = 1
    kind _ = 2
    sameKind vs = all ((== kind (head vs)) . kind) vs

-- | The shortest guard chain 'tableSelect' flattens.
tableSelectMinKeys :: Int
tableSelectMinKeys = 2

-- | @table_select(x, keys, vals, default)@ in pythonLibBatched.py: the first
-- key equal to @x@ picks its value, no match picks the default -- the chain's
-- own semantics, as one broadcast comparison and an argmax.
tableSelectCall :: SEnv -> IRExpr -> [(IRValue, IRValue)] -> IRValue -> String
tableSelectCall env x rows d =
  "table_select(" ++ batchedExpr env x ++ ", " ++ list (map fst rows) ++ ", "
  ++ list (map snd rows) ++ ", " ++ val d ++ ")"
  where
    list vs = "[" ++ intercalate ", " (map val vs) ++ "]"
    val v = fromMaybe (error ("tableSelectCall: no batched form for " ++ show v)) (batchedVal v)

-- | @torch.where@, via the runtime's @where_anchored@: the condition is
-- coerced to a bool tensor ('asmask') so a batch-independent (Python-bool)
-- mask -- e.g. a comparison of two folded constants -- still broadcasts against
-- the tensor arms, and each Python-number arm is made a tensor in the
-- runtime's float64 @DTYPE@ first. A bare @torch.where@ between two Python
-- floats has no dtype anchor and answers in torch's global default, float32,
-- which silently truncated a folded constant carrying the whole answer (task
-- python-codegen-silent-precision-traps).
torchWhere :: SEnv -> IRExpr -> IRExpr -> IRExpr -> String
torchWhere env c t f =
  "where_anchored(" ++ batchedExpr env c ++ ", "
  ++ batchedExpr env t ++ ", " ++ batchedExpr env f ++ ")"

-- | The batched runtime function reducing a tensor axis with each operator.
-- Both stack the axis and run one kernel; see pythonLibBatched.py.
batchedReduceOp :: ReduceOp -> String
batchedReduceOp ROpAdd = "tensor_sum"
batchedReduceOp ROpLogSumExp = "tensor_logsumexp"
-- Task semiring-parametric-marginals scopes the max-product (MAP) semiring's
-- extra probability-mode entry points to the scalar backends only -- named
-- refusal rather than a real tensor_max kernel, matching this backend's other
-- axis/rank refusals (batchedAxisUnsupported/batchedRankUnsupported) in style.
batchedReduceOp ROpMax = error "CodeGenPyTorchBatched: the max-product (MAP) semiring's extra probability entry points are not supported under --batched"

-- | Diagnostics for the tensor ranks and axes this backend does not emit.
batchedRankUnsupported :: String -> Int -> String
batchedRankUnsupported what r =
  what ++ ": only rank-1 tensors are emitted, got rank " ++ show r
       ++ " (the representation admits it; no backend lowers it yet)"

batchedAxisUnsupported :: String -> Int -> String
batchedAxisUnsupported what ax =
  what ++ ": only axis 0 is emitted, got axis " ++ show ax
       ++ " (the representation admits it; no backend lowers it yet)"

batchedOp :: Operand -> String
batchedOp OpPlus        = "+"
batchedOp OpMult        = "*"
batchedOp OpGreaterThan = ">"
batchedOp OpLessThan    = "<"
batchedOp OpDiv         = "/"
batchedOp OpSub         = "-"
batchedOp OpEq          = "=="
batchedOp op            = error ("batched PyTorch codegen: no infix form for " ++ show op)

spacePrefix :: LogSpace -> String
spacePrefix Linear = ""
spacePrefix Log    = "log_"

batchedDist :: Distribution -> String
batchedDist IRNormal  = "normal"
batchedDist IRUniform = "uniform"


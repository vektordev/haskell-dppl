module SPLL.Prelude
  ( ifThenElse
  , injF
  , (#*#)
  , (#/#)
  , (#+#)
  , (#-#)
  , (#<*>#)
  , (#<+>#)
  , (#<->#)
  , negF
  , negIF
  , recipF
  , expF
  , sqrtF
  , letIn
  , var
  , constF
  , constI
  , constB
  , constL
  , (#->#)
  , apply
  , uniform
  , normal
  , bernoulli
  , binomial
  , dice
  , theta
  , subtree
  , cons
  , (#:#)
  , nul
  , isNull
  , lhead
  , ltail
  , tuple
  , tfst
  , tsnd
  , unit
  , left
  , right
  , observe
  , observeBound
  , sisLeft
  , sisRight
  , sfromLeft
  , sfromRight
  , sfromLeftPartial
  , sfromRightPartial
  , (#==#)
  , (#>#)
  , (#<#)
  , (#&&#)
  , (#||#)
  , (#!#)
  , readNN
  , fix
  , compile
  , compileRTyped
  , compileUnoptimized
  , frontEnd
  , typedStages
  , compileStages
  , StageSnapshot(..)
  , StageValue(..)
  , admissionTyped
  , rtypedProgram
  , normalizeAndInfer
  , chainNamedProgram
  , batchedRefusal
  , refusedVariantsReport
  , CodeGenTarget(..)
  , codeGenToLang
  , emitCompiled
  , memoRecursionActive
  , memoRecursionIgnored
  , runGen
  , runProb
  , runInteg
  , runWriteLogits
  , runGenC
  , runProbC
  , runIntegC
  , runGenNamedC
  , runProbNamedC
  , runIntegNamedC
  , withTopKCutoff
  , runWriteLogitsC
  , runWriteLogitsRandC
  , printIfVerbose
  , printIfMoreVerbose
  , pPrintIfVerbose
  , pPrintIfMoreVerbose
  , printStage
  , printStageIR
  , FnMarginals(..)
  , MaskTable(..)
  , marginalReport
  , maskTable
  , renderMarginalReport
  , CompileWarning(..)
  , CorrelatedClass(..)
  , ChartClass(..)
  , warningFunction
  , renderCompileWarning
  , programWarnings
  , compiledWarnings
  , compileWarnings
  ) where

import SPLL.ReservedNames (topKCutoffName, accProbInitName)
import SPLL.Lang.Lang
import SPLL.Lang.Types (makeTypeInfo, GenericValue (..), CompilerError, TypeInfo(..), ADTDecl, FnDecl, spanPretty)
import SPLL.Typing.PType (PType(..))
import qualified SPLL.Typing.RType as R
import SPLL.ObservationMask
import SPLL.MaskVariants
import SPLL.Semiring (mkSemiring)
import SPLL.AutoNeural (validateWriteLogitsGaussian, topLevelWriteLogitsPlan, fitPlanToSupport)
import SPLL.CompileWarnings
import SPLL.IntermediateRepresentation
import SPLL.OptimizerProjection (optimizerConfig)
import SPLL.CompilerConfig
import SPLL.Analysis
import SPLL.Typing.Infer (addModalityInfo, addModalityLaws)
import SPLL.Typing.ModalityInfer (LawTable, Law(..), Justification(..), renderJustification, engineName, callBindingKey)
import qualified Data.Map.Strict as Map
import SPLL.Typing.RInfer (addRTypeInfoAt, addRTypeInfo)
import SPLL.Validator (validateProgram)
import SPLL.CalleeNormalize (normalizeCallees, etaExpandArrowResults)
import SPLL.DrawSinking (sinkEnumerableDraws)
import SPLL.PerValue (validateSignatures, expandPerValue, perValuePlans, checkSignatureTypes, dropSlotProbes, installPerValue)
import IRInterpreter (generateRand, generateDet, generateRandE)
import MockNN (programMockOracle)
import Data.Bifunctor (first)
import SPLL.IRTypeCheck (CheckedIR, checkIR, checkedEnv, passOver, IRTypeError, showIRTypeError)
import SPLL.IR.Neural (oracleSignatures)
import Control.Monad.Random (Rand, RandomGen, evalRand)
import System.Random (mkStdGen)
import SPLL.IRCompiler
import SPLL.IROptimizer (optimizeEnvWith)
import SPLL.IRSelectPass (selectPassEnv)
import SPLL.IRGatherPass (gatherPassEnv)
import SPLL.IRLeafTablePass (leafTablePassEnv)
import SPLL.CodeGenPyTorchBatched (generateFunctionsBatched, generateFunctionsBatchedWith)
import qualified SPLL.CodeGenPyTorch
import qualified SPLL.CodeGenJulia
import Debug.Trace
import Data.Either
import SPLL.Typing.ForwardChaining (annotateProg, FCData, progToFCData)
import SPLL.Typing.Determinism (knownAnchors)
import qualified Data.Set as Set
import Text.PrettyPrint.Annotated.HughesPJClass()
import PrettyPrint (pPrintProg, pPrintIREnv)
import Text.Pretty.Simple (pShow)
import qualified Data.Text.Lazy as TL
import Data.Char (toUpper)
import Data.Maybe (isNothing, isJust, fromMaybe, maybeToList)
import Data.List (find, intercalate, foldl', nub, partition, sortOn, isPrefixOf)

-- | Build an AST node with a blank annotation. All the smart constructors
-- below are annotation-free by construction; the inference passes fill them in.
mkExpr :: ExprF Expr -> Expr
mkExpr = Expr makeTypeInfo

-- Flow control
ifThenElse :: Expr -> Expr -> Expr -> Expr
ifThenElse c t e = mkExpr (IfThenElse c t e)

injF :: String -> [Expr] -> Expr
injF name args = mkExpr (InjF (Named name) args)

--Arithmetic

(#*#) :: Expr -> Expr -> Expr
(#*#) a b = injF "mult" [a, b]
--(#*#) = MultF makeTypeInfo

(#/#) :: Expr -> Expr -> Expr
(#/#) a b = a #*# recipF b

(#+#) :: Expr -> Expr -> Expr
(#+#) a b = injF "plus" [a, b]
--(#+#) = PlusF makeTypeInfo

(#-#) :: Expr -> Expr -> Expr
(#-#) a b = a #+# negF b

(#<*>#) :: Expr -> Expr -> Expr
(#<*>#) a b = injF "multI" [a, b]

(#<+>#) :: Expr -> Expr -> Expr
(#<+>#) a b = injF "plusI" [a, b]

(#<->#) :: Expr -> Expr -> Expr
(#<->#) a b = a #<+># negIF b

negF :: Expr -> Expr
negF x = injF "neg" [x]

negIF :: Expr -> Expr
negIF x = injF "negI" [x]

recipF :: Expr -> Expr
recipF x = injF "recip" [x]

expF :: Expr -> Expr
expF x = injF "exp" [x]

sqrtF :: Expr -> Expr
sqrtF x = injF "sqrt" [x]

-- Variables

letIn :: String -> Expr -> Expr -> Expr
-- We can not infer probabilities on letIns. So we rewrite them as lambdas
letIn s val body = apply (s #-># body) val

var :: String -> Expr
var n = mkExpr (Var n)

constF :: Double -> Expr
constF x = mkExpr (Constant (VFloat x))

constI :: Int -> Expr
constI x = mkExpr (Constant (VInt x))

constB :: Bool -> Expr
constB x = mkExpr (Constant (VBool x))

constL :: [Value] -> Expr
constL lst = mkExpr (Constant (constructVList lst))

(#->#) :: String -> Expr -> Expr
(#->#) n b = mkExpr (Lambda n b)

apply :: Expr -> Expr -> Expr
apply f x = mkExpr (Apply f x)

-- Distributions

-- Distributions are prelude primitives: nullary named leaves bound to a primitive
-- generator, represented as reserved-name Vars rather than dedicated constructors.
uniform :: Expr
uniform = mkExpr (Var "Uniform")

normal :: Expr
normal = mkExpr (Var "Normal")

bernoulli :: Double -> Expr
bernoulli p = uniform #<# constF p

binomial :: Int -> Double -> Expr
-- | A sum of @n@ independent Bernoulli(@p@) indicators. @n <= 0@ is the constant 0.
binomial n _ | n <= 0 = constI 0
binomial n p = ifThenElse (bernoulli p) (constI 1) (constI 0) #+# binomial (n-1) p

dice :: Int -> Expr
dice 1 = constI 1
dice sides = ifThenElse (bernoulli (1/fromIntegral sides)) (constI sides)  (dice (sides-1))

-- Parameters

theta :: Expr -> Int -> Expr
theta e i = mkExpr (ThetaI e i)

subtree :: Expr -> Int -> Expr
subtree e i = mkExpr (Subtree e i)

-- Product Types

cons :: Expr -> Expr -> Expr
cons h t = injF "Cons" [h, t]

(#:#) :: Expr -> Expr -> Expr
(#:#) = cons

nul :: Expr
nul = mkExpr (Constant (constructVList []))

isNull :: Expr -> Expr
isNull e = injF "isNull" [e]

lhead :: Expr -> Expr
lhead x = injF "head" [x]

ltail :: Expr -> Expr
ltail x = injF "tail" [x]

tuple :: Expr -> Expr -> Expr
tuple a b = injF "TCons" [a, b]

tfst :: Expr -> Expr
tfst x = injF "fst" [x]

tsnd :: Expr -> Expr
tsnd x = injF "snd" [x]

-- Unit type

unit :: Expr
unit = mkExpr (Constant VUnit)

-- Sum types

left :: Expr -> Expr
left x = injF "left" [x]

right :: Expr -> Expr
right x = injF "right" [x]

-- | @observe binder base pred@ -- the desugaring of the surface @observe@
-- primitive (design mar-sum-types-observe): @observe base pred@ has type
-- @a -> (a -> Bool) -> Maybe a@ and yields @Just base@ where the predicate
-- holds, @Nothing@ where it does not. @Maybe a@ is @Either () a@ with the
-- Haskell-side convention @Just x = right x@, @Nothing = left ()@
-- (observe-partials-umbrella N3).
--
-- The binder is not cosmetic: @base@ occurs twice in the result (once under the
-- predicate, once as the payload), and a probabilistic @base@ spliced in twice
-- would be two independent draws rather than one observed value. Callers supply
-- a fresh name (the parser uses 'demandUniqueNumber').
observe :: String -> Expr -> Expr -> Expr
observe binder base predicate = observeBound binder base (apply predicate (var binder))

-- | 'observe' with the predicate already applied to the binder -- i.e. the
-- beta-reduced form @let binder = base in if cond then right binder else
-- left ()@, where @cond@ mentions @binder@ directly. Inference can invert such
-- a condition onto the binding, which it cannot do through an unreduced
-- @Apply (Lambda ...)@; see 'SPLL.Parser.pObserve'.
observeBound :: String -> Expr -> Expr -> Expr
observeBound binder base cond =
  letIn binder base (ifThenElse cond (right (var binder)) (left unit))

sisLeft :: Expr -> Expr
sisLeft x = injF "isLeft" [x]

sisRight :: Expr -> Expr
sisRight x = injF "isRight" [x]

sfromLeft :: Expr -> Expr
sfromLeft x = injF "fromLeft" [x]

sfromRight :: Expr -> Expr
sfromRight x = injF "fromRight" [x]

-- Partial (crash-on-mismatch) extractors, used only by the `let left a = ...`/
-- `let right b = ...` letIn-destructuring sugar (Parser.letInDestructor), which
-- is always guarded by construction (the pattern dictates which side is taken)
-- and is a distinct feature from the total, Maybe-returning `fromLeft`/`fromRight`.
sfromLeftPartial :: Expr -> Expr
sfromLeftPartial x = injF "fromLeftPartial" [x]

sfromRightPartial :: Expr -> Expr
sfromRightPartial x = injF "fromRightPartial" [x]

-- Boolean Algebra
(#==#) :: Expr -> Expr -> Expr
(#==#) a b = injF "eq" [a, b]

(#>#) :: Expr -> Expr -> Expr
(#>#) a b = injF "gt" [a, b]

(#<#) :: Expr -> Expr -> Expr
(#<#) a b = injF "lt" [a, b]

(#&&#) :: Expr -> Expr -> Expr
(#&&#) a b = injF "and" [a, b]

(#||#) :: Expr -> Expr -> Expr
(#||#) a b = injF "or" [a, b]

(#!#) :: Expr -> Expr
(#!#) x = mkExpr (InjF (Named "not") [x])

-- Other

readNN :: String -> Expr -> Expr 
readNN n e = mkExpr (ReadNN n e)

-- This is a Z-Combinator
-- TODO: Our typesystem is not ready for that yet 
fix :: Expr
fix = "f" #->#
  apply ("u" #-># apply (var "f") ("n" #-># apply (apply (var "u") (var "u")) (var "n")))
    ("v" #-># apply (var "f") ("n" #-># apply (apply (var "v") (var "v")) (var "n")))


-- | Settle every neural declaration's output annotation into the one resolved
-- 'MultiValue' its consumers read ('resolveNeuralAnnotation'): no @of@ is
-- @of _@, and each @_@ is auto-derived in place. Done once, before anything
-- reads an annotation, so the plan engine's layout and Analysis's enumeration
-- tag cannot disagree, and a placeholder auto-derivation refuses (an @Int@ or
-- @Symbol@ slot, a recursive type with no depth) is a diagnostic here rather
-- than an uncaught 'error' wherever the plan happens to be forced first (task
-- of-annotation-and-auto-derived-enumeration-divergence).
resolveNeuralDecls :: Program -> Either CompilerError Program
resolveNeuralDecls p = do
  resolved <- mapM resolveOne (neurals p)
  return p{neurals = resolved}
  where
    resolveOne decl@(name, ty, _) = case resolveNeuralAnnotation (adts p) (writeLogitsDecls p) decl of
      Right mv -> Right (name, ty, Just mv)
      Left err -> Left ("Compiler Error: " ++ err)

compile :: CompilerConfig -> Program -> Either CompilerError CheckedIR
compile conf p0 = evalStaged (frontEndS conf p0 >>= compileRTypedS conf)

-- | 'compile', keeping every stage's output: the programs and environments
-- @-d@ prints, in pipeline order, under the same labels. A stage that does
-- not fire (callee normalisation, draw sinking, the select pass outside
-- batched mode) is absent, as it is from the dump. On a refusal the list holds
-- every stage that completed before it. Read by the stage-diff driver
-- ("SPLL.StageDiff"); since 'compile' is this function's second component,
-- the snapshots are the compile's own intermediates, not a re-derivation.
compileStages :: CompilerConfig -> Program -> ([StageSnapshot], Either CompilerError IREnv)
compileStages conf p0 = fmap (fmap checkedEnv) (runStaged (frontEndS conf p0 >>= compileRTypedS conf))

-- | One stage's output, as 'compileStages' records it.
data StageSnapshot = StageSnapshot { snapLabel :: String, snapValue :: StageValue }

data StageValue
  = StageProgram Program
    -- ^ An annotated AST stage.
  | StageTyped Program LawTable
    -- ^ The modality stage: the typed program and its per-node laws.
  | StageIR IREnv
    -- ^ An IR stage.

-- | 'Either' that also collects 'StageSnapshot's, and keeps them on a 'Left'.
-- Its bind matches the 'Either' as strictly as 'Either''s own does, so the
-- @-d@ traces fire in the order they always have.
newtype Staged a = Staged ([StageSnapshot], Either CompilerError a)

instance Functor Staged where
  fmap f (Staged (w, r)) = Staged (w, fmap f r)

instance Applicative Staged where
  pure x = Staged ([], Right x)
  sf <*> sx = sf >>= \f -> fmap f sx

instance Monad Staged where
  Staged (w, Left e) >>= _ = Staged (w, Left e)
  Staged (w, Right a) >>= k = let Staged (w', r) = k a in Staged (w ++ w', r)

runStaged :: Staged a -> ([StageSnapshot], Either CompilerError a)
runStaged (Staged x) = x

evalStaged :: Staged a -> Either CompilerError a
evalStaged = snd . runStaged

liftE :: Either CompilerError a -> Staged a
liftE r = Staged ([], r)

record :: String -> StageValue -> Staged ()
record label v = Staged ([StageSnapshot label v], Right ())

-- | 'printStage', and the snapshot of the same program.
stage :: CompilerConfig -> String -> Program -> Staged ()
stage conf label prog = liftE (printStage conf label prog) >> record label (StageProgram prog)

stageIR :: CompilerConfig -> String -> IREnv -> Staged ()
stageIR conf label ir = liftE (printStageIR conf label ir) >> record label (StageIR ir)

-- | 'compile' up to and including RType inference: validation, neural
-- annotation resolution, callee normalisation, RInfer.
frontEnd :: CompilerConfig -> Program -> Either CompilerError Program
frontEnd conf = evalStaged . frontEndS conf

frontEndS :: CompilerConfig -> Program -> Staged Program
frontEndS conf p0 = do
  liftE (validateProgram p0)
  liftE (validateSignatures p0)
  -- Per-value queries (task per-value-query-over-enumerated-slot): a function
  -- whose signature marks a result slot Enumerated gets its helper
  -- definitions here, before anything is inferred, so they are typed and
  -- compiled like any other definition. See "SPLL.PerValue".
  p <- expandPerValue (isNothing (topKThreshold conf)) <$> liftE (resolveNeuralDecls p0)
  printIfVerbose conf "=== Parsed Program ==="
  pPrintIfMoreVerbose conf p
  printIfVerbose conf (pPrintProg p)
  stage conf "After Parsing (no annotations)" p

  -- Callee normalisation (task modality-arrow-apply-crashes): resolve a
  -- function *value* in callee position back to the lambda literal it denotes,
  -- and distribute an application over an `if` that chooses between two of
  -- them. Probability mode inverts an observation through the callee's body, so
  -- it needs a lambda forward chaining can name; a tuple-projected, list-taken
  -- or if-selected lambda has none, and crashed the compiler (or, for a
  -- randomly selected one, multiplied a branch weight by a closure at runtime).
  -- Purely syntactic, so it runs here, on the unannotated program: every node
  -- it builds is annotated by the stages below like any other.
  normalized <- case normalizeCallees p of
    Nothing -> return p
    Just rewritten -> do
      printIfMoreVerbose conf "\n=== Callee normalisation rewrote the program ==="
      stage conf "After Callee Normalization" rewritten
      return rewritten

  -- RType inference now runs first, directly on the freshly parsed program --
  -- it needs no chain names or enum tags (SPLL.Typing.RInfer reads only the
  -- Expr shape and PredefinedFunctions' contracts). Running it here, rather
  -- than after enum annotation/forward chaining as before, means: (1) ill-typed
  -- programs (e.g. fromRightPartial applied to a non-Either value) are rejected
  -- before discretesTags forward-evaluates any InjF application and can hit a
  -- partial-function crash on genuinely ill-typed input; (2) every later pass
  -- -- enum annotation, forward chaining, the modality pass -- sees real RType
  -- instead of NotSetYet, in case any of them can make use of it.
  rtyped0 <- liftE (addRTypeInfoAt (verbose conf) normalized)
  -- A declaration whose result is still a function past its parameters
  -- (`main = if Uniform < 0.5 then f else g`) is eta-expanded into the
  -- `main x = (if ..) x` a user would write, then normalised and inferred
  -- again (task arrow-result-main-entry-points). Type-directed, so it needs
  -- the first inference's arities; see 'etaExpandArrowResults'.
  rtyped <- case etaExpandArrowResults rtyped0 (untypedOf rtyped0) of
    Nothing -> return rtyped0
    Just expanded -> do
      let renormalized = fromMaybe expanded (normalizeCallees expanded)
      printIfMoreVerbose conf "\n=== Arrow-result eta expansion rewrote the program ==="
      stage conf "After Arrow-Result Eta Expansion" renormalized
      liftE (addRTypeInfoAt (verbose conf) renormalized)
  printIfMoreVerbose conf "\n=== RType-inferred Program ==="
  pPrintIfMoreVerbose conf rtyped
  stage conf "After RType Inference" rtyped
  return rtyped

-- | 'compile' from the post-RInfer seam onwards: enum annotation, chain naming,
-- the modality pass, IR compilation, the select pass and
-- the optimizer.
--
-- Split out because a **pruned** program (design
-- @witnessed-per-query-capability@; 'SPLL.ObservationMask.pruneObservation')
-- enters the pipeline exactly here — it carries the RTypes its holes were built
-- from, and it cannot re-enter at the top, since 'validateProgram' forbids the
-- @Constant VAny@ the hole is spelled with. Everything below runs on it
-- unchanged, which is the design's central claim.
compileRTyped :: CompilerConfig -> Program -> Either CompilerError CheckedIR
compileRTyped conf = evalStaged . compileRTypedS conf

compileRTypedS :: CompilerConfig -> Program -> Staged CheckedIR
compileRTypedS conf rtypedWithSigs = do
  -- Signatures are consumed here: checked against the inferred types, and
  -- each per-value function planned. Cleared before compiling, so the
  -- per-mask variants, which re-enter this function with a pruned program,
  -- never plan a per-value function again.
  liftE (checkSignatureTypes rtypedWithSigs)
  let perValue = perValuePlans conf rtypedWithSigs
      rtyped = (dropSlotProbes rtypedWithSigs) { signatures = [] }
  unoptimized <- irUnoptimizedS conf rtyped
  stageIR conf "After IR Compilation (pre-optimization)" unoptimized
  -- The per-value bodies are installed after branch-count stripping, because
  -- they are built for the result encoding the point queries end up with.
  let stripped = installPerValue conf perValue
                   (if countBranches conf then unoptimized else stripBranchCount unoptimized)

  -- Batched mode (design pytorch-tensorizer): retag elementwise-eligible ifs to
  -- selects before the optimizer, which would otherwise fold the conditionals
  -- away and obscure the transformation. Runs only under --batched; in M1 it is
  -- a scalar no-op, so the default pipeline is byte-identical.
  --
  -- A separate tensor-lowering stage used to sit here, rewriting the enum-sum
  -- family into 'BReduce'/'BMap'/'BTensor' (design ir-tensor-values). Task
  -- retire-irenumsum deleted the family, and 'SPLL.Semiring' now builds that
  -- form directly, so there is nothing left to lower and the stage is gone.
  --
  -- The handover (design ir-package-boundary, C3): the IR is checked once,
  -- here, the last frontend stage that writes it. The select pass, the
  -- optimizer, the batched post-passes and the backends accept only a
  -- 'CheckedIR'. IR the checker rejects is a compile error.
  checkedStripped <- liftE (first (irContractViolation "after IR compilation")
                              (checkIR (oracleSignatures (programMockOracle rtyped)) stripped))
  let selected = if batched conf then selectPassEnv checkedStripped else checkedStripped
  stageIR conf "After Select Pass" (checkedEnv selected)

  let optimized = optimizeEnvWith (optimizerConfig conf) (Set.fromList [n | (n, _, _) <- neurals rtyped]) selected
      -- Batched only: a one-hot sum reading a logit tensor at a contiguous
      -- key range becomes one guarded gather (task
      -- batched-mask-variant-neural-read-nests-v-deep). After the optimizer,
      -- so it sees the chains in their final form.
      -- Batched only, likewise after the optimizer: a neural leaf decode an
      -- enumeration loop re-evaluates once per world becomes one table read
      -- (task batched-enumeration-rereads-neural-leaf-per-world).
      compiled = if batched conf
                   then leafTablePassEnv (Set.fromList [n | (n, _, _) <- neurals rtyped]) (gatherPassEnv optimized)
                   else optimized
  printIfVerbose conf "\n=== Compiled Program ==="
  pPrintIfMoreVerbose conf (checkedEnv compiled)
  printIfVerbose conf (pPrintIREnv (checkedEnv compiled))
  stageIR conf "After Optimization" (checkedEnv compiled)
  return compiled

-- | IR compilation of an RType-inferred program, before the optimizer: the
-- typed stages, 'envToIRUnoptimized', and the per-mask inference variants
-- with their dispatchers (task per-mask-variants-by-pruning), spliced in here
-- so they go through every later pass like any other group.
irUnoptimized :: CompilerConfig -> Program -> Either CompilerError IREnv
irUnoptimized conf = evalStaged . irUnoptimizedS conf

irUnoptimizedS :: CompilerConfig -> Program -> Staged IREnv
irUnoptimizedS conf rtypedWithProbes = do
  let rtyped = dropSlotProbes rtypedWithProbes
  (annotated, fcData, laws) <- typedStagesS conf rtyped
  baseIR <- liftE (envToIRUnoptimized conf fcData laws annotated)
  return (withMaskVariants conf rtyped baseIR)

-- | 'compile' stopped before the select pass and the optimizer: the IR exactly
-- as IR compilation produced it. For tests that pin the compiled IR itself
-- (the all-concrete body under a mask dispatcher is today's body, byte for
-- byte), which the optimizer would otherwise rewrite.
compileUnoptimized :: CompilerConfig -> Program -> Either CompilerError IREnv
compileUnoptimized conf p = frontEnd conf p >>= irUnoptimized conf

-- | The program exactly as 'envToIRUnoptimized' receives it: every annotation
-- IRCompiler dispatches on, @pType@ included, plus the forward-chaining
-- certificate and the modality engine's per-node laws. The admission-totality
-- oracle reads its verdicts here ('admissionTyped'), so it can never read a
-- different program from the one the variant gate reads.
typedStages :: CompilerConfig -> Program -> Either CompilerError (Program, FCData, LawTable)
typedStages conf = evalStaged . typedStagesS conf

typedStagesS :: CompilerConfig -> Program -> Staged (Program, FCData, LawTable)
typedStagesS conf rtyped = do
  let enumAnnotated = annotateEnumsProg rtyped
  printIfMoreVerbose conf "\n=== Annotated Program (1) ==="
  pPrintIfMoreVerbose conf enumAnnotated
  stage conf "After Enum Annotation" enumAnnotated

  -- Draw sinking (task shared-enumerated-latent-loses-per-slot-factorization):
  -- move each enumerable `draw` down into the one InjF operand that reads it,
  -- so stacked draws that only a shared latent ties together are enumerated
  -- per operand rather than jointly. It needs the DiscreteValues tags just
  -- computed to know which bindings are enumerable, and the moved bindings'
  -- new nodes carry none, so a rewritten program is annotated again.
  preAnnotated <- case sinkEnumerableDraws enumAnnotated of
    Nothing -> return enumAnnotated
    Just sunk -> do
      let reannotated = annotateEnumsProg sunk
      stage conf "After Draw Sinking" reannotated
      return reannotated

  let forwardChained = annotateProg preAnnotated
  printIfMoreVerbose conf "\n=== Chain named Program ==="
  pPrintIfMoreVerbose conf forwardChained
  stage conf "After Forward Chaining (chain names)" forwardChained

  -- Stage 1 of the modality pipeline (modality-typesystem-port §4): the forward
  -- determinism dataflow whose known-anchor set ForwardChaining will consume in
  -- place of its Constant-only approximation (the wiring is milestone 3). It
  -- slots here, after chain naming and before the modality pass, per the §4 order.
  let anchors = knownAnchors forwardChained
  printIfMoreVerbose conf ("\n=== Determinism (known anchors) ===\n"
                            ++ unwords (Set.toList anchors))

  -- Stage 2 of the modality pipeline (modality-split-forwardchaining): the
  -- ForwardChaining certificate is built ONCE, inside addModalityInfo -- from
  -- the already-RType'd, chain-named program, feeding the modality pass, which
  -- consults its witnessed-binding verdict for the let rule
  -- (modality-witnessed-inference, milestone 2). The same FCData is returned
  -- here and threaded to IR codegen, whose enumeration predicate reads
  -- 'SPLL.Analysis.isConditional' off it directly.
  (typed, fcData, laws) <- liftE (addModalityLaws forwardChained)
  printIfMoreVerbose conf "\n=== Typed Program ==="
  pPrintIfMoreVerbose conf typed
  liftE (printStageWith (lawColumn laws) conf "After Modality Inference (PType)" typed)
  record "After Modality Inference (PType)" (StageTyped typed laws)
  printIfVerbose conf (engineReport typed laws)

  return (typed, fcData, laws)

-- | The fully annotated program 'compile' hands to IR compilation, without
-- compiling it: the modality engine's verdicts, read where IRCompiler reads
-- them. A top-level binding whose own @pType@ is one of the four admitted
-- rungs gets a probability and an integrate function, and a 'Bottom' one gets
-- only @generate@ (see 'envToIRUnoptimized'). Used by the admission-totality
-- fuzz oracle (task @admission-totality-property@), which has to know what was
-- admitted even when the compile it is checking crashes.
admissionTyped :: CompilerConfig -> Program -> Either CompilerError Program
admissionTyped conf p = frontEnd conf p >>= fmap (\(t, _, _) -> t) . typedStages conf

-- | Would batched mode (@--batched@) take this program? 'Nothing' if it would,
-- @Just diag@ otherwise, carrying the same diagnostic the batched backend would
-- have refused with.
--
-- This is the fragment guard ('SPLL.CodeGenPyTorchBatched.batchedGuard' +
-- @checkCallGraph@ + @hasGenCycle@) run *ahead of* a decision to batch, so a
-- user compiling normally can be told whether flipping @--batched@ would work
-- instead of finding out by trying it (task
-- @batched-scalar-mode-eligibility-warning@). It re-runs the whole pipeline
-- with @batched = True@ — the select pass changes which 'IRIf's are 'IRSelect's,
-- and the guard reads exactly that — so it is not free, which is why the CLI
-- only asks for it under @-v@.
--
-- The re-compile is silenced ('verbose', 'showIntermediates' and 'optStats'
-- forced off): the caller has just compiled this program for real and must not
-- see every stage dumped a second time.
--
-- Note the diagnostic names the *first* offending construct the guard walk
-- finds, not all of them: fixing it may reveal more behind it. That is the
-- deliberate scope (review 2026-08-28) — reporting all offenders is a different
-- traversal, and the guard's contract is refusal, not enumeration.
batchedRefusal :: CompilerConfig -> Program -> Maybe CompilerError
batchedRefusal conf p =
  case compile quiet p >>= generateFunctionsBatched True of
    Left err -> Just err
    Right _  -> Nothing
  where
    quiet = conf{batched = True, verbose = 0, showIntermediates = False, optStats = False}

-- | Under @-v@ (task verbose-compile-omits-refused-variant-reasons): every
-- variant the compile left out, per function group, with the reason recorded
-- for it. Read from the final groups -- after 'PerValue' install, which can add
-- a @prob@ refusal -- so it lists exactly what a query would be told by
-- 'missingVariant'.
--
-- Three kinds of absence are kept apart:
--
-- * a refusal recorded in 'refusedVariants' (an engine refused the shape, or
--   modality inference typed the variant intractable and named where): its
--   'showRefusal' text;
-- * a variant switched off by @--noGenerate@/@--noProbability@/@--noIntegrate@:
--   the flag, since there is no recorded reason;
-- * a top-level function's @gen@/@prob@/@integ@ absent with neither: said so,
--   rather than silently omitted.
--
-- Groups that are not one of the program's top-level names are labelled: a
-- per-mask variant names the function it belongs to, anything else is marked
-- internal (per-value helpers, extra-semiring groups, generated neural
-- functions).
refusedVariantsReport :: CompilerConfig -> Program -> CheckedIR -> String
refusedVariantsReport conf prog compiled =
  unlines ("=== Refused variants ===" : if null rows then ["  none: every variant was compiled"] else concat rows)
  where
    IREnv groups _ _ = checkedEnv compiled
    userNames = map fst (functions prog)
    rows = [ renderRow (groupLabel g) lbl why | g <- groups, (lbl, why) <- absences g ]
    width = maximum (0 : [ length lbl | g <- groups, (lbl, _) <- absences g ])
    renderRow name lbl why = case lines why of
      (l : ls) -> ("  " ++ name ++ ": " ++ pad lbl ++ "  " ++ l)
                  : [ replicate (length name + 6 + width) ' ' ++ l' | l' <- ls ]
      [] -> ["  " ++ name ++ ": " ++ lbl]
    pad lbl = lbl ++ replicate (width - length lbl) ' '
    groupLabel g = case maskVariantOf g of
      Just f -> groupName g ++ " (per-mask variant of " ++ f ++ ")"
      Nothing | groupName g `elem` userNames -> groupName g
              | otherwise -> groupName g ++ " (internal)"
    absences g =
      [ (lbl, showRefusal r) | (lbl, r) <- refusedVariants g ]
      ++ [ (lbl, why)
         | (lbl, present, flag, flagName) <-
             [ ("gen", isJust (genFun g), noGenerate conf, "--noGenerate")
             , ("prob", isJust (probFun g), noProbability conf, "--noProbability")
             , ("integ", isJust (integFun g), noIntegrate conf, "--noIntegrate") ]
         , not present, isNothing (lookup lbl (refusedVariants g))
         , Just why <- [unrecorded g flag flagName] ]
    unrecorded g flag flagName
      | flag = Just ("suppressed by " ++ flagName ++ " (not an engine refusal)")
      | groupName g `elem` userNames, isNothing (maskVariantOf g) = Just "absent, no reason recorded"
      | otherwise = Nothing

-- | The compile error for IR the checker rejected at the handover. A frontend
-- bug, not a user error, so the text says so.
irContractViolation :: String -> IRTypeError -> CompilerError
irContractViolation when err =
  "internal compiler error: the IR " ++ when ++ " violates the IR contract (design ir-package-boundary):\n"
  ++ showIRTypeError err

-- | A backend 'codeGenToLang' emits source for.
data CodeGenTarget = TargetPython | TargetJulia deriving (Show, Eq, Enum, Bounded)

-- | The CLI's @compile@ subcommand: compile, then emit the target's source, as
-- one string. @truncOut@ is the CLI's truncation flag (the backends' "emit the
-- full runtime" argument is its negation). Python under @batched conf@ goes to
-- the batched emitter, which may refuse; the scalar backends first refuse a
-- program whose IR still holds an @ANY@ they cannot emit
-- ('anyExceptCodegenRefusal').
--
-- Library code rather than part of @app/Main.hs@ so that the fuzz
-- crash-freedom properties drive the path the CLI takes, guard included.
codeGenToLang :: CodeGenTarget -> Bool -> CompilerConfig -> Program -> Either CompilerError String
codeGenToLang target truncOut conf prog = compile conf prog >>= emitCompiled target truncOut conf

-- | The emitting half of 'codeGenToLang', for an 'IREnv' already compiled under
-- @conf@. Pure string building: it needs no Python or Julia installed.
emitCompiled :: CodeGenTarget -> Bool -> CompilerConfig -> CheckedIR -> Either CompilerError String
emitCompiled target truncOut conf compiled = case target of
  TargetPython
    | batched conf -> intercalate "\n" <$> generateFunctionsBatchedWith memo (not truncOut) compiled
    | otherwise    -> do
        anyExceptCodegenRefusal "Python" (checkedEnv compiled)
        Right $ intercalate "\n" (SPLL.CodeGenPyTorch.generateFunctionsWith memo (not truncOut) compiled)
  TargetJulia -> do
    anyExceptCodegenRefusal "Julia" (checkedEnv compiled)
    Right $ intercalate "\n" (SPLL.CodeGenJulia.generateFunctions compiled)

  where memo = memoRecursionActive conf

-- | Whether the Python backends emit the recursion memo
-- ('CompilerConfig.memoRecursion'): requested, and not under topK, whose
-- accumulated probability makes a call's answer depend on the path to it.
memoRecursionActive :: CompilerConfig -> Bool
memoRecursionActive conf = memoRecursion conf && isNothing (topKThreshold conf)

-- | Why a requested @--memoRecursion@ is not in effect for this target, if it
-- is not: the note the CLI prints as a compile warning.
memoRecursionIgnored :: CodeGenTarget -> CompilerConfig -> Maybe String
memoRecursionIgnored target conf
  | not (memoRecursion conf) = Nothing
  | TargetJulia <- target = Just "Warning: --memoRecursion is ignored by the Julia backend; recursive probability calls are not memoised."
  | isJust (topKThreshold conf) = Just "Warning: --memoRecursion is ignored under --topKCutoff: a call's pruned probability depends on the path to it, so it cannot be shared."
  | otherwise = Nothing

runGen :: (RandomGen g) => CompilerConfig -> Program -> [IRValue] -> Either CompilerError (Rand g IRValue)
runGen _ p _ | isLeft (validateProgram p) = fmap (error "Impossible case") (validateProgram p)
runGen conf p args = do
  compiled <- compile conf p
  Right $ runGenC p compiled args

runProb :: CompilerConfig -> Program -> [IRValue] -> IRValue -> Either CompilerError IRValue
runProb _ p _ _ | isLeft (validateProgram p) = fmap (error "Impossible case") (validateProgram p)
runProb conf p args x = do
  compiled <- compile conf p
  runProbC p compiled args x

runInteg :: CompilerConfig -> Program -> [IRValue] -> IRValue -> Either CompilerError IRValue
runInteg _ p _ _ | isLeft (validateProgram p) = fmap (error "Impossible case") (validateProgram p)
runInteg conf p args sample = do
  compiled <- compile conf p
  runIntegC p compiled args sample

-- | Run the writeLogits function of the named function group (e.g. "decA_auto" for a
-- read-logits declaration `decA :: Symbol -> ...`).
-- outerArgs mirrors main's outer parameter list: pass one IRValue per outer lambda in main,
-- or an empty list for closed-form programs with no outer parameters.
runWriteLogits :: CompilerConfig -> Program -> String -> [IRValue] -> Either CompilerError IRValue
runWriteLogits _ p _ _ | isLeft (validateProgram p) = fmap (error "Impossible case") (validateProgram p)
runWriteLogits conf p target outerArgs = do
  compiled <- compile conf p
  runWriteLogitsC p compiled target outerArgs

-- Variants of the run* functions that take an already-compiled IREnv, so that
-- callers issuing many queries against the same program pay for compilation once.

runGenC :: (RandomGen g) => Program -> CheckedIR -> [IRValue] -> Rand g IRValue
runGenC p compiled = runGenNamedC p compiled "main"

runProbC :: Program -> CheckedIR -> [IRValue] -> IRValue -> Either CompilerError IRValue
runProbC p compiled = runProbNamedC p compiled "main"

-- | Like 'runGenC'/'runProbC'/'runIntegC', but selects the compiled function
-- group by name instead of always using @main@. Every top-level definition is
-- compiled into its own 'IRFunGroup' keyed by its name, so these drive any
-- definition directly -- used by the showcase drift guard to freeze the
-- behaviour of individual documented definitions, not just @main@.
runGenNamedC :: (RandomGen g) => Program -> CheckedIR -> String -> [IRValue] -> Rand g IRValue
runGenNamedC p compiled name args =
  case genFun (lookupIREnv name (checkedEnv compiled)) of
    Just (gen, _) -> generateRand (programMockOracle p) compiled (map IRConst args) gen
    -- Unlike the prob/integ runners there is no error channel in the return
    -- type to report this through.
    Nothing -> error (missingVariant "generate" "gen" (lookupIREnv name (checkedEnv compiled)))

runProbNamedC :: Program -> CheckedIR -> String -> [IRValue] -> IRValue -> Either CompilerError IRValue
runProbNamedC p compiled name args x =
  case probFun (lookupIREnv name (checkedEnv compiled)) of
    Nothing -> Left (missingVariant "probability" "prob" (lookupIREnv name (checkedEnv compiled)))
    Just (prob, _) -> generateDet (programMockOracle p) compiled (map IRConst args') prob
      -- topK-compiled prob functions take an accumulated-probability parameter
      -- right after the sample; seed it with the semiring's multiplicative
      -- identity at the query root -- linear 1.0, or log-space 0.0. Hardcoding
      -- 1.0 here silently discarded all probability mass under logSpace, since
      -- the compiled cutoff comparisons expect a log-space accumulator
      -- (task topk-logspace-unsound).
      -- The runtime cutoff follows it, read from the env's TOP_K_CUTOFF (the
      -- compiled-in default, or whatever 'withTopKCutoff' set).
      where args' = case topKCutoff compiled of
              Just cutoff -> x : accProbInit compiled : cutoff : args
              Nothing     -> x : args

-- The IRCompiler emits the TOP_K_CUTOFF constant iff topKThreshold was set,
-- so a compiled IREnv carries its own marker for the extra acc_prob and
-- top_k_cutoff parameters, and the cutoff value to pass for the latter.
topKCutoff :: CheckedIR -> Maybe IRValue
topKCutoff checked = lookup topKCutoffName (envConsts (checkedEnv checked))

envConsts :: IREnv -> [(String, IRValue)]
envConsts (IREnv _ _ consts) = consts

-- | Re-threshold a topK compile without recompiling it (task
-- runtime-parametric-topk-threshold): every pruning guard compares against
-- the runtime @top_k_cutoff@ parameter, so replacing the TOP_K_CUTOFF default
-- the run* entry points pass for it is all a new threshold takes. The
-- threshold is linear, as in 'topKThreshold'; it is moved into the compile's
-- space here (@log t@ under logSpace, recognised by ACC_PROB_INIT being the
-- log semiring's one, 0). Calling it on a compile without topK is a caller
-- bug -- that compile has no guards to re-threshold -- and is an error.
withTopKCutoff :: Double -> CheckedIR -> CheckedIR
withTopKCutoff thresh env = case topKCutoff env of
  Nothing -> error "withTopKCutoff: the IREnv was compiled without topKThreshold, so it has no cutoff to set"
  Just _  -> passOver "top-K cutoff update"
               (\(IREnv funcs adtDecls consts) ->
                  IREnv funcs adtDecls [ if n == topKCutoffName then (n, VFloat cutoff) else (n, v) | (n, v) <- consts ])
               env
  where
    cutoff = case accProbInit env of
      VFloat one | one == 0 -> log thresh
      _                     -> thresh

-- The IRCompiler emits ACC_PROB_INIT alongside TOP_K_CUTOFF, in the same
-- space (linear 1.0 / log-space 0.0), so the caller never has to know
-- separately whether the compilation was log-space.
accProbInit :: CheckedIR -> IRValue
accProbInit checked = fromMaybe (VFloat 1.0) (lookup accProbInitName (envConsts (checkedEnv checked)))

runIntegC :: Program -> CheckedIR -> [IRValue] -> IRValue -> Either CompilerError IRValue
runIntegC p compiled = runIntegNamedC p compiled "main"

runIntegNamedC :: Program -> CheckedIR -> String -> [IRValue] -> IRValue -> Either CompilerError IRValue
runIntegNamedC p compiled name args sample =
  case integFun (lookupIREnv name (checkedEnv compiled)) of
    -- A topK-compiled integrate function takes the runtime cutoff right
    -- after the sample (no acc_prob: its root seeds its own).
    Just (integ, _) -> generateDet (programMockOracle p) compiled (map IRConst (sample : maybeToList (topKCutoff compiled) ++ args)) integ
    Nothing -> Left (missingVariant "integrate" "integ" (lookupIREnv name (checkedEnv compiled)))

-- | Modality inference decides per definition which of the three variants are
-- tractable, and the --noGenerate/--noProbability/--noIntegrate flags suppress
-- them outright, so asking a compiled group for a variant it does not have is a
-- normal outcome rather than an internal inconsistency. When the compiler
-- itself refused the variant (an unsupported shape, recorded on the group by
-- 'IRCompiler.envToIRUnoptimized'; task static-refusals-become-absent-variants),
-- the message says why.
missingVariant :: String -> String -> IRFunGroup -> CompilerError
missingVariant variant lbl grp = case lookup lbl (refusedVariants grp) of
  Just r ->
    "'" ++ name ++ "' has no compiled " ++ variant ++ " function: NeST refused to compile it:\n"
    ++ showRefusal r
  Nothing ->
    "'" ++ name ++ "' has no compiled " ++ variant ++ " function: it is either "
    ++ "intractable for that mode or was suppressed by the --no" ++ capitalise variant ++ " flag"
  where name = groupName grp
        capitalise (c:cs) = toUpper c : cs
        capitalise []     = []

-- | Run the writeLogits function of the function group named `target`. Each read-logits
-- declaration `name :: Symbol -> X` contributes a group `<name>_auto` whose writeLogits
-- is independently scoped to that declaration's own target type, so the target name
-- selects which read-logits network's writeLogits to run (rather than relying on
-- declaration order).
--
-- A writeLogits vector is exact except in the slots of a dead arm (a constructor of
-- probability exactly zero), which hold iid noise (task writelogits-dead-arm-nan).  This
-- runner draws that noise from a fixed seed, so it is a pure function of its arguments;
-- 'runWriteLogitsRandC' draws it from the caller's generator.
runWriteLogitsC :: Program -> CheckedIR -> String -> [IRValue] -> Either CompilerError IRValue
runWriteLogitsC p compiled target outerArgs =
  evalRand (runWriteLogitsRandC p compiled target outerArgs) (mkStdGen 0)

-- | 'runWriteLogitsC' with the dead-arm noise drawn from the caller's generator.
runWriteLogitsRandC :: (RandomGen g) => Program -> CheckedIR -> String -> [IRValue] -> Rand g (Either CompilerError IRValue)
runWriteLogitsRandC p compiled target outerArgs =
  case validateWriteLogitsGaussian (adts p) (writeLogitsDecls p) (neurals p) (checkedEnv compiled) >> findEnc of
    Left err  -> return (Left err)
    Right enc -> generateRandE (programMockOracle p) compiled (map IRConst outerArgs) enc
  where
    IREnv groups _ _ = checkedEnv compiled
    findEnc = case find ((== target) . groupName) groups of
      Nothing  -> Left ("No function group named " ++ show target ++ " in compiled program")
      Just grp -> case writeLogitsFun grp of
        Nothing       -> Left ("Function group " ++ show target ++ " has no writeLogits function")
        Just (enc, _) -> Right enc

printIfVerbose :: (Monad m) => CompilerConfig -> String -> m ()
printIfVerbose CompilerConfig {verbose=v} s | v >= 1 = trace s (return ())
printIfVerbose _ _ = return ()

printIfMoreVerbose :: (Monad m) => CompilerConfig -> String -> m ()
printIfMoreVerbose CompilerConfig {verbose=v} s | v >= 2 = trace s (return ())
printIfMoreVerbose _ _ = return ()

pPrintIfVerbose :: (Monad m, Show a) => CompilerConfig -> a -> m ()
pPrintIfVerbose CompilerConfig {verbose=v} s | v >= 1 = trace (TL.unpack (pShow s)) (return ())
pPrintIfVerbose _ _ = return ()

pPrintIfMoreVerbose :: (Monad m, Show a) => CompilerConfig -> a -> m ()
pPrintIfMoreVerbose CompilerConfig {verbose=v} s | v >= 2 = trace (TL.unpack (pShow s)) (return ())
pPrintIfMoreVerbose _ _ = return ()

-- Print a labeled intermediate compilation stage showing the full annotated AST tree.
-- Each node shows: constructor name :: TypeInfo {rType, pType, chainName, tags=[...]}
printStage :: (Monad m) => CompilerConfig -> String -> Program -> m ()
printStage CompilerConfig {showIntermediates=True} label prog =
  trace (unlines (stageHeader label ++ prettyPrintProg prog ++ [""])) (return ())
printStage _ _ _ = return ()

-- | 'printStage' with a column appended to every node's type info.
printStageWith :: (Monad m) => (TypeInfo -> String) -> CompilerConfig -> String -> Program -> m ()
printStageWith col CompilerConfig {showIntermediates=True} label prog =
  trace (unlines (stageHeader label ++ prettyPrintProgCustomTI (\ti -> show ti ++ col ti) prog ++ [""])) (return ())
printStageWith _ _ _ _ = return ()

-- | Under @-v@: every random binding a body reads, with the engines that apply
-- to it in dispatch order -- the first is the one IRCompiler takes -- or none,
-- in which case the binding is sample-only (task engine-applicability-as-data).
engineReport :: Program -> LawTable -> String
engineReport prog laws = unlines ("=== Engine applicability (the first listed is dispatched) ===" : rows)
  where
    rows = [ row f what lti cs | (f, b) <- functions prog, (what, lti, key) <- bindings b
                               , Just (Law _ (JBinding cs)) <- [Map.lookup key laws] ]
    -- A literal @draw@ records on its lambda; a named callee's binding on
    -- its call ('callBindingKey', task named-callee-binding-not-floored).
    bindings e@(Expr ti nd) = here ++ concatMap bindings (getSubExprs e)
      where here = case nd of
              Apply (Expr lti (Lambda x _)) _ -> [("binding of '" ++ x ++ "'", lti, chainName lti)]
              Apply _ _ | (Expr _ (Var g), _) <- spine e -> [("binding of the call of '" ++ g ++ "'", ti, callBindingKey (chainName ti))]
                        | otherwise -> [("binding of the call", ti, callBindingKey (chainName ti))]
              _ -> []
    spine (Expr _ (Apply g a)) = let (h, as) = spine g in (h, as ++ [a])
    spine h = (h, [])
    row f what lti cs = f ++ ": " ++ what ++ maybe "" ((" at " ++) . spanPretty) (srcPos lti)
      ++ ": " ++ (if null cs then "no engine applies (sample-only)" else intercalate ", " (map engineName cs))

-- | The justification of each node's law, for the modality stage's dump.
lawColumn :: LawTable -> TypeInfo -> String
lawColumn laws ti = " law: " ++ maybe "(none)" (renderJustification . lawJust) (Map.lookup (chainName ti) laws)

printStageIR :: (Monad m) => CompilerConfig -> String -> IREnv -> m ()
printStageIR CompilerConfig {showIntermediates=True} label ir =
  trace (unlines (stageHeader label ++ lines (pPrintIREnv ir) ++ [""])) (return ())
printStageIR _ _ _ = return ()

stageHeader :: String -> [String]
stageHeader label =
  [ replicate (length decorated) '='
  , decorated
  , replicate (length decorated) '='
  ]
  where decorated = "=== " ++ label ++ " ==="
-- ---------------------------------------------------------------------------
-- The observation-mask report (task observation-mask-analysis)
-- ---------------------------------------------------------------------------

-- | The per-mask capability table of one function, or why there isn't one.
data MaskTable
  = NoEnumeratedSlots
    -- ^ Every leaf slot is self-contained, so the existing per-field @anySafe@
    -- guard is already exact and no variant is needed.
  | OverBudget Int Int
    -- ^ @OverBudget k budget@: the function has more enumerated slots than
    -- @--marginalSlots@ allows, so it is not analysed per mask. It compiles as
    -- today.
  | MaskTable [(Mask, PType)]
    -- ^ The projected 'PType' of each masked program, all-concrete mask first.
  | FactoredTable [([Slot], [(Mask, PType)])]
    -- ^ Over the joint budget but factored per correlation class
    -- ('FactoredMasks'): per class, its slots and the projected 'PType' of its
    -- factor at each mask over them, all-concrete first.
  deriving (Eq, Show)

-- | What the @--marginals@ report says about one function.
data FnMarginals = FnMarginals
  { fmName       :: String
  , fmSlots      :: [(Slot, SlotVerdict)]
  , fmClasses    :: [[Slot]]
  , fmEnumerated :: [Slot]
  , fmTable      :: MaskTable
  } deriving Show

-- | The program as the mask analysis reads it: validated, callee-normalised and
-- RType-inferred, but not yet enum-annotated, chain-named or modality-typed.
--
-- This is the stage pruning runs at, per the design: a leaf's 'RType' is
-- available to carry onto its hole, and everything after it — enum annotation,
-- forward chaining, modality inference — then runs on the pruned program
-- unchanged.
rtypedProgram :: Program -> Either CompilerError Program
rtypedProgram p0 = do
  validateProgram p0
  p <- resolveNeuralDecls p0
  normalizeAndInfer p

-- | Callee normalisation, RInfer, and the arrow-result eta expansion with its
-- re-normalisation and re-inference: 'frontEnd''s rewriting core without the
-- validation, neural resolution and stage records, for a caller that has a
-- parsed program and needs it typed exactly as 'compile' types it.
normalizeAndInfer :: Program -> Either CompilerError Program
normalizeAndInfer p = do
  let normalized = fromMaybe p (normalizeCallees p)
  rtyped <- addRTypeInfo normalized
  case etaExpandArrowResults rtyped (untypedOf rtyped) of
    Nothing -> return rtyped
    Just expanded -> addRTypeInfo (fromMaybe expanded (normalizeCallees expanded))

-- | A typed program with its 'rType's cleared, for a rewrite that is
-- inferred again. Not the program inference was given: RInfer clones a
-- declaration used at several types ('SPLL.Typing.Monomorphize'), so only the
-- typed program has the declarations whose types are read.
untypedOf :: Program -> Program
untypedOf p = p { functions = [ (n, tMap (\x -> (getTypeInfo x) { rType = R.NotSetYet }) e) | (n, e) <- functions p ] }

-- | Enum annotation plus chain naming. The analysis needs chain names because
-- latent identity is keyed by them.
chainNamedProgram :: Program -> Program
chainNamedProgram = annotateProg . annotateEnumsProg

-- | The modality pass on an RType-inferred program, returning it typed.
modalityTyped :: Program -> Either CompilerError Program
modalityTyped rtyped = fst <$> addModalityInfo (chainNamedProgram rtyped)

-- | The observation-mask analysis for every function of a program: its leaf
-- slots and why each is enumerated or self-contained, its correlation classes,
-- and its per-mask capability table.
--
-- The table is produced by typing the masked program — there is no separate
-- mask-verdict computation that could disagree with it, which is the whole
-- point of the pruning route (design @witnessed-per-query-capability@, "Why the
-- previous cut of this design was wrong").
marginalReport :: CompilerConfig -> Program -> Either CompilerError [FnMarginals]
marginalReport conf p = do
  rtyped <- rtypedProgram p
  let named = chainNamedProgram rtyped
      decls = adts named
      fenv  = functions named
      plans = maskPlans conf rtyped
  mapM (oneFunction conf rtyped plans decls fenv) (functions named)

oneFunction :: CompilerConfig -> Program -> [(String, MaskPlan)] -> [ADTDecl] -> [FnDecl] -> FnDecl
            -> Either CompilerError FnMarginals
oneFunction conf rtyped plans decls fenv decl@(fname, _) = do
  table <- case lookup fname plans of
    _ | k == 0                    -> return NoEnumeratedSlots
      | k <= marginalSlots conf   -> MaskTable <$> mapM row (masksOver enums)
    Just (FactoredMasks _ fclasses leaves) ->
      FactoredTable <$> sequence
        [ (,) cs <$> mapM (factorRow i cs leaves) (masksOver cs) | (i, cs) <- zip [1 :: Int ..] fclasses ]
    _ -> return (OverBudget k (marginalSlots conf))
  return FnMarginals { fmName = fname, fmSlots = verdicts, fmClasses = classes
                     , fmEnumerated = enums, fmTable = table }
  where
    -- One tree per arm of a root if with a deterministic condition
    -- ('observationArms'); each arm's verdicts and classes are its own, and a
    -- slot is listed once, enumerated when it is enumerated in some arm.
    arms     = observationArms decls fenv decl
    verdicts = mergeVerdicts (concatMap (slotVerdicts decls fenv) arms)
    classes  = nub (concatMap (correlationClasses . slotLatents decls fenv) arms)
    enums    = fromMaybe [] (armsEnumeratedSlots decls fenv arms)
    k        = length enums
    mergeVerdicts = foldl' addVerdict []
    addVerdict acc (s, v) = case lookup s acc of
      Nothing -> acc ++ [(s, v)]
      Just SelfContained -> [ (s', if s' == s then v else v') | (s', v') <- acc ]
      Just _ -> acc
    row m    = (,) m <$> maskedPType rtyped decls fname m
    factorRow i cs leaves m =
      let others = Set.fromList [ s | s <- leaves, s `notElem` cs, i > 1 || s `elem` enums ]
      in (,) m <$> maskedPType rtyped decls fname (Set.union others m)

-- | The projected 'PType' of one masked program: prune, then run the rest of
-- the typing pipeline on it exactly as an unpruned program would be.
maskedPType :: Program -> [ADTDecl] -> String -> Mask -> Either CompilerError PType
maskedPType rtyped decls fname m = do
  typed <- modalityTyped pruned
  case find ((== fname) . fst) (functions typed) of
    Just (_, body) -> return (pType (getTypeInfo body))
    Nothing        -> Left ("maskedPType: function vanished: " ++ fname)
  where
    pruned = rtyped
      { functions = [ if n == fname then pruneObservation decls (functions rtyped) m d else d
                    | d@(n, _) <- functions rtyped ] }

-- | The task's headline entry point: for every function with at least one
-- enumerated slot and at most @marginalSlots@ of them, the projected 'PType' of
-- each masked program.
maskTable :: CompilerConfig -> Program -> Either CompilerError [(String, [(Mask, PType)])]
maskTable conf p = do
  report <- marginalReport conf p
  return [ (fmName r, t) | r <- report, MaskTable t <- [fmTable r] ]

-- | The @--marginals@ report, rendered.
renderMarginalReport :: [ADTDecl] -> [FnMarginals] -> String
renderMarginalReport decls = unlines . concatMap fn
  where
    fn r =
      [ fmName r ]
      ++ [ "  slots:" ]
      ++ [ "    " ++ padTo 24 (prettySlot decls s) ++ " " ++ verdict v
         | (s, v) <- fmSlots r ]
      ++ [ "  correlation classes:" ]
      ++ [ "    { " ++ intercalate ", " (map (prettySlot decls) c) ++ " }"
         | c <- fmClasses r ]
      ++ [ "  enumerated slots: "
             ++ (if null (fmEnumerated r) then "none"
                 else intercalate ", " (map (prettySlot decls) (fmEnumerated r))) ]
      ++ tbl r
      ++ [ "" ]

    tbl r = case fmTable r of
      NoEnumeratedSlots -> [ "  mask table: none needed (every slot self-contained)" ]
      OverBudget k b    -> [ "  mask table: declined -- " ++ show k
                             ++ " enumerated slots exceeds --marginalSlots " ++ show b ]
      MaskTable rows    -> "  mask table:"
                           : [ "    " ++ padTo 24 (prettyMask (fmEnumerated r) m)
                                 ++ " -> " ++ show pt | (m, pt) <- rows ]
      FactoredTable cls -> ("  mask table: factored per correlation class ("
                             ++ show (sum [ length rows | (_, rows) <- cls ]) ++ " factors)")
                           : concat [ ("    class " ++ show i ++ ": { "
                                         ++ intercalate ", " (map (prettySlot decls) cs) ++ " }")
                                      : [ "      " ++ padTo 22 (prettyMask cs m) ++ " -> " ++ show pt
                                        | (m, pt) <- rows ]
                                    | (i, (cs, rows)) <- zip [1 :: Int ..] cls ]

    verdict SelfContained         = "self-contained"
    verdict (SharesLatents ss)    = "enumerated: shares a latent with "
                                      ++ intercalate ", " (map (prettySlot decls) ss)
    verdict (ReadsOuterLatents _) = "enumerated: reads a latent drawn outside it"

    padTo n str = str ++ replicate (n - length str) ' '

-- ---------------------------------------------------------------------------
-- Per-mask inference variants (task per-mask-variants-by-pruning)
-- ---------------------------------------------------------------------------

-- | What the mask analysis decides for one function, as compilation reads it.
data MaskPlan
  = NoMasks
    -- ^ The observation is not a constructor tree, or every slot is
    -- self-contained: nothing to dispatch on.
  | MasksOverBudget Int
    -- ^ @k@ enumerated slots, over @--marginalSlots@.
  | Masks [Slot]
    -- ^ The enumerated slots, in tree order.
  | FactoredMasks [Slot] [[Slot]] [Slot]
    -- ^ Over the joint budget, but in two or more correlation classes that
    -- each fit it: the enumerated slots in tree order, the classes (each in
    -- tree order, ordered by their first slot), and every leaf slot of the
    -- observation (pruned outside a class's factor). See
    -- 'withFactoredDispatcher'.

-- | The mask plan of every function of an RType-inferred program.
--
-- Chain naming is what latent identity is keyed by, so the analysis reads the
-- chain-named program, exactly as the @--marginals@ report does. That costs one
-- extra enum annotation and forward-chaining pass, so it is skipped outright
-- when no function's observation is a constructor tree at all (a root that is
-- a single leaf has nothing to mask: an @ANY@ there is the root unit factor).
maskPlans :: CompilerConfig -> Program -> [(String, MaskPlan)]
maskPlans conf rtyped
  | not (any (any isTree . observationArms (adts rtyped) (functions rtyped)) (functions rtyped)) =
      [ (n, NoMasks) | (n, _) <- functions rtyped ]
  | otherwise = map plan (functions named)
  where
    named = chainNamedProgram rtyped
    decls = adts named
    fenv  = functions named
    isTree ObsCon{} = True
    isTree _        = False
    plan decl@(n, _)
      | not (any isTree arms) = (n, NoMasks)
      | null enums        = (n, NoMasks)
      | k <= marginalSlots conf = (n, Masks enums)
      | length classes >= 2, all ((<= marginalSlots conf) . length) classes
      -- A factor's query has the slots it prunes masked, which is only a
      -- per-slot rewrite when no leaf of one arm lies under another's.
      , not (or [ s `isPrefixOf` s' | s <- leaves, s' <- leaves, s /= s' ]) =
          (n, FactoredMasks enums classes leaves)
      | otherwise         = (n, MasksOverBudget k)
      where
        arms  = observationArms decls fenv decl
        -- Arms whose enumerated slots nest have no plan ('armsEnumeratedSlots').
        enums = fromMaybe [] (armsEnumeratedSlots decls fenv arms)
        k     = length enums
        classes = enumeratedClasses decls fenv arms enums
        leaves = nub (concatMap obsSlots arms)

-- | The correlation classes of a function's enumerated slots, over all its
-- arms ('observationArms'): each arm's classes restricted to the enumerated
-- slots, then merged wherever two arms' classes overlap, so a class of the
-- result is a union of classes of every arm. Merging only coarsens a
-- partition, and slots in different classes of the result share no latent in
-- any arm. Each class is in tree order, the classes ordered by their first
-- slot.
enumeratedClasses :: [ADTDecl] -> [FnDecl] -> [ObsTree] -> [Slot] -> [[Slot]]
enumeratedClasses decls fenv arms enums =
  sortOn firstIndex (map inOrder (foldl' merge [] perArm))
  where
    perArm = [ c' | arm <- arms
                  , c <- correlationClasses (slotLatents decls fenv arm)
                  , let c' = filter (`elem` enums) c, not (null c') ]
    merge acc c =
      let (touching, rest) = partition (any (`elem` c)) acc
      in rest ++ [nub (concat touching ++ c)]
    inOrder c = [ s | s <- enums, s `elem` c ]
    firstIndex c = length (takeWhile (`notElem` c) enums)


-- | The compile-time warnings that read only the program, not what the compile
-- emitted: one per function over the @--marginalSlots@ budget, then one per
-- function whose reported density is chart-dependent
-- ('chartDependentClasses'). Empty when the program does not type (the compile
-- itself reports that). The CLI prints these for every subcommand, before
-- compiling.
--
-- The chart warning is read off the program rather than the compile: it holds
-- for the probability function whenever that is emitted, and it has to reach
-- the @probability@ / @cumulative@ subcommands, which print no compile's
-- warnings. It costs a chain naming only when some function's result is a
-- constructor tree, and forward chaining only when some group is reported.
programWarnings :: CompilerConfig -> Program -> [CompileWarning]
programWarnings conf p = case rtypedProgram p of
  Left _ -> []
  Right rtyped ->
    [ MarginalSlotsOverBudget n k (marginalSlots conf)
    | (n, MasksOverBudget k) <- maskPlans conf rtyped ]
    ++ chartWarnings rtyped
  where
    chartWarnings rtyped
      | noProbability conf = []
      | not (any (isTree . observationTree (adts rtyped)) (functions rtyped)) = []
      | otherwise =
          let named = chainNamedProgram rtyped
              fc    = progToFCData (knownAnchors named) named
          in [ ChartDependentDensity n classes
             | decl@(n, _) <- functions named
             , let classes = chartDependentClasses (adts named) (functions named) fc decl
             , not (null classes) ]
    isTree ObsCon{} = True
    isTree _        = False

-- | The compile-time warnings that depend on what @compiled@ (the compile of
-- @p@) emitted: one per function whose emitted writeLogits encodes correlated
-- slots independently ('correlatedWriteLogitsClasses'), and one per function
-- whose emitted writeLogits lays a discrete leaf out over a registered domain
-- its output is not known to lie in ('fitPlanToSupport'). A function with no
-- writeLogits gets no warning, however its slots are correlated.
--
-- The latent walk needs the chain-named program, so it is only run when some
-- function both has a writeLogits and is a constructor tree; most programs
-- stop at the cheap test.
compiledWarnings :: CompilerConfig -> Program -> CheckedIR -> [CompileWarning]
compiledWarnings _ p checked
  | null candidates = []
  | otherwise = case rtypedProgram p of
      Left _ -> []
      Right rtyped ->
        let named = chainNamedProgram rtyped
            decls = adts named
            fenv  = functions named
        in [ CorrelatedWriteLogitsSlots n classes
           | decl@(n, body) <- fenv
           , n `elem` candidates
           , isTree (observationTree decls decl)
           , Just plan <- [topLevelWriteLogitsPlan decls (writeLogitsDecls named)
                             (rType (getTypeInfo (stripLambdas body)))
                             (getValuesFromExpr (stripLambdas body))]
           , let classes = correlatedWriteLogitsClasses decls fenv plan decl
           , not (null classes) ]
           ++
           [ WriteLogitsSupportUnverified n unverified
           | (n, body) <- fenv
           , n `elem` candidates
           , Just plan <- [topLevelWriteLogitsPlan decls (writeLogitsDecls named)
                             (rType (getTypeInfo (stripLambdas body))) Nothing]
           , let unverified = snd (fitPlanToSupport (getValuesFromExpr (stripLambdas body)) plan)
           , not (null unverified) ]
  where
    IREnv groups _ _ = checkedEnv checked
    candidates = [ groupName g | g <- groups, isJust (writeLogitsFun g) ]
    isTree ObsCon{} = True
    isTree _        = False
    stripLambdas (Expr _ (Lambda _ b)) = stripLambdas b
    stripLambdas e                     = e

-- | Every compile-time warning of a program and its compile: 'programWarnings'
-- then 'compiledWarnings'. The entry point for library callers.
compileWarnings :: CompilerConfig -> Program -> CheckedIR -> [CompileWarning]
compileWarnings conf p compiled = programWarnings conf p ++ compiledWarnings conf p compiled

-- | Compile every function's per-mask variants and turn its probability and
-- integrate functions into dispatchers over them.
--
-- For each function with @1..marginalSlots@ enumerated slots, and each mask
-- over them other than all-concrete, the masked program
-- ('pruneObservation') goes through the ordinary pipeline from the post-RInfer
-- seam, and the function's probability and integrate bodies from that compile
-- become the variant @f__m\<bits\>@ ('withDispatcher'). Which masks have a
-- variant is the masked program's own modality verdict -- the same gate
-- 'envToIRUnoptimized' applies to a whole function -- so the lattice decides,
-- and a mask it declines is a runtime refusal in the dispatcher. A mask it
-- admits but an engine then refuses compiles to a variant whose body is that
-- refusal. Nothing here can fail the base compile.
--
-- The variant bodies are not forced here (see 'MaskVariant'): only the typing
-- of each masked program is.
--
-- Skipped wholesale under @--pruneAnyChecks@ (the dispatcher would collapse to
-- the all-concrete body anyway, and the variants would be dead code), and when
-- both probability and integrate are suppressed.
withMaskVariants :: CompilerConfig -> Program -> IREnv -> IREnv
withMaskVariants conf rtyped env@(IREnv groups decls consts)
  | pruneAnyChecks conf || (noProbability conf && noIntegrate conf) = env
  | null work && null factored && null overBudget = env
  | otherwise = IREnv (concatMap expand groups) decls consts
  where
    plans = maskPlans conf rtyped
    existing = Set.fromList (map groupName groups)
    work = [ (n, slots) | (n, Masks slots) <- plans
                        , not (any (`Set.member` existing)
                                   [ variantGroupName n slots m | m <- drop 1 (masksOver slots) ]) ]
    factored = [ (n, (slots, classes, leaves)) | (n, FactoredMasks slots classes leaves) <- plans
                 , not (any (`Set.member` existing)
                            [ factorGroupName n i cs m | (i, cs) <- zip [1 ..] classes, m <- masksOver cs ]) ]
    overBudget = [ (n, k) | (n, MasksOverBudget k) <- plans ]

    expand g
      | Just slots <- lookup (groupName g) work =
          withDispatcher decls slots [ variantFor (groupName g) m m | m <- drop 1 (masksOver slots) ] g
      | Just (slots, classes, leaves) <- lookup (groupName g) factored =
          let others i cs = Set.fromList [ s | s <- leaves, s `notElem` cs
                                             , i > (1 :: Int) || s `elem` slots ]
          in withFactoredDispatcher (mkSemiring SRSumProduct (logSpace conf)) decls slots
               [ (cs, Set.toList (others i cs), [ variantFor (groupName g) m (Set.union (others i cs) m) | m <- masksOver cs ])
               | (i, cs) <- zip [1 ..] classes ] g
      | Just k <- lookup (groupName g) overBudget =
          [ g { groupDoc = groupDoc g ++ "\n" ++ overBudgetNote (groupName g) k (marginalSlots conf) } ]
      | otherwise = [g]

    -- Masked compiles are silent and single-semiring: they must not dump every
    -- stage a second time under -d/-v, and an extra-semiring group is a base
    -- function's endpoint, not a variant's.
    quiet = conf { verbose = 0, showIntermediates = False, optStats = False, extraSemirings = [] }

    -- A variant at mask @m@, compiled from the program pruned at @pruneAt@
    -- (@m@ itself for a joint variant; for a per-class factor, @m@ plus the
    -- slots outside its class).
    variantFor fname m pruneAt = case typedStages quiet pruned of
      -- The masked program does not even type: no mode is admitted.
      Left _ -> MaskVariant m Nothing Nothing
      Right (typedPruned, fc, prunedLaws) ->
        let admitted = maybe False (admittedPType . pType . getTypeInfo . snd)
                         (find ((== fname) . fst) (functions typedPruned))
            -- Lazy: forced only when a variant body is read.
            compiled = envToIRUnoptimized quiet fc prunedLaws typedPruned
            body lbl field = case compiled of
              Left err -> Left err
              Right menv -> case find ((== fname) . groupName) (irGroups menv) of
                Nothing -> Left ("the masked compile has no group " ++ fname)
                Just mg -> case field mg of
                  Just d -> Right d
                  Nothing -> Left (maybe "the variant is absent" showRefusal (lookup lbl (refusedVariants mg)))
        in MaskVariant m
             (if admitted && not (noProbability conf) then Just (body "prob" probFun) else Nothing)
             (if admitted && not (noIntegrate conf) then Just (body "integ" integFun) else Nothing)
      where
        pruned = restrictToCallees fname rtyped
          { functions = [ if n == fname then pruneObservation (adts rtyped) (functions rtyped) pruneAt d else d
                        | d@(n, _) <- functions rtyped ] }

    irGroups (IREnv gs _ _) = gs

    -- The four rungs a probability and an integrate function are compiled for
    -- (IRCompiler's 'admittedPT', the variant gate).
    admittedPType pt = pt `elem` [Deterministic, Integrate, PNormal, PLogNormal]

-- | The program cut down to one function and everything it (transitively)
-- references, so a masked compile does not recompile the rest of the program.
restrictToCallees :: String -> Program -> Program
restrictToCallees root p = p { functions = [ d | d@(n, _) <- functions p, n `Set.member` reach ] }
  where
    names = Set.fromList (map fst (functions p))
    callees n = case lookup n (functions p) of
      Just b  -> Set.toList (Set.intersection names (containedVars varsOfExpr b))
      Nothing -> []
    reach = go Set.empty [root]
    go seen [] = seen
    go seen (n : ns)
      | n `Set.member` seen = go seen ns
      | otherwise = go (Set.insert n seen) (callees n ++ ns)

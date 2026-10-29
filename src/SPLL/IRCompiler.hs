-- The pattern-match coverage checker exceeds its default 30-model budget on
-- 'toIRGenerate's Var case (a 4-way match over @Maybe (RType, Bool)@ with a
-- nested RType pattern), and then reports that exhaustive match as incomplete.
-- Raising the budget lets it finish rather than hiding the result. Two more
-- guarded clauses at the top of 'toIRInference' (task
-- set-witness-eq-o2-optimizer-crash) pushed a second check -- 'toIRGenerate's
-- Var case again, per the checker's own report site -- over 1000 as well;
-- raised again rather than split the check.
{-# OPTIONS_GHC -fmax-pmcheck-models=4000 #-}
module SPLL.IRCompiler (
  envToIR,
  envToIRUnoptimized,
  generateBackedSites,
  requireNoGenerateBacked,
  stripBranchCount,
  toIRNormal,
  sharesEnumeratedLatent,
  latentDependencies,
  injFLatentVerdicts,
  materializationVerdicts,
  isCandidateBinaryEnumInjF,
  -- white-box: the plan factorization's independence guard (see its haddock)
  planFactorExternals,
  -- white-box: the dense-enumeration budget gate's count (see its haddock)
  enumeratedCount,
  -- the cdf() diagnostic for a Symbol-valued node (see 'compareValueExpr')
  symbolCdfMessage
)where

import SPLL.ReservedNames (distributionPrimitiveNames, queryParamName, accProbParamName, topKCutoffName, topKCutoffParamName, accProbInitName, componentNormalGroupPrefix, componentNormalName)
import SPLL.IntermediateRepresentation
import SPLL.OptimizerProjection (optimizerConfig)
import SPLL.CompilerConfig
import SPLL.Lang.Lang
import SPLL.Lang.Types
import SPLL.Typing.RType
import SPLL.IROptimizer
import SPLL.IRSelectPass (selectPassEnv)
import PrettyPrint (pPrintValue)
import PredefinedFunctions
import SPLL.Analysis (getValuesFromExpr, enumerableDomain, enumerableApplication, headIsConditional, materializationDomain, withinMaterializationBudget)
import SPLL.Typing.PType
import Data.Maybe
import Data.Either (partitionEithers)
import Data.List (isPrefixOf, isSuffixOf, isInfixOf, stripPrefix, (\\), find, elemIndex, nub, intercalate, sort, partition)
import Data.Functor ((<&>))
import SPLL.AutoNeural hiding (planReadOf, planProjectedReadOf)
import qualified SPLL.AutoNeural as AutoNeural
import SPLL.Typing.ForwardChaining
import SPLL.Typing.Determinism (functionSummaries)
import SPLL.Typing.ModalityInfer (ReinferCtx, reinferCtx, reinferGiven, LawTable, Law, bareLawOfPType, bindingLawEnv, lambdaParamLaw, AffineCert(..), affineOf, lawValue, Engine(..), engineOrder, engineLabel)
import Control.Applicative ((<|>))
import qualified SPLL.Typing.ModalityInfer as ModalityInfer
import SPLL.Typing.AlgebraicDataTypes
import SPLL.IR.Type (IRType(..))
import SPLL.IRTypeBridge (irConformanceType)
import SPLL.Semiring
import Control.Monad (foldM, forM, mfilter, unless, void, when, zipWithM, (>=>))
import Debug.Trace (traceM, trace)
import System.IO.Unsafe (unsafePerformIO)
import System.Environment (lookupEnv)
import Control.Monad.State.Strict (StateT, runStateT, get, gets, put, modify, lift)
import Control.Monad.Except (catchError)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.Char (isUpper)
import Data.Graph (SCC(..), stronglyConnComp, flattenSCC)
import GHC.Stack (HasCallStack)

-- | 'PResult', its combinator vocabulary, and the 'Semiring' abstraction that
-- makes the probability field's arithmetic mode-agnostic (linear vs. log-space)
-- now live in 'SPLL.Semiring' (task semiring-discipline-enforcement): moving
-- them out of this module -- the one whose dispatch code caused both known
-- instances of the "hand-rolled linear arithmetic on a probability" bug class
-- -- lets the probability field be a newtype whose constructor only
-- 'SPLL.Semiring' can see, so a 'toIRInference' case here cannot drop a bare
-- 'IROp'/'IRIf' into it without going through a Semiring-aware combinator or
-- a named, greppable escape hatch ('unsafeLinearP'/'sealP').

-- (name, ((RType of (Var name)), (Has _gen _prop _integ (if applicable) functions)))
type TypeEnv = [(String, (RType, Bool))]

data CompilerMetadata = CompilerMetadata {
  compilerConfig :: CompilerConfig,
  fcData :: FCData,
  typeEnv :: TypeEnv,
  adtDecls :: [ADTDecl],
  compilingProgram :: Program,
  accProb :: IRExpr,
  -- | The decomposability verdict per binary InjF node of the whole program,
  -- keyed by chain name (unique program-wide): True = the node's two operands
  -- may share an enumerated latent, so its marginal must NOT be tabulated by
  -- convolving them separately. Precomputed once per compile because the
  -- verdict depends on the 'let'-scope lexically enclosing the node, which a
  -- 'toIRInference' case looking at a node in isolation cannot reconstruct.
  latentVerdicts :: Map.Map ChainName Bool,
  -- | What 'latentVerdicts' is computed from, per binary InjF node
  -- ('materializationScopes'), for the one consumer that retakes the verdict
  -- given the latents an enclosing enumeration has fixed.
  latentScopes :: Map.Map ChainName ([LatentBinder], Expr, Expr),
  -- | The latent identities (the chain names of their draws, as
  -- 'bindLatent' keys them) that enclosing enumeration loops have fixed:
  -- inside @enumerateAppliedLambda@'s loop over @let x = v@, @v@ holds one
  -- value. The latent counterpart of a recovered variable ('recoveredVars').
  fixedLatents :: Set.Set ChainName,
  -- | The @_gen@ function names whose evaluation draws no randomness, from
  -- 'SPLL.Typing.Determinism.functionSummaries'. Consumed by
  -- 'requireDeterministicUnderEnum' (and only there) as the deterministic-generator
  -- set 'isPureGiven' needs: 'isEffectfulVar' is a name test that calls /every/
  -- @_gen@ reference random, and an enumerated inference body is written almost
  -- entirely in terms of deterministic helper calls.
  detGenNames :: Set.Set Varname,
  -- | The @_gen@ names of the top-level functions that sit on a call-graph
  -- cycle (self-recursion included). 'toIREnumerate' reads this to tell a
  -- fresh draw it can hand to 'toIRInference' (a primitive, a neural read, a
  -- call into a non-recursive helper) from one whose probability function
  -- could re-enter the very enumeration being compiled with an unchanged
  -- argument -- the unbounded @... else main@ shape, which stays refused
  -- (task enum-let-latent-gates-fresh-draw).
  cyclicGenNames :: Set.Set Varname,
  -- | Which 'SemiringFamily' 'semiringOf' builds this compile's 'Semiring'
  -- from (task semiring-parametric-marginals). 'SRSumProduct' for every
  -- ordinary compiled body; overridden to one of 'extraSemirings''s entries
  -- only for the extra probability-mode 'IRFunGroup's 'envToIRUnoptimized''
  -- builds alongside the ordinary ones -- see 'extraSemiringGroups'. Kept on
  -- 'CompilerMetadata' rather than read straight off 'CompilerConfig' so that
  -- override is a plain record update at the one call site that needs it,
  -- with every recursive call (all ~50 of which read 'semiringOf meta', not
  -- 'compilerConfig meta', for exactly this reason) automatically compiling
  -- under the overridden family with no change of its own.
  semiringFamily :: SemiringFamily,
  -- | What 'reinferRecovered' needs to re-run modality inference on a body
  -- under the recovered variables; built once per compile.
  reinferContext :: ReinferCtx,
  -- | The 'mult'/'multI' nodes (by chain name) whose deterministic factor is
  -- already branched on at run time ('runtimeZeroFactor'), so the recursive
  -- compile of the nonzero arm takes the ordinary inversion.
  zeroGuardedProducts :: Set.Set ChainName,
  -- | Function parameters an engine has bound to a lambda it can see, under
  -- the fresh names 'enterBindingScope' gives them: a call through one is a
  -- binding of that lambda's parameter ('callBindingAt').
  boundLambdas :: [(String, Expr)],
  -- | The modality engine's certificate for every node of the program, by
  -- chain name ('SPLL.Typing.ModalityInfer.inferProgram'; design
  -- law-carrying-modality §B). Not a 'TypeInfo' field: a 'Law' holds closures.
  -- Read through 'nodeLaw'. It certifies the program as written: a node
  -- re-inferred under recovered variables ('reinferRecovered') gets new types,
  -- not a new entry here.
  lawTable :: LawTable,
  -- | Every variable bound by an enclosing binder of the code being
  -- compiled ('BoundVar'): a lambda's parameter ('extendMetaForLambda') and,
  -- at every 'Binding', the bound parameter at the argument's law
  -- ('withBindingLaw'), by the modality engine's own binder rule
  -- ('bindingLawEnv'), so its laws are the environment 'inferE' had there.
  -- It also records what an engine did with a variable: fixed it
  -- ('recoverVars') or marginalised it as an affine form ('marginaliseAs').
  lawEnv :: LawEnv,
  -- | Whether every enclosing enumerated sum keeps its terms' dims
  -- ('enumSumTerms'; task enumerated-sum-over-density-body). True outside
  -- any enumeration; an enumeration whose body's type has no static bound on
  -- its dim ('floatLeafBound') sums its terms as masses and clears it for
  -- everything below. 'forwardOrInfer' reads it: a delegated body that may
  -- be a density needs its run-time guard only when some enclosing sum
  -- would report it as a mass.
  dimAwareEnum :: Bool
}

-- | A value's law as an affine combination of independent standard-normal
-- latents, @c + Σᵢ aᵢ·εᵢ@. The latents are keyed by the chain name of the
-- env-free Gaussian leaf that introduced them, so two reads of one
-- marginalised variable ('affineVars') share their latents (@x + x@ is @2ε@, not
-- @ε₁ + ε₂@), while every other leaf is a fresh draw.
data AffineForm = AffineForm
  { afConst  :: IRExpr
  , afCoeffs :: Map.Map ChainName IRExpr
  } deriving (Show)

semiringOf :: CompilerMetadata -> Semiring
semiringOf meta = mkSemiring (semiringFamily meta) (logSpace (compilerConfig meta))

-- | Compile a sub-expression with topK pruning switched off.
--
-- A topK-pruned probability is a LOWER bound on the exact one: a dropped arm
-- contributes zero, never less than zero. Lower bounds compose under the
-- operations the rest of this module applies to them -- products, sums, and
-- the lowest-dimension-wins mixture -- but not under a complement or a
-- subtraction: @1 - lower@ and @a - lower@ are UPPER bounds. So the operand of
-- every 'srComplement' / 'srMinus' ('mixSubP') / CDF-difference site must be
-- compiled through this wrapper, or pruning below it silently inflates the
-- result above the exact value (task topk-inflates-probability-int-comparison-mix:
-- @if (if Uniform < 0.95 then False else True) then 1.0 else 2.0@ answered
-- @p(2.0) = 1.0@ at threshold 0.1, because the condition's own True-probability
-- pruned to 0 and its else-weight was then the complement 1 - 0).
--
-- Pruning is switched off by seeding the accumulated path probability with the
-- semiring's infinity rather than by a flag: every guard in this module (the
-- 'IfThenElse' arms, the enumerable-'InjF' term filter, the materialised
-- table's per-cell test) compares @accProb ⊗ p@ against the cutoff, and
-- @∞ ⊗ p = ∞@ fails every "below cutoff" test in both the linear (@∞ · p@) and
-- the log (@∞ + log p@) semiring. Being a value rather than a flag is what lets
-- it cross a function-call boundary unchanged: a callee's @_prob@ takes its
-- @acc_prob@ as an argument and needs no second, unpruned variant. The one
-- corner is @p = 0@, where @∞ ⊗ 0@ is NaN: every comparison against NaN is
-- False, so such an arm is not pruned -- the same outcome the dead-arm
-- short-circuit ('deadArm') already gives a zero-probability arm.
--
-- The cost is that nothing under a complement is pruned. That is the intended
-- trade: inferring the operand twice (once at each polarity, both pruned) was
-- the shape the 'IfThenElse' case explicitly retreated from because it is
-- O(2^d) in nested Bool conditions (fuzz-qc-compiler-bugs item 3), and it
-- would not have helped the subtraction sites anyway.
unpruned :: CompilerMetadata -> CompilerMetadata
unpruned meta = meta { accProb = IRConst (VFloat (1 / 0)) }

-- | A call into another definition's compiled inference function. Under
-- 'topKThreshold' a @_prob@ function takes the caller's accumulated path
-- probability as a second parameter (see 'baseFunGroup''s @probFun@); an
-- @_integ@ function does not -- its root seeds its own 'accProb' with the
-- semiring's one -- so a cumulative-mode call passes only the sample. (Passing
-- @acc_prob@ there applied the callee's result tuple to a second argument:
-- "Expression is not a closure" on every topK CDF query through a call.) A
-- callee integral pruned from its own root rather than the caller's is pruned
-- less, never more, so the lower-bound reading of topK is unaffected.
--
-- Under 'topKThreshold' both variants also take the runtime cutoff
-- ('topKCutoffParamName', after @acc_prob@ for a @_prob@ and after the sample
-- for an @_integ@), forwarded unchanged so the whole call tree prunes at the
-- threshold the root was called with (task runtime-parametric-topk-threshold).
inferenceCall :: CompilerMetadata -> Bool -> IRExpr -> IRExpr -> IRExpr
inferenceCall meta cumulative callee sample =
  case topKThreshold (compilerConfig meta) of
    Just _ | not cumulative -> IRApply (IRApply (IRApply callee sample) (accProb meta)) cutoff
           | otherwise      -> IRApply (IRApply callee sample) cutoff
    Nothing                 -> IRApply callee sample
  where cutoff = IRVar topKCutoffParamName

-- | Whether an inverse's derivative is a literal positive constant, so that in
-- cumulative mode 'scaleCoV' will pass the operand's CDF through unflipped.
-- Only then may the operand stay pruned: a decreasing (or not statically
-- signed) transform flips the CDF through 'srComplement', which needs an
-- 'unpruned' operand. 'plus'/'plusI' declare literal @1@; 'neg' declares @-1@
-- and 'mult' a @1 / a@ that is only known at run time, so both compile their
-- cumulative operand unpruned.
staticallyIncreasing :: IRExpr -> Bool
staticallyIncreasing (IRConst (VFloat d)) = d > 0
staticallyIncreasing _                    = False

-- | The metadata to compile an inverted operand under: pruned in probability
-- mode (the Jacobian is a positive factor), and in cumulative mode only when
-- the CDF is statically known not to be flipped -- see 'staticallyIncreasing'.
covOperandMeta :: Bool -> IRExpr -> CompilerMetadata -> CompilerMetadata
covOperandMeta cumulative deriv meta
  | cumulative && not (staticallyIncreasing deriv) = unpruned meta
  | otherwise                                      = meta

-- | The change of variables through one point inverse, for either mode
-- (task cdf-through-discrete-inverse-wrong). Probability mode and a
-- statically increasing inverse are plain 'scaleCoV'. A cumulative query
-- through an inverse that may be decreasing needs @P(v >= x)@, which is the
-- flipped CDF plus the operand's own mass at @x@ ('scaleCoVAtom'); @atomM@
-- compiles that point result, and is run only here.
--
-- When the point result cannot be compiled (a refusal), the flip falls back
-- to the plain complement. That is exact for an operand with no atoms -- a
-- density, which is what a probability-mode refusal under a cumulative
-- variant overwhelmingly is -- and the answer every such transform gave
-- before, so no variant that compiled before becomes absent.
pointInverseCoV :: CompilerMetadata -> Bool -> IRExpr -> PResult -> CompilerMonad PResult
                -> CompilerMonad PResult
pointInverseCoV meta cumulative deriv res atomM
  | cumulative && not (staticallyIncreasing deriv) = do
      mAtom <- (Just <$> atomM) `catchError` (\_ -> return Nothing)
      return (maybe (scaleCoV sr True deriv res) (\atom -> scaleCoVAtom sr deriv atom res) mAtom)
  | otherwise = return (scaleCoV sr cumulative deriv res)
  where sr = semiringOf meta

-- | The inverse body and applicability test to invert a bound through, in
-- the given mode. A point query takes the declaration's own. A cumulative one
-- through an exact integer quotient ('roundedQuotientInverse') takes the
-- rounded bound instead -- the floor where the inverse is increasing, the
-- ceiling where it is decreasing (@v * (-6) <= -7@ is @v >= ceil(7/6) = 2@) --
-- under a guard that no longer demands divisibility, which made every
-- non-multiple bound "impossible" (task cdf-through-discrete-inverse-wrong).
modeInverse :: Bool -> FDecl -> IRExpr -> (IRExpr, IRExpr)
modeInverse cumulative decl deriv
  | cumulative, Just (floorB, ceilB, app) <- roundedQuotientInverse decl =
      (IRIf (IROp OpGreaterThan deriv const0) floorB ceilB, app)
  | otherwise = (body decl, applicability decl)

envToIR :: CompilerConfig -> FCData -> LawTable -> Program -> IREnv
envToIR conf fcDat laws p
  | any (null . chainName . getTypeInfo . snd) (functions p) =
      error "envToIR: one or more top-level expressions have empty chainNames — did you call annotateProg before envToIR?"
  | otherwise =
      -- This entry point has no error channel of its own, so a refusal from
      -- 'requireNoGenerateBacked' can only be thrown here. 'Prelude.compile',
      -- the entry point everything actually uses, threads the 'Left' instead
      -- (task compiler-throws-instead-of-returning-left).
      let unopt    = either error id (envToIRUnoptimized conf fcDat laws p)
          stripped = if countBranches conf then unopt else stripBranchCount unopt
          -- Batched mode: retag elementwise ifs to selects before optimizing
          -- (design pytorch-tensorizer). Mirrors 'Prelude.compile'.
          selected = if batched conf then selectPassEnv stripped else stripped
      in optimizeEnvWith (optimizerConfig conf) (Set.fromList [n | (n, _, _) <- neurals p]) selected

-- The FCData certificate is built once in 'Prelude.compile' and threaded in,
-- rather than rebuilt here (modality-split-forwardchaining).
--
-- Wraps the actual compilation ('envToIRUnoptimized'') with the central
-- generate-backed-inference guard (task central-generate-backed-prob-body-guard):
-- every probability/integrate/normal/writeLogits body this stage produces is
-- required to be free of randomness before it can reach the optimizer or any
-- backend. This is the single point where 'genFun'/'probFun'/'integFun'/
-- 'normalFun'/'writeLogitsFun' are assembled, so the check sees every site
-- regardless of which combinator produced it and needs no per-site edits.
envToIRUnoptimized :: CompilerConfig -> FCData -> LawTable -> Program -> Either CompilerError IREnv
envToIRUnoptimized conf fcDat laws p = requireNoGenerateBacked conf (propagateRefusals (envToIRUnoptimized' conf fcDat laws p))

-- | Refuse every compiled variant that calls a refused one, to a fixed point
-- (task static-refusals-become-absent-variants). A refused variant is absent,
-- so a caller that still referenced it -- @main_prob@ calling @f_prob@ -- would
-- emit a call to a function that is never written. The caller is refused too,
-- naming the callee and the callee's own reason; the shape mirrors
-- 'requireNoGenerateBacked''s treatment of a @--noGenerate@-suppressed
-- generator, except that the unit refused is the one variant, not the compile.
--
-- Only /refused/ variants propagate. A variant absent because its pType is
-- intractable is never referenced by a compiled caller (the caller would be
-- intractable too), and a --noX flag's absences are the generate-backed
-- guard's business.
propagateRefusals :: IREnv -> IREnv
propagateRefusals (IREnv groups0 adts' consts) = IREnv (go groups0) adts' consts
  where
    go gs =
      let refused = Map.fromList [ (variantRefName g lbl, (lbl, groupName g, r))
                                 | g <- gs, (lbl, r) <- refusedVariants g ]
          gs' = map (dropDangling refused) gs
      in if sum (map (length . refusedVariants) gs') == sum (map (length . refusedVariants) gs)
           then gs else go gs'
    dropDangling refused g = foldl (dropOne refused) g variantLabels
    dropOne refused g lbl = case variantOf lbl g of
      Just (vBody, _)
        | (callee, (calleeLbl, calleeGroup, r)) : _ <-
            [ (n, hit) | n <- nub (irVarNames vBody), Just hit <- [Map.lookup n refused] ] ->
            let why = "this " ++ variantWord lbl ++ " function calls " ++ callee ++ ", the "
                      ++ variantWord calleeLbl ++ " function of '" ++ calleeGroup
                      ++ "', which NeST refused to compile:\n" ++ showRefusal r
            in (clearVariant lbl g) { refusedVariants = refusedVariants g ++ [(lbl, VariantRefusal why "")] }
      _ -> g
    variantLabels = ["gen", "prob", "integ", "normal", "writeLogits"]
    variantOf lbl g = case lbl of
      "gen" -> genFun g
      "prob" -> probFun g
      "integ" -> integFun g
      "normal" -> normalFun g
      _ -> writeLogitsFun g
    clearVariant lbl g = case lbl of
      "gen" -> g { genFun = Nothing }
      "prob" -> g { probFun = Nothing }
      "integ" -> g { integFun = Nothing }
      "normal" -> g { normalFun = Nothing }
      _ -> g { writeLogitsFun = Nothing }
    variantWord lbl = case lbl of
      "gen" -> "generate"
      "prob" -> "probability"
      "integ" -> "integrate"
      other -> other
    -- The name the IR references a group's variant by (cf. the backends'
    -- lookup tables and 'IRInterpreter.reduceIREnv').
    variantRefName g lbl = case lbl of
      "normal" -> fromMaybe (groupName g ++ "_normal") (componentNormalName (groupName g))
      "gen" -> groupName g ++ "_gen"
      "prob" -> groupName g ++ "_prob"
      "integ" -> groupName g ++ "_integ"
      _ -> groupName g ++ "_writeLogits"
    -- Accumulator-passing, for the reason 'firstAnyExceptIR' gives.
    irVarNames e0 = walk e0 []
      where
        walk e rest = case e of
          IRVar n -> n : rest
          _ -> foldr walk rest (getIRSubExprs e)

-- | Refuse at compile time rather than hand back an 'IREnv' containing a
-- generate-backed probability/integrate/normal/writeLogits body -- see
-- 'generateBackedSites' for what that means and why a syntactic test would be
-- wrong. This converts every present and future generate-backed inference
-- path (a compiled body that resamples instead of computing an exact
-- probability, so it returns a different number on every call with the same
-- query) from a silent wrong answer into a named refusal.
--
-- Task @nogenerate-dangling-cross-function-generate-call@: under
-- @--noGenerate@, every 'IRFunGroup''s 'genFun' is 'Nothing' regardless of
-- whether that function's own generate body would have been pure, so a
-- reference to another (or the same) function's now-absent @<name>_gen@ is
-- conservatively flagged the same as genuine randomness by
-- 'generateBackedSites' -- correctly refused, but with a message
-- ("draws randomness") that is misleading when the callee is actually
-- deterministic and the only real defect is that the user asked for it not
-- to be emitted. When every randomness source the refusal names is exactly
-- such a suppressed-by-the-flag reference, name the flag as the cause
-- instead of the generic message: the reviewed resolution is that
-- @--noGenerate@ promising "no generate code at all" and a query that
-- structurally depends on another function's generator are incompatible,
-- and NeST says so rather than emitting a call to a method it agreed not to
-- write.
--
-- The refusal is a 'Left' rather than an 'error': it is a verdict on the user's
-- program, and 'Prelude.compile' already reports program-level verdicts through
-- 'CompilerError'. Throwing made an established, correct refusal
-- indistinguishable from a compiler crash -- which is exactly what
-- 'prop_Fuzz_TypedCompileNeverCrashes' is there to tell apart
-- (task compiler-throws-instead-of-returning-left). Whether the guard should
-- fire at all on a given draw is a separate question, owned by
-- 'fuzz-structured-type-bugs'; this only changes how an already-decided refusal
-- travels.
requireNoGenerateBacked :: CompilerConfig -> IREnv -> Either CompilerError IREnv
requireNoGenerateBacked conf env@(IREnv groups _ _) = case generateBackedSites env of
  [] -> Right env
  bad
    | noGenerate conf, not (null suppressedFns) -> Left $ unlines $
      [ "envToIRUnoptimized: --noGenerate suppressed the generate function(s) of "
        ++ intercalate ", " (Set.toList suppressedFns) ++ ", but the following compiled"
      , "probability/integrate/normal/writeLogits body/bodies still need to call into"
      , "them (each with the call site name(s) it reaches):" ]
      ++ [ "  " ++ nm ++ ": " ++ intercalate ", " ws | (nm, ws) <- bad ]
      ++ [ "NeST will not silently emit a call to a generate function you asked it not"
         , "to compile, nor drop the call and emit code that fails at run time instead."
         , "--noGenerate and this query are incompatible: drop --noGenerate, or restructure"
         , "the program so this query does not depend on another function's generator."
         , "(task nogenerate-dangling-cross-function-generate-call)" ]
    | otherwise -> Left $ unlines $
      [ "envToIRUnoptimized: a compiled probability/integrate/normal/writeLogits body draws"
      , "randomness instead of computing an exact probability, so it would return a"
      , "different number on every call with the same query value. NeST does exact"
      , "inference, so this is refused at compile time rather than emitted. Offending"
      , "function(s), each with the randomness source(s) it reaches:" ]
      ++ [ "  " ++ nm ++ ": " ++ intercalate ", " ws | (nm, ws) <- bad ]
      ++ [ "(task central-generate-backed-prob-body-guard)" ]
    where
      groupsByName = Map.fromList [(groupName g, g) | g <- groups]
      -- A randomness-source string is exactly "from <dist>" (a real
      -- 'IRSample') or "by calling <name>" ('randomDrawSites'). Only the
      -- latter can ever be a suppressed generator; a bare 'IRSample' is
      -- randomness --noGenerate had nothing to do with.
      dropGenSuffix n
        | "_gen" `isSuffixOf` n = Just (take (length n - length "_gen") n)
        | otherwise = Nothing
      suppressedCallee w = do
        n <- stripPrefix "by calling " w
        base <- dropGenSuffix n
        g <- Map.lookup base groupsByName
        if isNothing (genFun g) then Just base else Nothing
      -- Attribute the whole refusal to --noGenerate only when *every*
      -- randomness source of *every* offending function is such a
      -- suppressed reference -- a genuine 'IRSample' anywhere falls back to
      -- the generic message rather than mislabeling real randomness as a
      -- flag artifact.
      suppressedFns
        | all (all (isJust . suppressedCallee) . snd) bad =
            Set.fromList [ base | (_, ws) <- bad, w <- ws, Just base <- [suppressedCallee w] ]
        | otherwise = Set.empty

-- | Every "<group>.<prob|integ|normal|writeLogits>" site in the whole 'IREnv' whose
-- compiled body is generate-backed -- i.e. not provably free of randomness --
-- paired with the randomness source(s) 'randomDrawSites' finds in it.
--
-- The oracle has to be transitive purity, not a syntactic "mentions a @_gen@
-- 'IRVar'" test: a pure higher-order helper can carry a @_gen@ reference in
-- its plumbing without the *caller* drawing randomness. `testCases/hoTopLevel.ppl`
-- (@f g = g 1.0@, @main = f (\\x -> Uniform + x)@) compiles @main.forward@ to
-- @f_gen(\<the density continuation\>)@: @f_gen@'s own body is pure (it never
-- itself samples), so a syntactic test naming every @_gen@ mention would flag
-- this false positive where a purity oracle does not.
--
-- 'deterministicGens' already computes exactly that oracle, as a whole-program
-- fixed point over 'genFun' bodies via 'isPureGiven' -- purely from the
-- compiled IR, needing no separate determinism pass over the source
-- ('CompilerMetadata.detGenNames', built from 'Typing.Determinism', is too
-- coarse for this central check: see 'requireDeterministicUnderEnum', whose
-- narrower local guard it correctly serves). A generator this pass never saw
-- a body for (e.g. under @--noGenerate@) is never a candidate, so any
-- reference to it is conservatively random; self- and mutual recursion is
-- handled because the fixed point is global, not a per-site descent.
-- 'randomDrawSites', reused unmodified from the local enumeration guard, then
-- names the actual sources against that same oracle.
generateBackedSites :: IREnv -> [(String, [String])]
generateBackedSites (IREnv groups _ _) =
  [ (nm, ws) | (nm, ws) <- concatMap chk groups, not (null ws) ]
  where
    det = deterministicGens groups
    -- A writeLogits body's dead-arm fill is deliberate noise, not a generate-backed slot
    -- (task writelogits-dead-arm-nan): it is stripped before the check, so every live slot
    -- must still be exact.
    chk g =
      [ (groupName g ++ "." ++ lbl, nub (randomDrawSites det b))
      | (lbl, Just (b, _)) <- [ ("prob", probFun g), ("integ", integFun g)
                              , ("normal", normalFun g)
                              , ("writeLogits", (\(b, ps) -> (stripDeadSlotFills b, ps)) <$> writeLogitsFun g) ]
      ]

envToIRUnoptimized' :: CompilerConfig -> FCData -> LawTable -> Program -> IREnv
envToIRUnoptimized' conf@CompilerConfig{noIntegrate=noInteg, noProbability=noProb, noGenerate=noGen} fcDat laws p@Program{adts=progADTs} = IREnv (
  map (makeAutoNeural progADTs conf (writeLogitsDecls p)) (neurals p) ++
  concatMap (\(name, binding) ->
    let progTypeEnv = getGlobalTypeEnv p
        bindingParamNames = extractParamNames binding
        pt = pType $ getTypeInfo binding
        ptUnderLambdas = pType $ getTypeInfo $ stripLambdas binding
        -- Every logit-representable top-level function gets its own writeLogitsFun, keyed to its
        -- own <name>_prob / <name>_normal functions, with no neural declaration required
        -- (task encode-per-function-endpoints; `main` is just the name == "main" case).
        -- Lazily references baseFunGroup/tupleNormalFuns to read whether this function's
        -- prob/normal functions were generated; non-representable functions keep
        -- writeLogitsFun = Nothing (purely additive, no new error surface).
        writeLogitsF =
              makeTopLevelWriteLogitsFun progADTs conf (writeLogitsDecls p)
                name
                (rType (getTypeInfo (stripLambdas binding)))
                (getValuesFromExpr (stripLambdas binding))
                bindingParamNames
                (isJust (probFun baseFunGroup))
                (baseFunGroup : tupleNormalFuns)
                nonGaussianNormals
        -- The type the query value must structurally match: the function's result
        -- type with any outer parameter lambdas stripped. Backs the query-type guard.
        returnRType = rType (getTypeInfo (stripLambdas binding))
        -- Wrap a value-returning inference body so a wrong-typed query value fails
        -- with a clear diagnostic (see IRConformsTo) instead of a silent bogus
        -- number or a deep "not a boolean" panic. `sample` is already bound by the
        -- enclosing IRLambda. Gated on checkQueryType (default on, independent of -O).
        -- Pushed under any outer parameter lambdas (via guardUnderLambdas) so those
        -- stay at the function head where codegen collects them into the signature.
        guardQuery kind = guardUnderLambdas
          where
            guardUnderLambdas (IRLambda n b) = IRLambda n (guardUnderLambdas b)
            guardUnderLambdas bodyExpr
              | checkQueryType conf =
                  IRIf (IRConformsTo (irConformanceType returnRType) (IRVar queryParamName))
                       bodyExpr
                       (IRError (kind ++ "(" ++ name ++ "): query value does not conform to return type " ++ show returnRType))
              | otherwise = bodyExpr
        -- Appended to the guarded function's doc (emitted as a comment by codegen)
        -- so the generated code points at the flag that produced the check.
        guardNote = if checkQueryType conf
                    then "\nQuery-type guard active: rejects a query value not matching return type " ++ show returnRType ++ " (disable with --noTypeCheck)."
                    else ""
        appendDoc note (e, d) = (e, d ++ note)
        -- Design heterogeneous-batch-inference M3: the finite enumeration of
        -- query values, when this function has one. Analysis's DiscreteValues
        -- tag is preferred, being the only source that knows a *numeric* finite
        -- domain (`coin`'s [0,1,2], `discreteFloats`' [2.0,3.0,4.0]); the return
        -- type is the fallback for the structurally finite types Analysis has no
        -- reason to tag (Bool, enum ADTs, tuples/Eithers thereof). A domain that
        -- is not wholly finite ('multiValueIsFinite') is no domain at all -- see
        -- there for why a partial enumeration would be worse than none.
        --
        -- This is the domain of the function's own *result*, i.e. of a query
        -- against it; the domains it enumerates internally are tensor reductions,
        -- a separate axis this deliberately does not touch.
        sampleDom = listToMaybe $ filter multiValueIsFinite $
          maybeToList (enumerableDomain (tags (getTypeInfo (stripLambdas binding))))
          ++ [mv | Right mv <- [autoDeriveMultiValue progADTs returnRType]]
        -- Each variant is attempted ('Just') or not ('Nothing': intractable by
        -- its pType, or suppressed by a --noX flag); an attempt answers 'Left'
        -- when the compiler refuses the shape (see 'refuse'). A refused variant
        -- is absent exactly like an intractable one, and its reason is kept in
        -- 'refusedVariants' (task static-refusals-become-absent-variants).
        integE =
          if not noInteg && admittedPT pt then
            Just (appendDoc guardNote . toIntegDecl name . IRLambda queryParamName . cutoffLambda . guardQuery "cdf"
                    <$> runCompile (meta progTypeEnv) (toIRInferenceSave (meta progTypeEnv) True binding (IRVar queryParamName)))
          else Nothing
        probE =
            if not noProb && admittedPT pt then
              let metaBase = meta progTypeEnv
                  compileBody m = runCompile m (toIRInferenceSave m False binding (IRVar queryParamName))
              in Just (appendDoc guardNote . toProbDecl name <$> case topKThreshold conf of
                   Just _ -> IRLambda queryParamName . IRLambda accProbParamName . cutoffLambda . guardQuery "p" <$> compileBody (metaBase { accProb = IRVar accProbParamName })
                   Nothing -> IRLambda queryParamName . guardQuery "p" <$> compileBody metaBase)
            else Nothing
        genE =
            if not noGen then
              Just (toGenDecl name . cutoffBinding . openValue <$> runCompilerMonad (toIRGenerate (meta progTypeEnv) binding))
            else
              Nothing
        normalE =
            -- The modality read under the parameter lambdas, not on the binding
            -- itself: a curried function's outer Lambda is Deterministic (its
            -- result is a closure), so `pt` only reports PNormal for a
            -- zero-or-one-argument function. compileNormalExpr strips the
            -- lambdas anyway, and a two-argument helper is exactly as much a
            -- Normal shortcut as a one-argument one
            -- (task normal-shortcut-crashes-through-function-call).
            if (ptUnderLambdas == PNormal || ptUnderLambdas == PLogNormal) && isNormalExtractable binding then
              Just (toNormalDecl name . cutoffBinding <$> compileNormalExpr (meta progTypeEnv) binding)
            else
              Nothing
        baseFunGroup = IRFunGroup {groupName=name, writeLogitsFun=writeLogitsF, sampleDomain=fmap multiValueToIR sampleDom, maskVariantOf=Nothing,
          integFun = presentVariant integE,
          probFun = presentVariant probE,
          genFun = presentVariant genE,
          normalFun = presentVariant normalE,
          refusedVariants = refusedVariant "gen" genE ++ refusedVariant "prob" probE
                            ++ refusedVariant "integ" integE ++ refusedVariant "normal" normalE
                            ++ intractableRefusal "prob" noProb ++ intractableRefusal "integ" noInteg
                            ++ [ ("writeLogits", VariantRefusal
                                    "writeLogits: the output has a log-normal Float slot, which the Gaussian (mu, sigma) layout cannot hold (it would label the underlying Normal's parameters as the output's own)" "")
                               | isNothing writeLogitsF, not (null nonGaussianNormals) ],
          groupDoc="Function group " ++ name}
        -- A variant absent because its pType is intractable is otherwise absent
        -- without a reason. When the intractability starts at a comparison
        -- with no closed form for its operands, say so (task
        -- uniform-below-random-threshold-no-forward: @draw x = Uniform in
        -- (x < 0.5, Uniform < x)@ compiled with exit 0 and no word on why
        -- the probability function was missing), and likewise at a binding no
        -- inference engine applies to (task engine-applicability-as-data).
        -- Any other intractable root names the node its 'Bottom' starts at
        -- ('bottomOrigin', task bottom-verdict-records-no-refusal-reason).
        intractableRefusal lbl suppressed
          | suppressed || admittedPT pt = []
          | otherwise = [ (lbl, VariantRefusal why cn)
                        | Just (why, cn) <- [comparisonWithoutClosedForm binding <|> bindingWithoutEngine laws binding <|> bottomOrigin binding] ]
        -- Generate per-component normal functions for tuple outputs
        tupleNormalGroups = generateTupleComponentNormalFunctions (meta progTypeEnv) name binding
        tupleNormalFuns = map fst tupleNormalGroups
        -- Normal functions whose (mu, sigma) are those of an underlying Normal (a log-normal's
        -- (mu_log, sigma)), not of the output itself: writeLogits' Gaussian slots must not read
        -- them (task writelogits-labels-lognormal-as-gaussian).
        nonGaussianNormals =
          [ name ++ "_normal" | ptUnderLambdas == PLogNormal ]
          ++ [ fromMaybe (groupName g) (componentNormalName (groupName g)) | (g, False) <- tupleNormalGroups ]
        -- One extra 'IRFunGroup' per 'extraSemirings' entry (task
        -- semiring-parametric-marginals, design materialized-marginals-semiring
        -- Tier 1): "<name>_<suffix>" (e.g. "main_map"), with ONLY 'probFun'
        -- populated, compiled by the exact same 'toIRInferenceSave' call as
        -- 'baseFunGroup's own 'probFun' -- the sole difference is 'metaBase'
        -- carrying the requested 'semiringFamily' instead of 'SRSumProduct', so
        -- 'semiringOf' (and every one of 'prodP'/'mixP'/'enumSumP'/the leaf
        -- combinators built on it) picks the alternate 'Semiring' with no
        -- change to the recursive compilation code itself. A distinct group,
        -- not a field on 'baseFunGroup', because every downstream generic pass
        -- (tensor lowering, select pass, the optimizer, the generate-backed
        -- guard, branch-count stripping, and every backend's codegen) already
        -- maps over 'IREnv's group list uniformly, so this needs no changes
        -- there at all -- and it is what lets several semirings land in the
        -- same output file as ordinary named entry points, per the task's
        -- acceptance criteria, rather than a whole-artifact mode switch.
        --
        -- Scope cuts, both documented on 'extraSemirings' itself: no
        -- 'integFun'/'genFun'/'normalFun'/'writeLogitsFun' (CDF and generation have
        -- no settled meaning under max-product), and no topK interaction (the
        -- 'acc_prob' extra parameter/'TOP_K_CUTOFF' plumbing 'baseFunGroup's
        -- own 'probFun' has under 'topKThreshold' is not replicated here).
        extraFunGroups =
          [ IRFunGroup { groupName = name ++ "_" ++ semiringSuffix fam, writeLogitsFun = Nothing, sampleDomain = Nothing, maskVariantOf = Nothing
                        , integFun = Nothing
                        , probFun = presentVariant extraProbE
                        , refusedVariants = refusedVariant "prob" extraProbE
                        , genFun = Nothing
                        , normalFun = Nothing
                        , groupDoc = "Function group " ++ name ++ " under the " ++ show fam ++ " semiring" }
          | fam <- extraSemirings conf
          , let extraProbE =
                  if not noProb && admittedPT pt then
                    let metaExtra = (meta progTypeEnv) { semiringFamily = fam }
                        compileBody m = runCompile m (toIRInferenceSave m False binding (IRVar queryParamName))
                    in Just (appendDoc guardNote . toProbDecl name . IRLambda queryParamName . guardQuery "p" <$> compileBody metaExtra)
                  else Nothing ]
    in [baseFunGroup] ++ tupleNormalFuns ++ extraFunGroups) (functions p))
  (map irADTDecl progADTs)
  -- The cutoff must live in the same space as the accumulated probability it's
  -- compared against: under logSpace that's log(thresh), not the raw linear
  -- threshold. The comparison operators themselves (OpLessThan/OpGreaterThan)
  -- stay unchanged either way -- log is a monotone increasing transform, so
  -- ordering against the cutoff is preserved without touching the comparisons.
  -- TOP_K_CUTOFF is only the default for the runtime 'topKCutoffParamName'
  -- parameter; nothing in the compiled functions reads it, so a caller may pass
  -- any other cutoff (in the same space) without recompiling.
  -- ACC_PROB_INIT mirrors TOP_K_CUTOFF's marker-const idiom: the value a
  -- caller must seed the extra acc_prob parameter with at the query root
  -- (linear 1.0, or log-space 0.0). Both are read back by 'SPLL.Prelude.runProbNamedC'.
  (case topKThreshold conf of
    Just thresh -> [(topKCutoffName, VFloat (if logSpace conf then log thresh else thresh)),
                     (accProbInitName, VFloat (if logSpace conf then 0.0 else 1.0))]
    Nothing     -> [])

  where
    -- Under topK every probability and integrate function takes the cutoff as
    -- a runtime parameter, so one compile answers any threshold (task
    -- runtime-parametric-topk-threshold); the TOP_K_CUTOFF const above is only
    -- the default a caller passes.
    cutoffLambda = if isJust (topKThreshold conf) then IRLambda topKCutoffParamName else id
    -- A generate or normal body has no cutoff parameter, yet it can call a
    -- probability function: a 'collapse' operand's mixture weighs its arms by
    -- its condition's probability, and the condition may be a call. That call
    -- is compiled 'unpruned' (accumulated probability infinite), so no arm is
    -- cut whatever the cutoff; the body binds the parameter's name to the
    -- default so the call's argument is in scope.
    cutoffBinding = if isJust (topKThreshold conf) then underParams else id
    underParams (IRLambda n b) = IRLambda n (underParams b)
    underParams b
      | readsCutoff b = IRLetIn topKCutoffParamName (IRVar topKCutoffName) b
      | otherwise = b
    readsCutoff (IRVar n) = n == topKCutoffParamName
    readsCutoff e = any readsCutoff (getIRSubExprs e)
    -- The four rungs a probability and an integrate function are compiled for.
    admittedPT pt' = pt' == Deterministic || pt' == Integrate || pt' == PNormal || pt' == PLogNormal
    presentVariant :: Maybe (Either VariantRefusal IRFunDecl) -> Maybe IRFunDecl
    presentVariant e = e >>= either (const Nothing) Just
    refusedVariant :: String -> Maybe (Either VariantRefusal IRFunDecl) -> [(String, VariantRefusal)]
    refusedVariant lbl e = [ (lbl, r) | Just (Left r) <- [e] ]
    toGenDecl name expr = (expr, "Generates a random sample of the " ++ name ++ " function")
    toProbDecl name expr =
      (expr, "Calculates the probability of the sample parameter being returned from the " ++ name ++ "function")
    toIntegDecl name expr = (expr, "Calculates the probability of the sample parameter being less than or equal to the " ++ name ++ " function")
    toNormalDecl name expr = (expr, "Returns (mu, sigma) normal distribution parameters for the " ++ name ++ " function")
    -- accProb starts at the semiring's multiplicative identity: linear 1.0, or
    -- log-space 0.0 (log 1). Hardcoding VFloat 1.0 here silently discarded all
    -- probability mass under logSpace, since every branch's accumulated weight
    -- was then a linear 1.0 multiplied against log (negative) per-branch terms
    -- (task topk-logspace-unsound).
    meta te = CompilerMetadata conf fcDat te progADTs p (srOne (mkSemiring SRSumProduct (logSpace conf))) verdicts sharedSets Set.empty detGens cyclicGens SRSumProduct reinferC Set.empty [] laws Map.empty True
    reinferC = reinferCtx fcDat p
    -- One walk of the whole program, shared by every 'meta' built below.
    verdicts = materializationVerdicts p
    sharedSets = materializationScopes p
    -- Likewise one call-graph fixpoint, shared: which generate functions are
    -- deterministic when applied to deterministic arguments.
    detGens = Set.fromList [n ++ "_gen" | (n, True) <- Map.toList (functionSummaries p)]
    -- The call graph over-approximates exactly as 'ModalityInfer.summaries'
    -- does (referenced names taken flat), which can only enlarge a cycle and
    -- so only ever refuses more.
    cyclicGens =
      let decls = functions p
          declNames = Set.fromList (map fst decls)
          callees b = Set.toList (Set.intersection declNames (containedVars varsOfExpr b))
      in Set.fromList [ n ++ "_gen"
                      | CyclicSCC grp <- stronglyConnComp [ (n, n, callees b) | (n, b) <- decls ]
                      , n <- grp ]
    extractParamNames (Expr _ (Lambda name lambdaBody)) = name : extractParamNames lambdaBody
    extractParamNames _ = []
    stripLambdas (Expr _ (Lambda _ lambdaBody)) = stripLambdas lambdaBody
    stripLambdas e = e


-- | Run one variant's compilation. A 'Left' is a static refusal (see
-- 'refuse'): the variant is then absent, with that reason recorded on its group.
runCompile :: CompilerMetadata -> CompilerMonad PResult -> Either VariantRefusal IRExpr
runCompile meta codeGen = generateLetInBlock meta <$> (runCompilerMonad $ do
  res <- codeGen
  case unP (rProb res) of
    IRLambda _ _ -> return res
    _ -> setVariables [("l_r", packResult res)] >>
                return (unpackResult "l_r")
  --
  )

generateLetInBlock :: CompilerMetadata -> Open PResult -> IRExpr
generateLetInBlock _ codeGen = closeExpr codeGen $ \res ->
  case unP (rProb res) of
    p@(IRLambda _ _) -> p --Dont make tuple out of lambdas, as the snd (and thr) element don't contain information anyway
    _ -> packResult res

-- | Compile a PNormal/PLogNormal expression to a function returning (mu, sigma) as
-- an @IRConstruct TgTuple@ pair.  Lambda wrappers are preserved so the result has
-- the same arity as the original binding; parameter types are added to the type
-- environment so that inner Var references resolve correctly.
compileNormalExpr :: CompilerMetadata -> Expr -> Either VariantRefusal IRExpr
compileNormalExpr = compileNormalWith toIRNormal

-- | 'compileNormalExpr' with the (mu, sigma) extraction of the stripped body given.
compileNormalWith :: (CompilerMetadata -> Expr -> CompilerMonad (IRExpr, IRExpr))
                  -> CompilerMetadata -> Expr -> Either VariantRefusal IRExpr
compileNormalWith extract meta (Expr _ (Lambda name subExpr)) =
  let newMeta = meta { typeEnv = (name, (rType (getTypeInfo subExpr), False)) : typeEnv meta }
  in IRLambda name <$> compileNormalWith extract newMeta subExpr
compileNormalWith extract meta expr = do
  o <- runCompilerMonad (extract meta expr)
  return (closeExpr o (\(mu, sigma) -> IRConstruct TgTuple [mu, sigma]))

-- | True when the expression (with lambdas stripped) has its own toIRInference
-- handler and cannot be processed by toIRNormalParams.  Mirrors the
-- hasOwnInferenceHandler predicate used by toIRInference.
isNormalExtractable :: Expr -> Bool
isNormalExtractable (Expr _ (Lambda _ lambdaBody))            = isNormalExtractable lambdaBody
isNormalExtractable (Expr _ (Apply  _ _))               = False
isNormalExtractable (Expr _ (IfThenElse _ _ _))         = False
isNormalExtractable (Expr _ (InjF (Named "Cons")  _))   = False
isNormalExtractable (Expr _ (InjF (Named "TCons") _))   = False
isNormalExtractable _                            = True

-- | Per-component normal functions for the Continuous positions of a structured
-- output: tuple components, Either payloads and ADT fields, at any nesting depth.
-- A position is named by the same path scheme 'SPLL.AutoNeural.requiredNormalFns'
-- uses (@_fst@/@_snd@, @_left@/@_right@, @_<Ctor>_<field>@), so @main = Pos Normal
-- Normal@ yields @main_normal_Pos_0@ and @main_normal_Pos_1@.
--
-- A position below a constructor holds the payload's law *given* that constructor
-- (task writelogits-continuous-leaf-under-sum-type). That is the leaf's own law only
-- when the leaf is the one expression that can produce the position: the walk goes
-- through the outer parameter lambdas, tuple and constructor applications and @if@
-- arms, and stops at anything else. A position is generated only when exactly one
-- stopped-at expression lies on or above it -- two are a mixture (refused until
-- encode-07's @collapse@), and an opaque one above it (a call, a variable, a @let@)
-- may produce it unseen. Since the walk never enters a @let@, the leaf shares no
-- random variable with the conditions that select it, so the arm's conditioning
-- does not change its law (a gated variable's truncated law is the case this rules
-- out). The leaf must still be one Normal by its own modality
-- ('generateComponentNormalFunction'). A dead arm needs nothing here: writeLogits
-- guards it ('SPLL.AutoNeural.deadSlotFill').
--
-- A network read's own slots (task writelogits-dropped-for-read-passthrough-continuous-leaf).
-- A read with a plan is Gaussian in every Continuous slot, each conditional on its
-- constructor, so a stopped-at leaf that *is* a read, or a constructor-guarded
-- projection of one -- field accessors and @fst@/@snd@ over a read, or over a
-- variable a @draw@ bound to one -- holds the read's slots below the projected
-- position, and gets a normal function per slot reading its (mu, sigma)
-- ('readNNSlotNormal'). So the walk enters a @draw@ (an applied lambda) whose
-- argument is such a read projection, and then must not let the read's
-- variable condition the leaf: an @if@ whose condition reads it is opaque (a
-- stopped-at expression), unless the condition reads it only through
-- constructor tests (@isObj (ob1 sc)@), which condition no Continuous slot
-- beyond the constructor its law is already given. A leaf that transforms a
-- read (@px (ob1 sc) - 1.0@) is not a projection and stays refused, as does a
-- position two arms produce.
-- Functions are registered via the _component_ prefix mechanism in reduceIREnv.
generateTupleComponentNormalFunctions :: CompilerMetadata -> String -> Expr -> [(IRFunGroup, Bool)]
generateTupleComponentNormalFunctions meta baseName expr =
  catMaybes
    [ generateComponentNormalFunction meta (baseName ++ "_normal" ++ concat path) (wrap leaf) (getTypeInfo leaf)
    | (env, path, leaf) <- occurrences, not (null path), soleProducer path
    , isNothing (readProjection env leaf)
    , Set.null (freeVarsExpr leaf `Set.intersection` Set.fromList (map fst env)) ]
  -- A network read's fields are Gaussian by the read-logits plan itself (each field
  -- conditional on its constructor), so every Continuous slot of its plan below the
  -- projected position is one.
  ++ [ (componentNormalGroup fullName
         (compileNormalWith (\m e -> readNNSlotNormal m k e) meta (wrap readE)), True)
     | (env, path, leaf) <- occurrences, soleProducer path
     , Just (readE, plan, acc) <- [readProjection env leaf]
     , (slotSteps, k) <- continuousSlotPaths plan
     , Just below <- [stripPrefix acc slotSteps]
     , not (null path && null below)
     , let fullName = baseName ++ "_normal" ++ concat path ++ concat below ]
  where
    (wrap, outBody) = stripOuter expr id
    stripOuter (Expr ti (Lambda name lambdaBody)) w = stripOuter lambdaBody (\e -> w (Expr ti (Lambda name e)))
    stripOuter e w = (w, e)
    outerParams = lambdaParams expr
    lambdaParams (Expr _ (Lambda name lambdaBody)) = Set.insert name (lambdaParams lambdaBody)
    lambdaParams _ = Set.empty
    ctorNames = [ c | decl <- adtDecls meta, (c, _) <- constructors decl ]
    ctorTests = [ "is" ++ c | c <- ctorNames ]
    fieldPaths = [ (field, "_" ++ c ++ "_" ++ show j)
                 | decl <- adtDecls meta, (c, fields) <- constructors decl
                 , (j, (field, _)) <- zip [0 :: Int ..] fields ]
    occurrences = walk [] [] outBody
    -- env: draw-bound variables whose value is a read projection, resolved.
    walk env path e@(Expr _ f) = case f of
      InjF (Named "TCons") [a, b] -> walk env (path ++ ["_fst"]) a ++ walk env (path ++ ["_snd"]) b
      InjF (Named "left") [a]     -> walk env (path ++ ["_left"]) a
      InjF (Named "right") [a]    -> walk env (path ++ ["_right"]) a
      InjF (Named c) args | c `elem` ctorNames ->
        concat [ walk env (path ++ ["_" ++ c ++ "_" ++ show j]) a | (j, a) <- zip [0 :: Int ..] args ]
      IfThenElse c a b | conditionOk env c -> walk env path a ++ walk env path b
      Apply (Expr _ (Lambda x drawBody)) arg
        | Just r <- readProjection env arg -> walk ((x, r) : env) path drawBody
      _ -> [(env, path, e)]
    soleProducer path = length [ () | (_, q, _) <- occurrences, q `isPrefixOf` path ] == 1
    -- The network read a projection chain ends in, its plan, and the chain's path
    -- in the plan's slot naming scheme.
    readProjection env e@(Expr _ f) = case f of
      ReadNN _ _
        | Just (_, plan, _) <- planReadOf meta e
        , freeVarsExpr e `Set.isSubsetOf` outerParams -> Just (e, plan, [])
      Var x | Just r <- lookup x env -> Just r
      InjF (Named "fst") [a] -> extend "_fst" <$> readProjection env a
      InjF (Named "snd") [a] -> extend "_snd" <$> readProjection env a
      InjF (Named n) [a] | Just step <- lookup n fieldPaths -> extend step <$> readProjection env a
      _ -> Nothing
      where extend step (r, plan, acc) = (r, plan, acc ++ [step])
    -- A condition may read a draw-bound read only through constructor tests.
    conditionOk env c = Set.null (freeVarsExpr (stripTests env c) `Set.intersection` Set.fromList (map fst env))
    stripTests env (Expr ti f) = case f of
      InjF (Named t) [a] | t `elem` ctorTests, isJust (readProjection env a) -> Expr ti (Constant (VBool True))
      _ -> Expr ti (fmap (stripTests env) f)

-- | Generate a single per-component normal function if the expression is extractable and PNormal/PLogNormal.
-- Stored in normalFun field and registered via _component_ prefix in reduceIREnv (bare name, no suffix).
-- The flag is whether the component is Gaussian: a PLogNormal one returns the parameters of the
-- underlying Normal (mu_log, sigma), which a writeLogits Gaussian slot must not be filled from
-- (task writelogits-labels-lognormal-as-gaussian).
generateComponentNormalFunction :: CompilerMetadata -> String -> Expr -> TypeInfo -> Maybe (IRFunGroup, Bool)
generateComponentNormalFunction meta fullName expr ti
  | (pType ti == PNormal || pType ti == PLogNormal) && isNormalExtractable expr =
      Just (componentNormalGroup fullName (compileNormalExpr meta expr), pType ti == PNormal)
  | otherwise = Nothing

-- | The group holding one output component's normal function.
componentNormalGroup :: String -> Either VariantRefusal IRExpr -> IRFunGroup
componentNormalGroup fullName compiled =
  IRFunGroup (componentNormalGroupPrefix ++ fullName)
    Nothing
    Nothing
    Nothing
    Nothing
    (either (const Nothing) (\c -> Just (c, "Per-component normal extraction for output component: " ++ fullName)) compiled)
    ""
    [ ("normal", r) | Left r <- [compiled] ]
    -- No prob function, so no query domain to enumerate (M3).
    Nothing
    Nothing

-- Return type (name, rType, hasInferenceFunctions)
getGlobalTypeEnv :: Program -> TypeEnv
getGlobalTypeEnv p = funcEnv ++ implicitFuncEnv ++ neuralEnv
  where funcEnv = map (\(name, expr) -> (name, (rType (getTypeInfo expr), True))) (functions p)
        implicitFuncEnv = map (\(name, rt) -> (name, (rt, False))) (implicitFunctionsRTypeProg p)
        neuralEnv = map (\(name, rt, _) -> (name, (rt, False))) (neurals p)

-- | Does the node carry an enumerable domain ('SPLL.Analysis.enumerableDomain',
-- the one producer of that fact)?
isEnumerable :: [Tag] -> Bool
isEnumerable = isJust . enumerableDomain

-- | The first comparison (@<@\/@>@) in an expression that modality inference
-- left intractable although both its operands are tractable -- the node where
-- 'SPLL.Typing.ModalityInfer.compareGround' found no closed form for the pair
-- -- with a diagnostic and its chain name.
comparisonWithoutClosedForm :: Expr -> Maybe (String, ChainName)
comparisonWithoutClosedForm e@(Expr ti f) = case f of
  InjF (Named op) [a, b]
    | op `elem` ["lt", "gt"], pType ti == Bottom, tractable a, tractable b ->
        Just (why op, chainName ti)
  _ -> listToMaybe (mapMaybe comparisonWithoutClosedForm (getSubExprs e))
  where
    tractable x = pType (getTypeInfo x) `elem` [Deterministic, Integrate, PNormal, PLogNormal]
    why op = "the comparison `" ++ (if op == "lt" then "<" else ">") ++ "`"
          ++ maybe "" ((" at " ++) . spanPretty) (srcPos ti)
          ++ " has no closed form for its two random operands. NeST measures a comparison"
          ++ " when one side is deterministic, both sides are Gaussian, both sides are"
          ++ " enumerable, or one side is enumerable and the two read no random variable"
          ++ " in common"

-- | The first random binding in an expression that no inference engine
-- applies to -- its applied lambda's certificate ('lawTable') lists none, so
-- the modality engine bound it sample-only (task engine-applicability-as-data)
-- -- with a diagnostic and its chain name.
bindingWithoutEngine :: LawTable -> Expr -> Maybe (String, ChainName)
bindingWithoutEngine laws e@(Expr _ f) = case f of
  Apply (Expr lti (Lambda x _)) _
    | Just (ModalityInfer.Law _ (ModalityInfer.JBinding [])) <- Map.lookup (chainName lti) laws ->
        Just (why ("the binding of '" ++ x ++ "'") lti, chainName lti)
  -- A named callee's binding, recorded on its call (task
  -- named-callee-binding-not-floored). The argument first: it is evaluated
  -- before the call binds it.
  Apply g a
    | Nothing <- bindingWithoutEngine laws a
    , Just (ModalityInfer.Law _ (ModalityInfer.JBinding [])) <- Map.lookup (ModalityInfer.callBindingKey (chainName ti)) laws ->
        Just (why ("the parameter bound by the call" ++ callee g) ti, chainName ti)
  _ -> listToMaybe (mapMaybe (bindingWithoutEngine laws) (getSubExprs e))
  where
    ti = getTypeInfo e
    callee g = case fst (flattenApplySpine g) of
      Expr _ (Var n) -> " of '" ++ n ++ "'"
      _ -> ""
    why what lti = "no inference engine applies to " ++ what
      ++ maybe "" ((" at " ++) . spanPretty) (srcPos lti)
      ++ ": its value is random and the body reads it, but it is not enumerable,"
      ++ " not a neural plan read, not point-invertible from the observation, has no"
      ++ " affine Gaussian form flowing into one consumer or jointly into at most "
      ++ show ModalityInfer.jointAffineMaxSlots ++ " tuple fields, and the observation has no"
      ++ " set-valued inverse onto it. The binding is sample-only, and so is the function"

-- | Where a 'Bottom' verdict starts, for a function whose root modality
-- inference typed 'Bottom' and neither 'comparisonWithoutClosedForm' nor
-- 'bindingWithoutEngine' explains (task bottom-verdict-records-no-refusal-reason:
-- @Normal + Uniform@ compiled generate-only with no word on why). Descends
-- through 'Bottom' nodes into their first 'Bottom' operand; the node none of
-- whose operands is 'Bottom' is where the rule itself returned 'Bottom', and
-- the diagnostic names it, its source position and its operands' laws. A
-- curried call is one node, its spine head and its arguments the operands, so
-- @f x y@ is named "the call of 'f'" rather than by its inner partial
-- application. A call of a function that is itself sample-only says so: that
-- function's own group carries the reason.
bottomOrigin :: Expr -> Maybe (String, ChainName)
bottomOrigin e@(Expr ti _)
  | not (isBottom e) = Nothing
  | (Expr hti (Var f), args) <- callSpine e, pType hti == Bottom =
      Just (phrase ((if null args then "" else "the call of ") ++ "'" ++ f ++ "'")
              ++ " is sample-only because '" ++ f ++ "' is: its own probability variant is refused", chainName ti)
  | (Expr _ (Var f), args@(_:_)) <- callSpine e =
      case filter isBottom args of
        (a:_) -> bottomOrigin a
        [] -> Just (rule ("the call of '" ++ f ++ "'") "arguments" args, chainName ti)
  | otherwise = case node e of
      -- The arguments first: in a let redex @(\x -> body) arg@ a 'Bottom'
      -- argument is the origin, and the body only reads it.
      Apply {} | (hd, args) <- callSpine e, (b:_) <- filter isBottom (args ++ [hd]) ->
        bottomOrigin b
      Apply {} | (hd, args) <- callSpine e -> Just (rule "the application" "operands" (hd : args), chainName ti)
      _ -> case filter isBottom (getSubExprs e) of
        (c:_) -> bottomOrigin c
        [] -> Just (rule (nodeName e) "operands" (getSubExprs e), chainName ti)
  where
    isBottom x = pType (getTypeInfo x) == Bottom
    -- The head and arguments of a curried application; a non-application is
    -- its own head.
    callSpine x = case node x of
      Apply g a -> let (h, as) = callSpine g in (h, as ++ [a])
      _ -> (x, [])
    phrase what = what ++ maybe "" ((" at " ++) . spanPretty) (srcPos ti)
    rule what kind ops =
      phrase what ++ " has no inference rule for its " ++ kind
      ++ (if null ops then "" else " " ++ listPhrase (map operand ops))
      ++ ": NeST computes no density or CDF for this combination, so it is"
      ++ " sample-only, and so is the function"
    listPhrase xs = case reverse xs of
      (l:r@(_:_)) -> intercalate ", " (reverse r) ++ " and " ++ l
      _ -> concat xs
    operand x = operandName x ++ " (" ++ lawName (pType (getTypeInfo x)) ++ ")"
    operandName x = case node x of
      Var n -> n
      Constant v -> "the literal " ++ pPrintValue v
      InjF (Named n) _ -> "a " ++ opName n ++ " expression"
      Apply {} | (Expr _ (Var f), _) <- callSpine x -> "a call of '" ++ f ++ "'"
      _ -> nodeName x
    nodeName x = case node x of
      InjF (Named n) _ -> opName n
      IfThenElse {} -> "the if-then-else"
      Lambda n _ -> "the lambda '\\" ++ n ++ "'"
      ReadNN n _ -> "the neural read of '" ++ n ++ "'"
      Var n -> "'" ++ n ++ "'"
      _ -> printFlat x
    opName n = maybe ("`" ++ n ++ "`") (\s -> "`" ++ s ++ "`") (lookup n surfaceOps)
    surfaceOps = [("plus", "+"), ("mult", "*"), ("lt", "<"), ("gt", ">"), ("neg", "-")]
    lawName p = case p of
      Deterministic -> "deterministic"
      PNormal -> "Gaussian"
      PLogNormal -> "log-normal"
      Integrate -> "random"
      PArr {} -> "a function"
      _ -> show p

-- | The operands of a comparison against a random enumerable bound, when the
-- 'toIRInference' equation of that name applies: @Just (enumIsLeft, enumSide,
-- cdfSide)@. Both sides are random (a Deterministic one has its own
-- equation); exactly one carries an enumerable 'DiscreteValues' domain within
-- the materialization budget (two are the enumerate-both grid's); the other
-- has a CDF; and no random local is read by both, so the joint law is the
-- product of the two operands' own laws. A local fixed by an enclosing
-- enumeration or witness ('recoveredVars') is a value, not a law, and
-- correlates nothing. The ModalityInfer counterpart is 'compareGround'.
-- | The point at which the cumulative query must be asked when a comparison's
-- True outcome is "the random side lies strictly below @b@". The cumulative
-- query is inclusive (@P(X <= b)@), which is the strict mass for a continuous
-- side (the boundary has measure zero) but not for an Int one, whose strict
-- mass is @P(X <= b - 1)@. The other direction, @X > b@, is the complement of
-- the inclusive CDF and needs no step. Without this, @x < y@ answered
-- @P(x <= y)@ once @y@ was enumerated by a sibling operand (task
-- strict-int-less-than-non-strict-when-operand-shared); 'comparisonWorlds'
-- makes the same step on its interval endpoints.
strictBelowBound :: Expr -> IRExpr -> IRExpr
strictBelowBound side b
  | rType (getTypeInfo side) == TInt = IROp OpSub b (IRConst (VInt 1))
  | otherwise = b

enumeratedBoundShape :: CompilerMetadata -> Expr -> Expr -> Maybe (Bool, Expr, Expr)
enumeratedBoundShape meta l r
  | det l || det r = Nothing
  | not (null sharedRandom) = Nothing
  | enumOk l, not (enumerable r), measurable r = Just (True, l, r)
  | enumOk r, not (enumerable l), measurable l = Just (False, r, l)
  | otherwise = Nothing
  where
    det e = pType (getTypeInfo e) == Deterministic
    enumerable e = isEnumerable (tags (getTypeInfo e))
    enumOk e = enumerable e && enumerationWithinMaterializationBudget meta (tags (getTypeInfo e))
    measurable e = pType (getTypeInfo e) `elem` [Integrate, PNormal, PLogNormal]
    sharedRandom = [ v | v <- Set.toList (Set.intersection (freeVarsExpr l) (freeVarsExpr r))
                       , isLocal v, v `notElem` recoveredVars meta ]
    isLocal v = case lookup v (typeEnv meta) of
      Just (t, False) -> not (isTArrowType t)
      _ -> False

-- | True when `Apply l v` should be compiled by enumerating the argument's discrete
-- support (marginalising over a random draw). This requires:
--   * the applied function is conditional (its body is enumerable-compilable, not
--     something forward chaining must algebraically invert), and
--   * the argument is a *probabilistic* discrete draw -- it carries DiscreteValues and
--     is not Deterministic. The Deterministic exclusion is essential: a constant or
--     deterministic input (e.g. `dice 4.0`, where `4.0` carries a DiscreteValues tag)
--     is a fixed value with nothing to marginalise over, and must take the ordinary
--     application path instead of being enumerated.
--   * the application is saturated -- its result is a value, not another
--     function. Enumerating a *partial* application would generate a closure and
--     compare it against the sample, which is not a comparison at all (the
--     interpreter rejects it: "Equals can only evaluate on two values").
--     Analysis tags only saturated applications ('SPLL.Analysis.applyTags'),
--     but this is stated here because it is a precondition of enumerating, not
--     a consequence of that. A saturated curried spine whose random argument
--     is the last one is 'curriedEnumerableCallee''s case, not this one.
-- | Peel a curried application spine (@Apply (Apply (Apply f a) b) c@) down to
-- its head and the left-to-right list of arguments applied to it
-- (@(f, [a, b, c])@). Used to build a whole saturated call to a top-level
-- function in one shot instead of one 'IRApply' per source-level argument
-- (task curried-call-spine-needs-optimizer-to-typecheck).
flattenApplySpine :: Expr -> (Expr, [Expr])
flattenApplySpine = go []
  where
    go args (Expr _ (Apply l v)) = go (v : args) l
    go args e = (e, args)

-- | The enumeration engine's applicability ('SPLL.Analysis.enumerableApplication'),
-- in this compile's program.
isEnumerableApplication :: CompilerMetadata -> Expr -> Expr -> Bool
isEnumerableApplication meta l v = isJust (enumerableApplication (fcData meta) (compilingProgram meta) l v)

-- | Is the domain this enumerable application would materialize small enough to
-- be worth materializing? Reads the same 'DiscreteValues' tag
-- 'enumerateAppliedLambda' will use (its @head@ of the tag list) and measures its
-- cardinality against 'materializationCardinality' -- the same budget
-- 'SPLL.Analysis.materializationDomain' enforces for Tier-0 marginal
-- materialization, which this path previously escaped.
--
-- The count comes from 'multiValueCardinality', NOT from @length
-- (multiValueToValueList mv)@: the list is the cross-product whose size is
-- precisely what is being refused, so counting it by building it would pay the
-- cost the guard exists to avoid. The 'Integer' count is clamped into 'Int' at
-- one above the bound before the budget check, which cannot change the verdict
-- (anything above the bound is over budget) and keeps an astronomically large
-- product from having to fit a machine word.
--
-- 'Nothing' (no tag, or a non-finite domain) answers 'False': there is no domain
-- to enumerate, so this arm must not claim the node. 'isEnumerableApplication'
-- has already established a tag exists, so this is a total-function guard
-- rather than a reachable case.
enumerationWithinMaterializationBudget :: CompilerMetadata -> [Tag] -> Bool
enumerationWithinMaterializationBudget meta tgs = case [mv | DiscreteValues mv <- tgs] of
  (mv:_) -> maybe False withinBudget (enumeratedCount mv)
  []     -> False
  where
    bound = materializationCardinality (compilerConfig meta)
    withinBudget n = withinMaterializationBudget bound (fromInteger (min n (toInteger bound + 1)))

-- | How many values 'enumerateAppliedLambda' would loop over: the length of
-- 'multiValueToValueList', computed without building it. This is the budget
-- gate's count, and it must measure exactly that list, because the gate is a
-- refusal to blow up and nothing else -- any domain it declines for another
-- reason is silently rerouted.
--
-- It differs from 'multiValueCardinality' in one place: an EMPTY enumeration
-- counts as zero values rather than "no domain". A value known to be @right
-- ..@ is tagged @MultiEither (MultiDiscretes []) rs@, whose list has exactly
-- @rs@'s values; 'multiValueCardinality' answers 'Nothing' there (it mirrors
-- 'multiValueIsFinite', which rejects an empty enumeration), and the gate then
-- declined a two-value domain as if it were unbounded
-- (task enumeration-budget-gate-misses-nested-application; the program is
-- test/cases/let-bindings/enumDeadLetFreshDrawTuple, formerly the known issue
-- fuzzLetWitnessGenerateBackedFallback). 'Nothing' is
-- kept for the leaves with no enumerable list at all.
enumeratedCount :: MultiValue -> Maybe Integer
enumeratedCount mv = case mv of
  MultiContinuous  -> Nothing
  MultiAuto        -> Nothing
  MultiTypeRef _   -> Nothing
  MultiDiscretes vs -> Just (toInteger (length vs))
  MultiTuple a b   -> (*) <$> enumeratedCount a <*> enumeratedCount b
  MultiEither a b  -> (+) <$> enumeratedCount a <*> enumeratedCount b
  MultiADT cs      -> sum <$> mapM (fmap product . mapM enumeratedCount . snd) cs

-- ===== Decomposability gate (design decomposability-gate-shared-latent) =====
--
-- A static analysis answering, for a binary enumerable InjF node, whether its
-- two operands may share an *enumerated latent* -- a 'let'-bound enumerable,
-- non-deterministic value that both operands' subtrees read, directly or
-- through tuple/ADT components or a user-function's parameters. If they do,
-- the operands are NOT independent and must not be tabulated (weighted and
-- summed) separately; the correct answer requires enumerating the shared
-- latent jointly. This is the correctness precondition for a future
-- per-operand marginal tabulation (design materialize-discrete-marginals);
-- it is pure analysis with no consumer yet, so it does not gate any of this
-- module's existing compilation decisions and changes no emitted code. See
-- TestInternals for direct unit coverage of the predicate.
--
-- Mechanism: track, per in-scope local variable, the set of latent chain
-- names ('LatentScope') its value structurally depends on -- 'Nothing' means
-- unknown/unanalysable rather than "no dependency", so it propagates through
-- later reads of that variable instead of silently looking independent. A
-- scope is NOT optional: an operand's free variables only resolve relative
-- to the 'let's that lexically enclose it, so the gate must be queried with
-- the scope in effect at that point in the program (see 'injFLatentVerdicts'
-- for a whole-program walk that builds it correctly; querying with an empty
-- scope on an operand pulled from deep inside nested 'let's silently answers
-- "independent" for everything, which is the false negative this analysis
-- exists to avoid).
--
-- A 'let x = v in body' (@Apply (Lambda x body) v@, 'bindLatent') looks up
-- whatever 'v' itself depends on and, if 'v' is itself a fresh enumerable
-- non-deterministic draw, mints a new latent identity keyed by 'v's own
-- chain name -- so two textually identical-looking draws bound by two
-- distinct 'let's are never conflated (chain names are unique per AST
-- occurrence). A saturated call to a top-level function needs no body
-- inlining to catch latents crossing the call boundary: since SPLL has no
-- closures over a caller's 'let's, a callee can only see its own parameters,
-- so the latent set of `f a1 .. an` is exactly the union of the arguments'
-- latent sets, and the generic 'Apply'-chain case below already computes
-- that by unrolling currying. Anything this can't see through -- a
-- first-class 'Lambda' value reached anywhere other than directly as a
-- 'let' RHS -- reports unknown ('Nothing'), which 'sharesEnumeratedLatent'
-- treats conservatively as "may share": an unnecessary refusal costs
-- performance, a missed one costs correctness silently.
type LatentScope = Map.Map String (Maybe (Set.Set ChainName))

latentDependencies :: LatentScope -> Expr -> Maybe (Set.Set ChainName)
latentDependencies scope (Expr _ (Var x))       = Map.findWithDefault (Just Set.empty) x scope
latentDependencies _     (Expr _ (Constant _))  = Just Set.empty
latentDependencies _     (Expr _ (Lambda _ _))  = Nothing
latentDependencies scope (Expr _ (ThetaI e _))  = latentDependencies scope e
latentDependencies scope (Expr _ (Subtree e _)) = latentDependencies scope e
latentDependencies scope (Expr _ (ReadNN _ e))  = latentDependencies scope e
latentDependencies scope (Expr _ (IfThenElse c t e)) =
  mconcat <$> mapM (latentDependencies scope) [c, t, e]
latentDependencies scope (Expr _ (InjF _ params)) =
  mconcat <$> mapM (latentDependencies scope) params
latentDependencies scope (Expr _ (Apply (Expr _ (Lambda x lambdaBody)) v)) =
  latentDependencies (bindLatent scope x v) lambdaBody
latentDependencies scope (Expr _ (Apply l v)) =
  mconcat <$> mapM (latentDependencies scope) [l, v]

-- | Extend a 'LatentScope' with a 'let x = v in ...' binding: 'x' depends on
-- whatever 'v' depends on, plus (if 'v' is itself a fresh enumerable
-- non-deterministic draw) a new latent identity of its own. Shared between
-- 'latentDependencies' (which needs it to descend into a 'let's body) and
-- 'injFLatentVerdicts' (which needs it to build the scope for OTHER nodes
-- reached later in the same walk) so the two never disagree on what a 'let'
-- binds.
bindLatent :: LatentScope -> String -> Expr -> LatentScope
bindLatent scope x v = Map.insert x xLatent scope
  where
    vTi = getTypeInfo v
    freshLatent
      | isEnumerable (tags vTi) && pType vTi /= Deterministic = Set.singleton (chainName vTi)
      | otherwise = Set.empty
    xLatent = (<> freshLatent) <$> latentDependencies scope v

-- | The gate itself: under the given scope, may these two operands of a
-- binary node (typically a binary enumerable InjF) share an enumerated
-- latent? Conservative on the unknown case -- see 'latentDependencies'.
sharesEnumeratedLatent :: LatentScope -> Expr -> Expr -> Bool
sharesEnumeratedLatent scope l r =
  case (latentDependencies scope l, latentDependencies scope r) of
    (Just ls, Just rs) -> not (Set.disjoint ls rs)
    _                  -> True

-- | True for the exact shape the per-operand tabulation paths above
-- (isEnumerable/isEnumerable && non-Deterministic/non-Deterministic guards
-- on 'left'/'right', e.g. the enumerate-both and invert-one-side InjF
-- clauses) require of a binary InjF's two operands. Today's Analysis pass
-- only tags DiscreteValues on a handful of shapes (ReadNN, InjF-of-enum,
-- discrete-conditioned IfThenElse, Constant, ADT accessors -- see
-- Analysis.md), NOT on the result of an ordinary user-function call; so a
-- node like `(contrib u 1) ++ (contrib u 1)`, whose operands are finite Ints
-- in the shape's own logic but untagged, does not currently satisfy this
-- narrower predicate even though 'sharesEnumeratedLatent' answers it fine.
-- That tag-propagation gap is a separate, pre-existing concern; this
-- predicate names what a consumer wired into the paths above must ALSO
-- require; it deliberately does not filter 'injFLatentVerdicts' itself.
-- Tier 0 marginal materialization is that consumer ('isNestedEnumInjF').
isCandidateBinaryEnumInjF :: Expr -> Expr -> Bool
isCandidateBinaryEnumInjF l r =
     isEnumerable (tags (getTypeInfo l)) && pType (getTypeInfo l) /= Deterministic
  && isEnumerable (tags (getTypeInfo r)) && pType (getTypeInfo r) /= Deterministic

-- | Every binary InjF node inside 'e', paired with the gate's verdict for
-- its own two operands, evaluated under the 'let'-scope actually in effect
-- at that node -- built by this same top-down walk via 'bindLatent', so
-- each node's free variables resolve against exactly the 'let's lexically
-- enclosing it. Deliberately not filtered to 'isCandidateBinaryEnumInjF'
-- (see its doc): the latent-sharing question is well-defined for any binary
-- InjF regardless of today's tag coverage, and a real consumer can intersect
-- with that narrower predicate itself. Exposed purely for direct testing
-- (see TestInternals); not wired into any compilation decision.
injFLatentVerdicts :: Expr -> [(ChainName, Bool)]
injFLatentVerdicts = latentVerdictWalk False

-- | 'injFLatentVerdicts' for the whole program, with bare (non-'let') lambda
-- parameters bound rather than left to default to "depends on no latent" --
-- and keyed by chain name, which is unique program-wide, so one map answers
-- for every function.
--
-- The parameter handling is the difference between an analysis and a
-- CONSUMER-GRADE analysis, and it is the unsound direction if skipped:
-- 'injFLatentVerdicts' walks each function body from an empty scope, so a
-- parameter read is an unbound 'Var' and 'latentDependencies' answers
-- @Just empty@ for it -- making @f x = x ++ x@ (and every latent that reaches
-- a callee through an argument) read as INDEPENDENT. That is harmless for the
-- pure analysis, whose fixtures all query 'main' where the 'let's are in
-- scope, but it is the unsound direction for a materializer, which sees the
-- callee's node too. 'bindLambdaParam' closes it -- defence in depth rather
-- than a live hole, since such a node is not a materialization candidate for
-- an independent reason spelled out there.
materializationVerdicts :: Program -> Map.Map ChainName Bool
materializationVerdicts p =
  Map.fromList (concatMap (latentVerdictWalk True . snd) (functions p))

-- | A binder enclosing a binary InjF node, outermost first: what
-- 'latentVerdictWalk' folds into the node's 'LatentScope'.
data LatentBinder = LetBinder String Expr | ParamBinder ChainName String

-- | Every binary InjF node of the program with the binders enclosing it and its
-- two operands, keyed by chain name: 'materializationVerdicts' before the
-- verdict is taken, so that it can be retaken /given/ some enumerated
-- bindings ('sharesLatentGiven').
materializationScopes :: Program -> Map.Map ChainName ([LatentBinder], Expr, Expr)
materializationScopes p = Map.fromList (concatMap (go [] . snd) (functions p))
  where
    go binders e = case node e of
      InjF _ [l, r] ->
        (chainName (getTypeInfo e), (reverse binders, l, r)) : go binders l ++ go binders r
      Apply (Expr _ (Lambda x lambdaBody)) v -> go (LetBinder x v : binders) lambdaBody ++ go binders v
      Lambda x lambdaBody -> go (ParamBinder (chainName (getTypeInfo e)) x : binders) lambdaBody
      _ -> concatMap (go binders) (getSubExprs e)

-- | The decomposability verdict of 'materializationVerdicts', retaken with the
-- enumerated bindings whose draws (by chain name) are in @fixed@ each holding
-- one value, as they do inside their enumeration loops: such a binding
-- contributes no latent, so two operands that read it and share nothing else
-- are independent given it. Consumed by Tier 0 materialization, whose tables
-- are built inside those loops; this is what lets
-- @draw c = readQ q in match c (readC s1) ++ match c (readC s2) ++ ..@
-- tabulate its per-slot chain inside the loop over @c@ (task
-- shared-enumerated-latent-loses-per-slot-factorization). A variable bound
-- from @c@ inside the loop is fixed along with it, since the scope is rebuilt
-- binder by binder rather than patched afterwards.
--
-- A lambda parameter is fixed along the same lines when every read of it the
-- verdict can see -- in either operand or in an enclosing @let@'s right-hand
-- side -- is 'Deterministic': it is then one value per call, an input rather
-- than a latent, and two operands that both read it are independent given it.
-- That is the shape draw sinking leaves for a product-ADT neural scene,
-- @hit (o1 (readScene s)) + hit (o2 (readScene s)) + ..@, every slot reading
-- the entry's symbol parameter (task
-- product-scene-discrete-count-enumerates-slot-patterns: untabulated, the
-- count enumerated the C(10, k) slot-hit patterns). Done here, not in
-- 'bindLambdaParam', so the occurrence pTypes are forced only at a candidate
-- node the whole-program verdict already flagged (see that function on why
-- forcing them program-wide is not affordable).
sharesLatentGiven :: Set.Set ChainName -> ([LatentBinder], Expr, Expr) -> Bool
sharesLatentGiven fixed (binders, l, r) = sharesEnumeratedLatent (foldl bind Map.empty binders) l r
  where
    bind scope (LetBinder x v)
      | chainName (getTypeInfo v) `Set.member` fixed = Map.insert x (Just Set.empty) scope
      | otherwise = bindLatent scope x v
    bind scope (ParamBinder cn x)
      | all ((== Deterministic) . pType . getTypeInfo) (concatMap (varReads x) visible) =
          Map.insert x (Just Set.empty) scope
      | otherwise = bindLambdaParam scope cn x
    visible = l : r : [v | LetBinder _ v <- binders]
    -- Every 'Var' node named @x@, shadowing ignored: a shadowed read is one
    -- more read to check, which can only keep the parameter's identity.
    varReads x e = case node e of
      Var y | y == x -> [e]
      _ -> concatMap (varReads x) (getSubExprs e)

-- | Shared implementation of the two walks above. @bindVars@ selects
-- whether a bare 'Lambda' binds its parameter ('bindLambdaParam') or is
-- descended into with the parameter left unbound (the historical behaviour
-- 'injFLatentVerdicts' pins).
latentVerdictWalk :: Bool -> Expr -> [(ChainName, Bool)]
latentVerdictWalk bindVars = go Map.empty
  where
    go scope e = case node e of
      InjF _ [l, r] ->
        (chainName (getTypeInfo e), sharesEnumeratedLatent scope l r) : go scope l ++ go scope r
      Apply (Expr _ (Lambda x lambdaBody)) v -> go (bindLatent scope x v) lambdaBody ++ go scope v
      Lambda x lambdaBody | bindVars -> go (bindLambdaParam scope (chainName (getTypeInfo e)) x) lambdaBody
      _ -> concatMap (go scope) (getSubExprs e)

-- | Bind a bare lambda parameter, whose value comes from a call site this walk
-- cannot see, to a latent identity of its OWN -- keyed by the binding lambda's
-- chain name, so it can never collide with a real draw's identity or with
-- another parameter's. Two operands that both read the same parameter therefore
-- report "may share" (@twice x = x ++ x@), while operands reading different
-- parameters stay independent -- which is what lets
-- @main a b = readMNist(a) ++ readMNist(b)@ be tabulated at all.
--
-- Two parameters of the same function CAN receive correlated arguments
-- (@pair (f u) (g u)@), and this does not see that: answering it needs a
-- whole-program call-site aliasing analysis Tier 0 deliberately does not build.
-- What makes the gap unreachable rather than merely unlikely is the compiler's
-- own convention for callee bodies: a parameter is typed 'Deterministic' there
-- (it is fixed by the enumeration the CALLER compiles a probabilistic argument
-- into), and 'Analysis' propagates no 'DiscreteValues' tag through one -- so any
-- operand whose randomness comes from a parameter fails
-- 'isCandidateBinaryEnumInjF' on both counts and never reaches the materializer.
-- Testing the parameter's own pType here instead would be the direct statement
-- of that argument, and is deliberately NOT done: forcing a parameter
-- occurrence's pType is exponential in the number of parameters (~7x per added
-- one, 9s at seven), a pre-existing property of the modality annotations that
-- no other consumer happens to hit.
bindLambdaParam :: LatentScope -> ChainName -> String -> LatentScope
bindLambdaParam scope lambdaCn x =
  Map.insert x (Just (Set.singleton ("param:" ++ lambdaCn ++ ":" ++ x))) scope

-- ===== Tier 0: materialized discrete marginals =====
-- (task materialize-discrete-marginals, design materialized-marginals-semiring)
--
-- THE COST BEING RETIRED. The enumerable-InjF inference paths below compile a
-- point query on `l (+) r` into a loop over l's finite domain whose body
-- re-descends into `l` for every value. That descent is EAGER (pLeft is
-- computed before the topK cutoff, which only gates the right-hand descent),
-- so a nested chain costs T(n) = |D(n-1)| * T(n-1) -- super-exponential, and
-- invisible to every optimizer pass we have: the recomputation is a runtime
-- loop re-entry, not duplicated IR, and CSE deliberately stops at a loop body
-- bodies. Measured (task measure-marginal-recomputation) at 10.7x redundant
-- neural-cell evaluations for a 3-term MNIST-digit sum and 4021x for a 6-term
-- one, tracking wall clock almost exactly.
--
-- WHAT REPLACES IT. When an OPERAND is itself such a chain, its marginal is
-- tabulated once over its finite domain -- one let-bound scalar cell per value,
-- each cell an unrolled convolution over the operand grid -- and the loop body
-- reads a cell instead of re-descending. The chain then costs
-- sum(k) |D(k)|*|D(leaf)| instead of the product.
--
-- THREE DESIGN POINTS, each load-bearing:
--
--  1. Cells are LET-BOUND SCALARS, not a table in the IR. 'IRExpr' has no dense
--     array type and @IRBuiltin BListIndex@ is an O(n) cons-cell walk in the
--     interpreter, so a runtime table would turn the O(n*range) DP into
--     O(n*range^2) on the path the whole corpus runs on. The domains are
--     compile-time known and small, so unrolling is both possible and the
--     cheaper choice -- which is why the
--     cardinality guard ('materializationDomain') and the unrolling
--     affordability condition are literally the same predicate.
--
--  2. Only an operand that is ITSELF a nested enumerable InjF is tabulated;
--     the queried node keeps today's path. Tabulating the queried node would be
--     a pessimization for an invertible op: its point query costs O(|D_left|)
--     (enumerate left, invert to right) while its table costs |D_left|*|D_node|,
--     and only one cell is ever read. (For a forward-only op -- and/or/max, no
--     inverse -- the point query already walks the whole |L|x|R| grid, so a
--     table there would be cost-neutral rather than harmful; still no gain at
--     the top, and as an operand it is tabulated by the same rule below.)
--     Consequence worth knowing: a two-term program's emitted IR is unchanged.
--
--  3. The tables are built by evaluating the InjF's FORWARD function at compile
--     time over the operand grid ('propagateValues' -- the same evaluator
--     Analysis already uses to derive the DiscreteValues domains), never by
--     inverting. So forward-only ops need no special case, and the terms of each
--     cell land in the same order today's loop accumulates them in, which is why
--     materialization is numerically IDENTICAL to the path it replaces rather
--     than merely equal within tolerance. (Observed exception: a chain of
--     if-spelled Bool leaves, @if Uniform < 0.1 then False else True@, differs
--     in the last ulp or two -- chains of @Uniform < p@ leaves and the mNistAdd
--     sums do not. Not diagnosed further; see task
--     and-chain-exponential-over-random-operands.)
--
-- TOPK. The cutoff is `accProb * pLeft > top_k_cutoff`, where accProb is the
-- globally accumulated path probability. A context-free table could not see it
-- -- except that accProb is only ever modified at an 'IfThenElse', so every
-- level of an enum chain shares the one accProb IRExpr, and the cells are bound
-- in the scope where it is live. The per-term guard emitted below is therefore
-- the same test on the same value, dropping exactly the terms today's in-loop
-- cutoff drops: table-local pruning drops no more mass than accProb pruning
-- would, by identity rather than by argument.
--
-- rIMPOSS. Deliberately not tracked per cell. The paths that consume these
-- tables already discard the sub-result's dim, branch count and impossibility
-- flag (they read `unP . rProb` only) and derive the node's own flag from the
-- summed mass via 'opaqueMass' -- sound there because it is a discrete mass, as
-- that function's own comment argues. A cell is one term of exactly such a sum,
-- so per-cell flags would have no consumer; giving them one is a change to what
-- the enumeration paths report, not to materialization.

-- | A materialized marginal: for each value of a node's finite domain, an
-- 'IRExpr' reading the let-bound cell holding p(node = value).
type MarginalTable = [(Value, IRExpr)]

-- | An orderable key for a domain value, so grid pairs can be grouped by the
-- output they produce in one pass. 'Value' has no 'Ord' instance and giving it
-- one would be a much wider change; a domain is a finite set of literal
-- constants, on which 'show' is injective, which is all this needs.
valueKey :: Value -> String
valueKey = show

-- | Tabulate an operand's marginal for one of the enumerable-InjF paths, or
-- decline (in which case the caller re-descends as before). Declines unless the
-- operand is itself a nested enumerable InjF -- see design point 2 above.
materializeOperandTable :: CompilerMetadata -> Expr -> CompilerMonad (Maybe MarginalTable)
materializeOperandTable meta e
  | isNestedEnumInjF e = materializeMarginal meta e
  | otherwise          = return Nothing

-- | The shape whose marginal is worth tabulating: a binary InjF both of whose
-- operands are enumerable and non-'Deterministic' -- i.e. exactly what the
-- enumerable-InjF inference paths below fire on, and therefore exactly what
-- costs a full re-descent per queried value today.
isNestedEnumInjF :: Expr -> Bool
isNestedEnumInjF e = case node e of
  InjF (Named _) [l, r] -> isCandidateBinaryEnumInjF l r
  _                     -> False

-- | Build the marginal table for @e@, recursively: a convolution of its
-- operands' tables when @e@ is a permitted nested node, a per-value point query
-- when it is a leaf. 'Nothing' means "do not materialize", and propagates: a
-- nested node that fails the gate does NOT fall back to per-value point queries
-- of itself, since that would emit |domain| copies of a whole sub-inference and
-- compound multiplicatively with depth.
materializeMarginal :: CompilerMetadata -> Expr -> CompilerMonad (Maybe MarginalTable)
materializeMarginal meta e = case domainOf e of
  Nothing  -> return Nothing
  Just dom
    | isNestedEnumInjF e -> materializeConvolution meta e dom
    | isEnumerable (tags ti) && pType ti /= Deterministic -> pointQueryTable meta e dom
    | otherwise -> return Nothing
  where
    ti = getTypeInfo e
    domainOf = materializationDomain (materializationCardinality (compilerConfig meta))
                 . tags . getTypeInfo

-- | The table of a nested node, as the convolution of its two operands' tables:
-- cell v = sum over the operand pairs whose forward value is v, of the product
-- of their cells. Declines if the decomposability gate says the operands may
-- share an enumerated latent (tabulating them separately would then be silently
-- wrong -- 'testCases/letThreadEnumerable' is the canary), if the operand grid
-- is too large to unroll, if either operand declines, or if any grid pair fails
-- to evaluate forward at compile time or lands outside the node's own domain.
materializeConvolution :: CompilerMetadata -> Expr -> [Value] -> CompilerMonad (Maybe MarginalTable)
materializeConvolution meta e dom = case node e of
  InjF (Named name) [l, r]
    | mayShareLatent -> return Nothing
    | otherwise -> do
        mTblL <- materializeMarginal meta l
        mTblR <- materializeMarginal meta r
        case (mTblL, mTblR) of
          (Just tblL, Just tblR)
            | withinMaterializationBudget bound (length tblL * length tblR)
            , Just buckets <- forwardGrid (resolveInjF (rType (getTypeInfo e)) name) tblL tblR
              -> Just <$> convolveTables meta dom buckets
          _ -> return Nothing
  _ -> return Nothing
  where
    bound = materializationCardinality (compilerConfig meta)
    -- Missing verdict (a node the whole-program walk did not reach) is
    -- conservative "may share", like every other unknown in this analysis.
    -- Latents fixed by an enclosing enumeration loop do not count: given
    -- them, operands that share nothing else are independent.
    mayShareLatent =
      Map.findWithDefault True (chainName (getTypeInfo e)) (latentVerdicts meta)
      && maybe True (sharesLatentGiven (fixedLatents meta))
           (Map.lookup (chainName (getTypeInfo e)) (latentScopes meta))
    domKeys = Set.fromList (map valueKey dom)
    -- Evaluate the InjF's forward function on every operand-value pair at
    -- compile time, and bucket the pairs by the output value they produce.
    -- Nothing if any pair fails to evaluate or produces a value outside the
    -- node's own tagged domain -- either would silently drop mass.
    --
    -- Bucketing here, rather than letting each cell filter the whole grid, is
    -- what keeps a level's cost linear in the grid: the per-cell filter is
    -- |domain| * |grid| value comparisons, which on a wide domain (the
    -- cardinality guard permits several thousand cells) dominates everything
    -- else the compiler does -- measured at 8.3s for a single generated
    -- program before this, 0.3s after.
    forwardGrid fName tblL tblR =
      bucket <$> mapM pairCell [(lv, lc, rv, rc) | (lv, lc) <- tblL, (rv, rc) <- tblR]
      where
        pairCell (lv, lc, rv, rc) = case propagateValues (adtDecls meta) fName [[lv], [rv]] of
          [v] | valueKey v `Set.member` domKeys -> Just (valueKey v, (lc, rc))
          _                                     -> Nothing
        -- fromListWith prepends, so each bucket comes out in reverse grid
        -- order; the reverse restores it, and the order is load-bearing (see
        -- 'convolveTables' on why the fold order has to match the loop's).
        bucket = Map.map reverse . Map.fromListWith (++) . map (fmap (: []))

-- | Emit one let-bound cell per domain value out of the compile-time grid.
convolveTables :: CompilerMetadata -> [Value] -> Map.Map String [(IRExpr, IRExpr)] -> CompilerMonad MarginalTable
convolveTables meta dom buckets = do
  cells <- mapM cellFor dom
  return (zip dom cells)
  where
    sr = semiringOf meta
    -- One cell per domain value: a 'BMap' over that value's own bucket of the
    -- operand grid (task batched-enumsum-materialization), reduced by one
    -- 'BReduce'. This replaces the old hand-rolled fold -- a right-associated
    -- chain of 'srPlus' nodes, log-space additionally let-binding a running
    -- accumulator per term ('logSumExpIR' reads both its operands three
    -- times, so an unbound accumulator grew the cell 3^n in the term count)
    -- -- with two tensor builtins whose body text is written once and
    -- reused per pair, instead of duplicated per pair. 'BReduce's own
    -- interpreter/codegen lowerings already fold right-to-left over the
    -- tensor's element order (matching the enumeration's), so listing the bucket
    -- in grid order (as it already comes) keeps the tabulated cell
    -- bit-identical to the re-descending loop it replaces, the same claim the
    -- old fold made.
    --
    -- Buckets of size 0 or 1 skip the tensor machinery entirely: there is
    -- nothing to reduce (0) or share (1), and building one would only add
    -- nodes.
    cellFor v = do
      let bucket = Map.findWithDefault [] (valueKey v) buckets
      cellExpr <- case bucket of
        []         -> return (srZero sr)
        [(lc, rc)] -> return (term lc rc)
        _          -> do
          pairVar <- mkVariable "mat_pair"
          let gridTensor = IRBuiltin (BTensor [EFixed (length bucket)])
                             [IRConstruct TgTuple [lc, rc] | (lc, rc) <- bucket]
              mapBody  = term (IRDestruct AcFst (IRVar pairVar)) (IRDestruct AcSnd (IRVar pairVar))
              mapped   = IRBuiltin BMap [IRLambda pairVar mapBody, gridTensor]
              -- Task semiring-parametric-marginals: was hardcoded to
              -- 'ROpLogSumExp'/'ROpAdd' by 'srLogSpace' alone, which is
              -- exactly what 'srReduceOp' already computes for the two
              -- families that existed before this task (so this is a
              -- behaviour-preserving read, not a new choice) -- and, unlike
              -- the hardcoded version, also picks 'ROpMax' under the
              -- max-product (MAP) semiring. Tier 1's whole premise is that it
              -- rides Tier 0's identical table; leaving this hardcoded would
              -- have silently kept every materialized cell on plain sum
              -- reduction under '--semiring=map', the one path this task
              -- exists to cover.
              reduceOp = srReduceOp sr
          return (IRBuiltin (BReduce reduceOp 0) [mapped])
      cellName <- mkVariable "mat_cell"
      setVariables [(cellName, cellExpr)]
      return (IRVar cellName)
    -- The topK guard, in the same shape and on the same accProb the in-loop
    -- cutoff uses (see the TOPK note above). No membership test is needed: the
    -- grid only holds pairs that are in both operands' domains by construction,
    -- where today's loop has to test the inverted value at runtime. This is
    -- the map's per-element body when a bucket goes through 'BMap'/'BReduce'
    -- above, so its 'IRIf' -- the "masked" half of "masked reduce" -- is
    -- written once per cell rather than once per pair.
    term lc rc = case topKThreshold (compilerConfig meta) of
      Nothing -> srTimes sr lc rc
      Just _  -> IRIf (IROp OpGreaterThan (srTimes sr (accProb meta) lc) (IRVar topKCutoffParamName))
                      (srTimes sr lc rc)
                      (srZero sr)

-- | The base case: one let-bound cell per domain value, each the ordinary
-- point-query inference of @e@ at that (compile-time constant) value. This is
-- the same IR today's loop body builds against the loop variable, with the
-- constant substituted -- which is what makes the tabulated value bit-identical
-- to the re-descended one.
--
-- Unlike a convolution cell, which is a handful of references to cells below
-- it, a leaf cell holds a whole compiled sub-inference -- so this is the one
-- place where materialization multiplies real IR rather than rearranging it,
-- and it is where an unaffordable unrolling actually shows up. A `ReadNN`
-- digit read is a few nodes and ten of them cost nothing; an arbitrary
-- enumerable expression (a deep if-tree over comparisons, say) can be
-- thousands, and copying that per domain value blows the IR up by more than an
-- order of magnitude -- measured 14x, and a 0.17s compile turning into 16s,
-- before this guard.
--
-- So the first value is compiled in its own scope as a PROBE, and the
-- whole table is declined -- with the probe's bindings discarded, never
-- reaching the enclosing scope -- unless the unrolling it implies is
-- affordable. The probe is kept and reused for its own cell rather than
-- recompiled, so the measurement costs one sub-compile, not two.
--
-- Affordable is two conditions, because the total and the per-copy size are
-- different failure modes: the total must fit the cardinality budget (the same
-- "how much unrolling is affordable" question the guard asks of domains and
-- grids), and the individual copy must be small enough to be worth copying at
-- all ('maxTabulatedLeafNodes') -- judged on the copy's size once its constant
-- key has been folded in, when its raw size is over (see the fallback below),
-- and in both cases with literal data counted as one node ('irLogicNodeCount').
pointQueryTable :: CompilerMetadata -> Expr -> [Value] -> CompilerMonad (Maybe MarginalTable)
pointQueryTable _ _ [] = return Nothing
pointQueryTable meta e dom@(v0 : vs) = do
  probe <- scoped (inferAt v0)
  let probeSize = compiledSize irNodeCount probe
      bound = materializationCardinality (compilerConfig meta)
      withinTotal = withinMaterializationBudget bound (length dom * probeSize)
  if withinTotal && compiledSize irLogicNodeCount probe <= maxTabulatedLeafNodes
    then do
      probeRes <- inline probe
      cell0 <- bindCell (unP (rProb probeRes))
      cells <- forM vs (\v -> inferAt v >>= bindCell . unP . rProb)
      return (Just (zip dom (cell0 : cells)))
    else if not withinTotal
      then return Nothing
      else do
        -- Over the per-copy bound as emitted, but maybe not as it will run:
        -- each copy is compiled at a CONSTANT key, and the key-dependent
        -- tests that dominate a small leaf's raw IR (ANY checks on the key,
        -- equality against it, the arms it makes impossible) fold away once
        -- the key is known. A Bernoulli spelled @if Uniform < 0.1 then False
        -- else True@ is 181 nodes raw and 1 folded; the same leaf reading an
        -- enumerated latent is 193 and 38 -- a leaf by any reading of
        -- 'maxTabulatedLeafNodes', and exactly the operand of an @&&@ chain
        -- that costs 2^Q per call untabulated (task
        -- and-chain-exponential-over-random-operands). So judge "is this a
        -- leaf" on the folded size, per copy: folding is key-dependent, so
        -- every value is compiled (in its own scope, so a decline leaks no
        -- bindings) and every one must fit. The copies are still EMITTED
        -- raw, in the order the branch above emits them, so the table is the
        -- same IR either way and the global optimizer does the folding it
        -- was going to do anyway; and the total above is still judged on the
        -- raw size, so the unrolled volume the optimizer receives stays
        -- inside the cardinality budget.
        rest <- mapM (scoped . inferAt) vs
        let copies = probe : rest
        if all ((<= maxTabulatedLeafNodes) . foldedSize) copies
          then do
            cells <- forM copies (\o -> inline o >>= bindCell . unP . rProb)
            return (Just (zip dom cells))
          else return Nothing
  where
    inferAt v = toIRInference meta False e (IRConst (valueToIR v))
    compiledSize count o = count (unP (rProb (openValue o))) + openBlockSize count o
    foldedSize o = irLogicNodeCount (postProcess (optimizerConfig (compilerConfig meta)) (closeExpr o (unP . rProb)))
    bindCell p = do
      cellName <- mkVariable "mat_leaf"
      setVariables [(cellName, p)]
      return (IRVar cellName)

-- | Node count of an IR expression, for the unrolling-size budget above.
irNodeCount :: IRExpr -> Int
irNodeCount e = 1 + sum (map irNodeCount (getIRSubExprs e))

-- | 'irNodeCount' with every literal-data subtree counted as one node: the
-- per-copy size 'pointQueryTable' gates a leaf on. A literal (constants,
-- constructors and tensors built only of literals) is the same in every
-- per-value copy of a leaf, so the optimizer's CSE binds it once for the whole
-- table; its node count measures the size of an enumeration DOMAIN, not of the
-- leaf's logic. The case that needed this (task
-- batched-count-chain-enumeration-factorial): a neural ADT read under a
-- predicate, @match (readAttrs s)@, enumerates the 97 values of its @Attrs@
-- domain, and that tensor literal was 98 of the leaf's 138 folded nodes -- over
-- 'maxTabulatedLeafNodes' with a 40-node body, so the table was declined and
-- an n-slot count chain went factorial under @--batched@. Does not bear on the
-- cardinality budget, which still counts every node.
irLogicNodeCount :: IRExpr -> Int
irLogicNodeCount e
  | isLiteralData e = 1
  | otherwise       = 1 + sum (map irLogicNodeCount (getIRSubExprs e))
  where
    isLiteralData (IRConst _)                    = True
    isLiteralData (IRConstruct _ es)             = all isLiteralData es
    isLiteralData (IRBuiltin (BTensor _) es)     = all isLiteralData es
    isLiteralData _                              = False

-- | How large a leaf's compiled inference may be and still be worth copying
-- once per domain value. Not a second cardinality budget -- a statement about
-- what a "leaf" is: past this size the node is a sub-program that happens to
-- have a finite domain, and tabulating it multiplies IR instead of
-- rearranging it, for a chain whose depth was never what made it slow.
--
-- Calibrated, not guessed. A `ReadNN` digit read -- the shape the whole design
-- targets -- compiles to 10 nodes. Sweeping 250 generated programs, every leaf
-- that made materialization a compile-time pessimization was 181 nodes or
-- more (up to 5099, at which point a 0.17s compile became 16s). Nothing
-- observed lands between; this sits in the gap.
maxTabulatedLeafNodes :: Int
maxTabulatedLeafNodes = 100

-- | Read a materialized marginal at a runtime key. Two lowerings, chosen by
-- 'CompilerConfig''s 'batched' flag rather than left to per-backend codegen:
--
-- * __Scalar__: the short-circuiting if-chain this always was. It stops at
--   the first match, which is faster than reading a tensor for the small
--   domains this fires on, so scalar emission is unchanged.
-- * __Batched__: an O(1) gather ('BIndex') into a 'BTensor' of the cells,
--   worth 1.7-2.4x measured end to end (task
--   batched-enumsum-materialization) -- a @torch.where@ cascade evaluates
--   every arm, so the if-chain form costs O(|domain|) tensor selects per
--   read where the index form costs one.
--
-- The index is found by a small if-chain of its own (@idxExpr@), over
-- integer positions rather than the (possibly large) cell expressions -- so
-- it stays cheap even though it is itself a cascade. A key matching nothing
-- in the table resolves to position 0, an arbitrary in-bounds sentinel: safe
-- because 'tensor_index' (pythonLibBatched.py) clamps rather than reads out
-- of bounds, and because every caller that can pass an off-domain key (the
-- inverted-value case in the two-operand enumerate path below) discards this
-- read's result behind a separate 'IRIsPossible' guard before it reaches the
-- output -- exactly the pattern 'nn_gather' already relies on for the same
-- reason. The final @else@ of the scalar if-chain is the semiring zero, which
-- is what a key outside the domain must contribute there (and is unreachable
-- when the key is an enumeration variable ranging over exactly this domain).
-- @key@ is read once per arm either way, so callers pass a variable, not an
-- expression.
lookupMarginal :: CompilerMetadata -> MarginalTable -> IRExpr -> IRExpr
lookupMarginal meta tbl key
  | batched (compilerConfig meta) = indexLookup
  | otherwise                     = ifChainLookup
  where
    sr = semiringOf meta
    ifChainLookup =
      foldr (\(v, cell) rest -> IRIf (IROp OpEq key (IRConst (valueToIR v))) cell rest) (srZero sr) tbl
    indexLookup =
      IRBuiltin (BIndex 0) [IRBuiltin (BTensor [EFixed (length tbl)]) (map snd tbl), idxExpr]
    idxExpr =
      foldr (\(i, (v, _)) rest -> IRIf (IROp OpEq key (IRConst (valueToIR v))) (IRConst (VInt i)) rest)
            (IRConst (VInt 0)) (zip [0 :: Int ..] tbl)

-- | @p(operand = key)@ for one of the enumerable-InjF loop bodies: a
-- materialized-table read when the operand was tabulated, today's re-descent
-- otherwise. Only the probability is taken either way -- see the rIMPOSS note
-- above for why that is not a loss.
operandProb :: CompilerMetadata -> Maybe MarginalTable -> Expr -> IRExpr -> CompilerMonad IRExpr
operandProb meta (Just tbl) _ key = return (lookupMarginal meta tbl key)
operandProb meta Nothing    e key = (unP . rProb) <$> toIRInference meta False e key


-- | True if the named InjF is forward-only (no inverse declarations), e.g. and/or.
-- Such ops cannot be inverted to recover an operand from the result, so their
-- discrete inference enumerates both operand grids and filters by the forward value
-- rather than inverting one side.
isForwardOnly :: [ADTDecl] -> String -> Bool
isForwardOnly adtDecls' name = case lookup name (globalFEnv adtDecls') of
  Just (FPair _ []) -> True
  _                 -> False

-- | The two input variables of an InjF used as a binary function.
binaryInputVars :: String -> FDecl -> (String, String)
binaryInputVars _ FDecl{inputVars=[a, b]} = (a, b)
binaryInputVars name d = error ("InjF '" ++ name ++ "' is applied as a binary function but declares input variables " ++ show (inputVars d))

-- | The lambda that forward chaining resolves a chain name to. These sites are
-- reached only after the clause set has established the equivalence, so a miss
-- (or a non-lambda) means chaining and compilation disagree.
-- Returns (resolved chain name, bound variable, body chain name, invocation tag).
equivalentLambda :: String -> FCData -> ChainName -> (ChainName, String, ChainName, String)
equivalentLambda ctx fcd cn = case findEquivalentExpression fcd cn of
  Just (rCN, LambdaInfo boundVar bodyCN, tag) -> (rCN, boundVar, bodyCN, tag)
  other -> error (ctx ++ ": chain name '" ++ cn ++ "' should resolve to a lambda, but resolved to " ++ show other)

-- | One probabilistic application @l v@, resolved to the parameter it binds,
-- whatever the head: a lambda in place (a @draw@), a named function, a function
-- parameter or a let-bound lambda (task binding-resolver-one-application-rule,
-- design law-carrying-modality §C). Every engine of the probabilistic 'Apply'
-- arm reads its application through this record, so they agree on what is
-- bound and on where its body may be compiled.
--
-- Nothing is inlined in the AST: the body is the resolved lambda's own, and
-- the per-invocation identity is the one forward chaining already gives the
-- call ('bindTag').
data Binding = Binding
  { bindHead   :: Expr
    -- ^ The callee as written.
  , bindArg    :: Expr
    -- ^ The argument.
  , bindLambda :: ChainName
    -- ^ The lambda forward chaining resolves the head to (untagged).
  , bindVar  :: String
    -- ^ Its parameter.
  , bindBodyCN :: ChainName
    -- ^ Its body (untagged).
  , bindTag    :: String
    -- ^ The invocation tag forward chaining copied the body's clauses under,
    -- @""@ for a lambda in place. It names forward chaining's per-call
    -- inversion variables and nothing else: no engine decides on it.
  , bindOccs   :: [ChainName]
    -- ^ The parameter's occurrences in the body.
  , bindBody   :: Expr
    -- ^ The body, as the engines compile it: the resolved lambda's own
    -- ('bindBodyCN'), or for a leading-argument binding the call it was taken
    -- from ('leadingArgBinding').
  , bindOuterVars :: [String]
    -- ^ The parameters of a function-valued body ('unwrapLambdas'), which the
    -- result is wrapped back into.
  , bindLeadingArg :: Bool
    -- ^ Whether this binds a random leading argument of a call, taken first
    -- ('leadingArgBinding').
  , bindScope  :: Maybe [(String, Expr)]
    -- ^ How the body is made meaningful at this call site: the enclosing
    -- parameters it reads, each paired with the spine argument binding it
    -- (deterministic given the enclosing recovered variables), to be bound
    -- under fresh names ('enterBindingScope'). @Just []@ for a body that reads
    -- nothing but its parameter and names in scope here -- a lambda in place,
    -- a top-level function's outermost lambda, a closed lambda reached through
    -- a function parameter. 'Nothing': it reads a variable this call site
    -- cannot bind (a leading parameter whose argument is random, or a lambda
    -- closing over a scope this one never entered).
  , bindTopLevel :: Maybe String
    -- ^ The top-level function whose lambda spine holds the resolved lambda.
    -- Its body is never compiled inline as a body factor, because a top-level
    -- function may be recursive and inlining a recursive body at compile time
    -- does not terminate: the body factor is a call of the callee's own
    -- inference function instead (the greatest-fixpoint summary's runtime
    -- counterpart), or nothing.
  }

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
                                  , Just ps <- [outerParams [] e] ]
    outerParams acc e@(Expr _ (Lambda p b))
      | chainName (getTypeInfo e) == lamCN = Just (reverse acc)
      | otherwise = outerParams (p : acc) b
    outerParams _ _ = Nothing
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
    let meta = bindRenamed meta0 [ (fresh, rty, arg) | ((_, arg), (_, fresh, rty)) <- zip leading renames ]
    let scopedBody = foldr (\(param, fresh, _) -> renameFreeVar param fresh) (bindBody b) renames
    return (Just (withBindingLaw meta b (bindVar b), scopedBody))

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
deadBindingBodyCN :: CompilerMetadata -> Expr -> Maybe ChainName
deadBindingBodyCN meta l = do
  let fcd = fcData meta
  let cn = chainName (getTypeInfo l)
  _ <- Map.lookup cn (chainNameInfo fcd)
  (resolvedCN, info, _) <- findEquivalentExpression fcd cn
  bodyCN <- case info of
    LambdaInfo _ b -> Just b
    _ -> Nothing
  -- The body is compiled in the CURRENT scope, so it may only read names in
  -- scope here. A lambda reached through an application -- @(\a -> \b -> a)
  -- 0.0 v@, where @l@ is @(\a -> ..) 0.0@ -- has a body reading @a@, which
  -- that inner application binds and this scope never entered; compiling it
  -- here died on an unbound name (fuzz-admission-oracle-bugs item 7). Such a
  -- binding is left to the general arms.
  if null (fromMaybe [] (Map.lookup resolvedCN (lambdaVarOccurrences fcd))) && readsOnlyScope meta [] (exprWithCN meta bodyCN)
    then Just bodyCN
    else Nothing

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

-- | 'deadBindingBodyCN' resolved to the body expression itself.
deadBindingBody :: CompilerMetadata -> Expr -> Maybe Expr
deadBindingBody meta l = exprWithCN meta <$> deadBindingBodyCN meta l

-- | The expression carrying a chain name, looked up in the program being compiled.
exprWithCN :: CompilerMetadata -> ChainName -> Expr
exprWithCN meta cn =
  let Program{functions=fs} = compilingProgram meta
  in findExprWithCN (map snd fs) cn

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

-- | The compiler's binder environment ('lawEnv'), by variable.
type LawEnv = Map.Map String BoundVar

-- | A variable bound by an enclosing binder: the law the modality engine had
-- for it there, and what the engine compiling its binding did with it.
data BoundVar = BoundVar
  { bvLaw :: Law
  , bvForm :: Maybe AffineForm
    -- ^ Marginalised as an affine Gaussian form (task
    -- affine-gaussian-closure-lost-across-let-bindings; design
    -- affine-gaussian-forms): the form's coefficients, as IR. Which bindings
    -- those are is their certificate's call ('affineMarginalisable' reads the
    -- argument's 'JAffine' law); this holds only the IR the certificate has no
    -- room for. Such a variable has no runtime value in the emitted code: it
    -- is only ever read through 'affineFormOf', inside the one Gaussian
    -- density leaf that consumes it.
  , bvRecovered :: Bool
    -- ^ Fixed by an enclosing engine: a point-inversion witness, an
    -- enumeration loop, a residue factor. It holds one value, so a body is
    -- re-inferred with it 'Exact' ('reinferRecovered'). Body expressions are
    -- re-fetched from the (original) program at every fold level, so the
    -- re-inference is replayed with the full set.
  }

-- | A variable at its law, nothing done with it yet.
boundAt :: Law -> BoundVar
boundAt l = BoundVar l Nothing False

-- | The modality engine's environment: the laws of 'lawEnv'.
envLaws :: CompilerMetadata -> ModalityInfer.Env
envLaws = Map.map bvLaw . lawEnv

-- | The variables an enclosing engine has fixed ('bvRecovered').
recoveredVars :: CompilerMetadata -> [String]
recoveredVars meta = [ v | (v, bv) <- Map.toList (lawEnv meta), bvRecovered bv ]

-- | Record these variables as fixed ('bvRecovered'). One no binder put in
-- 'lawEnv' (an engine's own loop variable) enters at a point law.
recoverVars :: [String] -> CompilerMetadata -> CompilerMetadata
recoverVars ns meta = meta { lawEnv = foldr (Map.alter (Just . maybe fresh mark)) (lawEnv meta) ns }
  where
    fresh = (boundAt (bareLawOfPType Deterministic)) { bvRecovered = True }
    mark bv = bv { bvRecovered = True }

-- | Record variable @x@ as marginalised with this affine form ('bvForm'). One
-- no binder put in 'lawEnv' (a callee's parameter the affine algebra enters,
-- 'affineCallForm') enters at a Gaussian law.
marginaliseAs :: String -> AffineForm -> CompilerMetadata -> CompilerMetadata
marginaliseAs x f meta = meta { lawEnv = Map.alter (Just . maybe fresh mark) x (lawEnv meta) }
  where
    fresh = (boundAt (bareLawOfPType PNormal)) { bvForm = Just f }
    mark bv = bv { bvForm = Just f }

-- | The affine form of a marginalised variable ('bvForm').
affineFormOfVar :: CompilerMetadata -> String -> Maybe AffineForm
affineFormOfVar meta x = Map.lookup x (lawEnv meta) >>= bvForm

-- | The variables marginalised as affine forms ('bvForm').
affineVars :: CompilerMetadata -> Set.Set String
affineVars meta = Map.keysSet (Map.filter (isJust . bvForm) (lawEnv meta))

-- | The metadata for compiling a binding's body: its parameter, under the
-- name @var@ the body reads it by, bound in 'lawEnv' at the argument's law,
-- by the modality engine's own binder rule. The argument's law is its node
-- certificate ('lawTable'); an argument the table does not hold (a node an
-- engine synthesized) is taken at the law its annotation projects.
withBindingLaw :: CompilerMetadata -> Binding -> String -> CompilerMetadata
withBindingLaw meta b var = meta { lawEnv = Map.insert var (boundAt varLaw) (lawEnv meta) }
  where
    varLaw = Map.findWithDefault (bareLawOfPType (pType (getTypeInfo (bindArg b)))) var
               (bindingLawEnv (reinferContext meta) headCN var (bindArg b) argLaw (envLaws meta))
    headCN = chainName (getTypeInfo (bindHead b))
    argLaw = nodeLaw meta (bindArg b)

-- | The value a node's certificate ('nodeLaw') fixes it to, when it is a
-- point mass of statically known value and not itself a literal (whose own
-- equations measure it), nor a function. A NaN point (@Infinity -
-- Infinity@) is left to the node's own equations: like the optimizer's
-- folds ('IROptimizer.isNaNResult'), the compiler never embeds a NaN
-- literal, which the optimizer's fixpoint test would compare unequal to
-- itself forever.
lawPoint :: CompilerMetadata -> Expr -> Maybe Value
lawPoint meta e@(Expr ti nd)
  | Constant _ <- nd = Nothing
  | isTArrowType (rType ti) = Nothing
  | otherwise = mfilter (not . hasNaN) (lawValue (nodeLaw meta e))
  where
    -- Structured values hold their floats at any depth; a symbol spelt
    -- "NaN" only costs the shortcut.
    hasNaN v = "NaN" `isInfixOf` show v

-- | A node's certificate ('lawTable'), or for a node the table does not hold
-- (one an engine synthesized), the law its annotation projects.
nodeLaw :: CompilerMetadata -> Expr -> Law
nodeLaw meta e = fromMaybe (bareLawOfPType (pType ti)) (Map.lookup (chainName ti) (lawTable meta))
  where ti = getTypeInfo e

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
varFieldReads prog adtDs x0 = readsOf (4 :: Int) x0 True
  where
    -- the reads of @x@ in @e@, where @e@'s value is an output iff @out@
    readsOf fuel x = go
      where
        go out e | Just (n, p) <- projectionOf e = [(out, p) | n == x]
        go _ (Expr _ (Lambda n b)) = if n == x then [] else go False b
        go out (Expr _ (Apply (Expr _ (Lambda y b)) arg))
          | Just (n, p) <- projectionOf arg, n == x =
              aliased p (readsOf fuel y out b) ++ (if y == x then [] else go out b)
          | y == x = go False arg
          | otherwise = go False arg ++ go out b
        go out (Expr _ (IfThenElse c a b)) = go False c ++ go out a ++ go out b
        go out (Expr _ (InjF (Named n) args)) | isFieldConstructor adtDs n = concatMap (go out) args
        go out e
          | fuel > 0
          , (Expr _ (Var f), args@(_ : _)) <- flattenApplySpine e
          , f /= x
          , Just (params, fBody) <- lookup f (functions prog) >>= paramsN (length args) =
              concat [ case projectionOf a of
                         Just (n, p) | n == x -> aliased p (readsOf (fuel - 1) prm out fBody)
                         _ -> go False a
                     | (a, prm) <- zip args params ]
        go _ e = concatMap (go False) (getSubExprs e)
    aliased p rs = [ (o, p ++ q) | (o, q) <- rs ]
    projectionOf (Expr _ (Var n)) = Just (n, [])
    projectionOf (Expr _ (InjF (Named "fst") [a])) = fmap (++ [FieldFst]) <$> projectionOf a
    projectionOf (Expr _ (InjF (Named "snd") [a])) = fmap (++ [FieldSnd]) <$> projectionOf a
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

-- | Drop dead let-bindings from a forward-chaining inverse expression.
-- 'toValueExpr' deliberately over-emits: its letin chain can bind clause
-- values unrelated to the recovered variable ("superfluous clauses ... easily
-- detected by an optimizer"). Relying on the optimizer for that is not just a
-- performance matter: 'IRLetIn' is strict, so under a marginal (ANY) query an
-- unrelated binding can run arithmetic on VAny and crash an unoptimized run
-- even though the live inverse path never touches the ANY slot. Prune to the
-- live chain at emission time.
pruneDeadLetIns :: IRExpr -> IRExpr
pruneDeadLetIns e =
  let e' = irMap prune e
  in if e' == e then e' else pruneDeadLetIns e'
  where
    prune (IRLetIn n _ b) | not (freeInIR n b) = b
    prune x = x

-- | True if the given variable name appears free in an IR expression.
freeInIR :: String -> IRExpr -> Bool
freeInIR v (IRVar v')           = v == v'
freeInIR v (IRLetIn n val irBody) = freeInIR v val || (v /= n && freeInIR v irBody)
freeInIR v (IRLambda n irBody)    = v /= n && freeInIR v irBody
freeInIR v (IRApply f a)        = freeInIR v f  || freeInIR v a
freeInIR v (IROp _ a b)         = freeInIR v a  || freeInIR v b
freeInIR v (IRUnaryOp _ e)      = freeInIR v e
freeInIR v (IRIf c a b)         = freeInIR v c  || freeInIR v a  || freeInIR v b
freeInIR v (IRConstruct _ args) = any (freeInIR v) args
freeInIR v (IRDestruct _ a)     = freeInIR v a
-- Every builtin, over all its arguments. This arm is deliberately generic:
-- 'BMapList'/'BListIndex' once had one each, and the tensor builtins had none
-- at all -- so a variable free inside a 'BMap' body was answered "not free"
-- by the catch-all below. That was latent rather than harmless: 'freeInIR' is
-- what 'pruneDeadLetIns' asks before dropping a binding, so a wrong "no"
-- deletes a binding the loop body still reads. It only ever fired on the
-- max-product semiring, whose enumerated reduction was the one built in
-- tensor form; task retire-irenumsum put EVERY enumerated reduction in that
-- form, which would have made it the common case. A binder inside a builtin
-- is always an 'IRLambda' argument, and that arm above already excludes it.
freeInIR v (IRBuiltin _ args)   = any (freeInIR v) args
freeInIR v (IRDensity _ _ x)    = freeInIR v x
freeInIR v (IRCumulative _ _ x) = freeInIR v x
freeInIR v (IRIsPossible _ x)   = freeInIR v x
freeInIR _ _                    = False

-- | Flatten all leading IRLetIn bindings into a list, returning the core expression.
flattenLetIns :: IRExpr -> ([(String, IRExpr)], IRExpr)
flattenLetIns (IRLetIn n v irBody) = let (rest, core) = flattenLetIns irBody in ((n, v) : rest, core)
flattenLetIns e = ([], e)

-- | Rebuild an IRLetIn chain from a list of bindings around a core expression.
buildLetIns :: [(String, IRExpr)] -> IRExpr -> IRExpr
buildLetIns binds core = foldr (\(n, v) e -> IRLetIn n v e) core binds

-- | Split the bindings of an IRLetIn chain into those that are loop-invariant
-- (do not mention `loopVar` and do not depend on any variant binding) and the
-- rest.  Both sublists preserve their original relative order.  Returns
-- (invariant bindings, remaining IRExpr with variant bindings).
hoistInvariantBindings :: String -> IRExpr -> ([(String, IRExpr)], IRExpr)
hoistInvariantBindings loopVar expr =
  let (allBinds, core) = flattenLetIns expr
      (invBinds, varBinds) = partition' loopVar allBinds []
  in (invBinds, buildLetIns varBinds core)
  where
    partition' _ [] _ = ([], [])
    partition' lv ((n, v) : rest) varNames
      | not (lv `freeInIR` v) && not (any (`freeInIR` v) varNames) =
          let (inv, var) = partition' lv rest varNames
          in ((n, v) : inv, var)
      | otherwise =
          let (inv, var) = partition' lv rest (n : varNames)
          in (inv, (n, v) : var)

-- | Split a guarded scope's bindings into those that may be evaluated outside
-- the guard and those that must stay under it. A binding may leave when it is
-- pure ('isPure': no draw, no generator reference) and mentions none of the
-- @blocked@ names -- the loop variables and every name bound per iteration --
-- nor any binding that stays behind. Both sublists keep their relative order,
-- so the leaving prefix is well-scoped on its own.
--
-- This is 'hoistInvariantBindings' for bindings a guard has already wrapped,
-- where the free-variable test alone is not enough: leaving the guard moves
-- evaluation from "only in cells that pass" to "unconditionally", which is
-- sound for a pure expression that cannot observe the guard's variables, and
-- would re-order or fuse draws for an impure one.
splitHoistable :: [String] -> [(String, IRExpr)] -> ([(String, IRExpr)], [(String, IRExpr)])
splitHoistable = go
  where
    go _ [] = ([], [])
    go blocked ((n, v) : rest)
      | isPure v && not (any (`freeInIR` v) blocked) =
          let (out, stay) = go blocked rest in ((n, v) : out, stay)
      | otherwise =
          let (out, stay) = go (n : blocked) rest in (out, (n, v) : stay)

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

renameVar :: String -> String -> IRExpr -> IRExpr
renameVar old new = irMap (renameVar' old new)

renameVar' :: String -> String -> IRExpr -> IRExpr
renameVar' old new (IRVar n) | n == old = IRVar new
renameVar' _ _ x = x

toIRInferenceSave :: CompilerMetadata -> Bool -> Expr -> IRExpr -> CompilerMonad PResult
toIRInferenceSave meta cumulative (Expr t (Lambda name subExpr)) sample = do
  let newMeta = extendMetaForLambda meta t name
  irTuple <- scoped (toIRInferenceSave newMeta cumulative subExpr sample) <&> generateLetInBlock meta
  return (detP (IRLambda name irTuple))
toIRInferenceSave meta cumulative expr sample = do
  o <- scoped (toIRInference meta cumulative expr sample)
  anySafeShared (semiringOf meta) sample o

-- | The marginal operand of the marginal-minus-point split ('mixSubP' of this
-- and the excepted point's result): 'toIRInferenceSave' at the wildcard sample
-- 'VAny', without compiling anything. At that sample 'anySafe' answers every
-- field with its default, so for any non-lambda expression the result is the
-- constant (one, dim 0, no branches, possible), and compiling the body only
-- built dead code -- three compiles per level of a nested @==@ chain instead
-- of two (task anyexcept-any-arm-compiled-instead-of-constant). A 'Lambda'
-- still goes through 'toIRInferenceSave', which returns a closure there.
anyMarginal :: CompilerMetadata -> Bool -> Expr -> CompilerMonad PResult
anyMarginal meta cumulative e@(Expr _ (Lambda _ _)) = toIRInferenceSave meta cumulative e (IRConst VAny)
anyMarginal meta _ _ = return (detP (srOne (semiringOf meta)))

-- | Does every value of this type necessarily contribute dimension 0 -- i.e.
-- is it discrete through and through?
--
-- This exists to bound the branch pruning in the field-constructor equation
-- (task recursive-list-prob-missed-cse). Pruning a field that an earlier field
-- has already ruled out means not evaluating it, which means its dimension
-- contribution is reported as 0 rather than whatever it would have been. That
-- is only safe when the two are the same number.
--
-- It has to be a TYPE-level test, and it is genuinely not possible to do
-- better by inspecting the compiled field: a recursive call's 'rDim' is a
-- projection off the call's own result ('IRDestruct AcFst (IRDestruct AcSnd
-- (IRVar "l_9_guarded"))'), so reading the true dimension requires performing
-- exactly the recursion the pruning exists to avoid. Dimension and pruning are
-- mutually exclusive for any field that can carry a continuous payload, which
-- is why this predicate is the boundary rather than something cleverer.
--
-- The convention it protects is pinned by 'test/cases/data-structures/
-- tupleRoundtrip.tst': @p((0.5, 2.5))=(0.0, 2.0)@ -- an out-of-support query
-- against a tuple of two continuous fields still reports dimension 2, not 0.
-- Dimensionality there is a property of the branch, not of the query point.
-- ('mixWith' is the opposite case and needs no protection: it discards an
-- impossible side's dimension outright before comparing.)
--
-- Conservative in both directions that matter: an unknown, open or
-- not-yet-resolved type answers 'False' (no pruning, current behaviour), and a
-- recursive ADT terminates via @seen@ rather than being assumed either way.
dimZeroByType :: [ADTDecl] -> RType -> Bool
dimZeroByType decls = go []
  where
    go seen ty = case ty of
      TBool        -> True
      TInt         -> True
      TSymbol      -> True
      TUnit        -> True
      NullList     -> True
      ListOf t     -> go seen t
      TTensor _ t  -> go seen t
      Tuple a b    -> go seen a && go seen b
      TEither a b  -> go seen a && go seen b
      -- A recursive ADT is dimension-0 as long as no reachable field is
      -- continuous; revisiting a name already on the stack adds no new
      -- field types, so it answers 'True' and lets the other arms decide.
      TADT n
        | n `elem` seen -> True
        | otherwise     -> case find ((== n) . dataName) decls of
            Nothing -> False
            Just d  -> all (go (n : seen) . snd) (concatMap snd (constructors d))
      -- TFloat, TVarR (may be instantiated continuous), TThetaTree, TArrow,
      -- BottomTuple, GreaterType, NotSetYet.
      _            -> False

-- | Isolate a sub-inference's own let-in bindings into a fresh scope
-- and re-embed them gated on @guards@ -- baking the guard into the bound
-- value via 'closeResult' -- rather than running the action directly in the
-- ambient scope and applying a guard to the returned 'PResult' only
-- afterwards (task recursive-list-prob-missed-cse).
--
-- Every call site of 'toIRInferenceSave'/'toIRInference' below this point
-- that follows its result with a 'guardP' or a 'zipResult'-style runtime
-- selection has exactly this shape: the sub-inference is compiled first,
-- unconditionally, and the guard is layered on top of the finished
-- 'PResult'. That is fine as long as the sub-inference's own let-in
-- bindings stay lexically embedded at their point of use -- which is what
-- 'anySafeShared' does when it declines to share (the 'anySafe' fallback,
-- gated by 'blockIterates'). But 'anySafeShared' may instead choose to
-- SHARE a sub-inference's own bindings, e.g. when they contain a call
-- that is itself expensive or self-recursive (the standard "coin-flip
-- list" pattern, @main = if Uniform>p then [] else X:main@, whose tail
-- field is compiled exactly through this path). Sharing binds the block
-- via a plain 'setVariables' with no guard of its own, in the AMBIENT
-- scope -- which, without this wrapper, is the guard-free scope the
-- caller compiles in, ahead of any 'guardP'/'zipResult' that comes after.
-- A deconstructing inverse applied on the wrong arm crashes
-- (observe-partials-umbrella N1b's reasoning applies here identically),
-- and a self-referential recursive call can fail to terminate.
--
-- Isolating the scope here and re-threading it through
-- 'closeResult' with @guards@ fixes that: whether or not the inner call
-- decides to share, the guard ends up baked inside the returned value
-- itself, so any later, unguarded read of it (another 'setVariables', a
-- CSE'd duplicate, an enclosing combinator's own eager bind) still only
-- evaluates the protected computation when the guard holds.
guardedSubInference :: CompilerMetadata -> [IRExpr] -> CompilerMonad PResult -> CompilerMonad PResult
guardedSubInference meta guards action = do
  o <- scoped action
  closeResult (semiringOf meta) "guarded" guards o

-- | Keep a scope tried for a 'Just': its bindings are emitted when it
-- answered, dropped when it declined.
inlineIfJust :: Open (Maybe a) -> CompilerMonad (Maybe a)
inlineIfJust o = case openValue o of
  Just _  -> inline o
  Nothing -> return Nothing

-- | Recognise a sample that is an 'IRIf' selecting between a plain value and
-- the 'VAnyExcept' placeholder -- the shape 'transportDirect' produces when it
-- substitutes a known True/False polarity into a seeded '==' (or ADT
-- constructor-test) inversion without reducing the 'IRIf' away. Returns
-- (condition, which polarity is the AnyExcept side, the non-AnyExcept arm, the
-- excepted expression), mirroring the destructuring the InjF 'hasAnyExcept'
-- combinator performs on an inverse's own two arms.
anyExceptIfSplit :: IRExpr -> Maybe (IRExpr, Bool, IRExpr, IRExpr)
anyExceptIfSplit (IRIf c pos (IRConst (VAnyExcept [ex]))) = Just (c, False, pos, ex)
anyExceptIfSplit (IRIf c (IRConst (VAnyExcept [ex])) neg) = Just (c, True, neg, ex)
anyExceptIfSplit _ = Nothing

-- | Peel a sample's leading 'IRLetIn' chain (e.g. 'transportDirect's
-- materialised anchors) off to see whether the expression underneath is a
-- 'VAnyExcept' placeholder -- bare, or still 'IRIf'-wrapped ('anyExceptIfSplit').
-- Returns the peeled bindings alongside whichever shape matched, so a caller
-- that reconstructs a result from the pieces inside can re-wrap it in the same
-- bindings (the pieces may reference names those bindings introduce).
anyExceptSampleShape :: IRExpr -> Maybe ([(Varname, IRExpr)], Either IRExpr (IRExpr, Bool, IRExpr, IRExpr))
anyExceptSampleShape sample = case core of
  IRConst (VAnyExcept [ex]) -> Just (binds, Left ex)
  _ | Just split <- anyExceptIfSplit core -> Just (binds, Right split)
  _ -> Nothing
  where
    (binds, core) = stripLetIns sample
    stripLetIns (IRLetIn v val inner) = let (bs, c) = stripLetIns inner in ((v, val) : bs, c)
    stripLetIns e = ([], e)

-- | Dispatch to the appropriate param extractor based on PType.
-- Returns (mu, sigma) for PNormal and (mu_log, sigma) for PLogNormal.
toIRNormal :: CompilerMetadata -> Expr -> CompilerMonad (IRExpr, IRExpr)
toIRNormal meta e
  | pType (getTypeInfo e) == PNormal    = toIRNormalParams meta e
  | pType (getTypeInfo e) == PLogNormal = toIRLogNormalParams meta e
  -- Invariant, not a refusal (task static-refusals-become-absent-variants): callers check the pType first.
  | otherwise = error $ "toIRNormal: expression is neither PNormal nor PLogNormal: " ++ show (pType (getTypeInfo e))

irSqrt :: IRExpr -> IRExpr
irSqrt x = IRUnaryOp OpExp (IROp OpMult (IRConst (VFloat 0.5)) (IRUnaryOp OpLog x))

-- | @sqrt(a*a + b*b)@, the scale of a sum of two independent Gaussians.
--
-- Each operand is read twice, so an operand that is itself a sum's scale is
-- let-bound first rather than copied: written inline, a K-term nested sum's
-- scale is a tree of 2^K nodes (linear only through Haskell's sharing, which
-- every IR pass ignores), and the optimizer spends exponential time folding it
-- back together (task chained-gaussian-trajectory-compile-exponential). Only a
-- nested 'irSqrt' is bound: every other scale (a constant, or a product with a
-- deterministic factor) is a bounded expression whose duplication costs a
-- constant, and binding it would only move emitted code around.
irHypot :: IRExpr -> IRExpr -> CompilerMonad IRExpr
irHypot a b = do
  a' <- shareScale a
  b' <- shareScale b
  return (irSqrt (IROp OpPlus (IROp OpMult a' a') (IROp OpMult b' b')))
  where
    shareScale s
      | containsSqrt s = do
          v <- mkVariable "sigma"
          setVariables [(v, s)]
          return (IRVar v)
      | otherwise = return s
    containsSqrt (IRUnaryOp OpExp (IROp OpMult (IRConst (VFloat 0.5)) (IRUnaryOp OpLog _))) = True
    containsSqrt x = any containsSqrt (getIRSubExprs x)

-- | Recursively extract (mu, sigma) as IRExprs from a PNormal-typed expression.
-- | (mu, sigma) of the Continuous slot at logit offset @k@ of a network read.
readNNSlotNormal :: CompilerMetadata -> Int -> Expr -> CompilerMonad (IRExpr, IRExpr)
readNNSlotNormal meta k (Expr _ (ReadNN name arg)) = do
  sym <- toIRGenerate meta arg
  var <- mkVariable "nn_out"
  setVariables [(var, IRApply (IRVar name) sym)]
  return (IRBuiltin BListIndex [IRVar var, IRConst (VInt k)], IRBuiltin BListIndex [IRVar var, IRConst (VInt (k + 1))])
readNNSlotNormal _ _ e = error ("readNNSlotNormal: not a network read: " ++ show e)

toIRNormalParams :: CompilerMetadata -> Expr -> CompilerMonad (IRExpr, IRExpr)
-- 'collapse' is the Gaussian of its operand's moments. First: it is a fresh
-- leaf whatever its operand reads, so it never takes the affine equation.
toIRNormalParams meta (Expr _ (InjF (Named n) [a])) | isCollapse n = momentsOf meta a
-- An expression reading an analytically marginalised binding is collapsed from
-- its affine form. Tried first: the scalar equations below combine their
-- operands as independent, which is exactly wrong for two operands sharing a
-- latent through that binding. Expressions that read no such binding never
-- take this equation, so their emitted code is unchanged.
toIRNormalParams meta e | mentionsAffineVar meta e = collapseAffine <$> affineFormOf meta e
toIRNormalParams _ (Expr _ (Var "Normal")) = return (IRConst (VFloat 0), IRConst (VFloat 1))
toIRNormalParams meta (Expr _ (InjF (Named "plus") [e0, e1]))
  | pType (getTypeInfo e0) == PNormal, pType (getTypeInfo e1) == PNormal = do
      (mu0, s0) <- toIRNormalParams meta e0
      (mu1, s1) <- toIRNormalParams meta e1
      sigma <- irHypot s0 s1
      return (IROp OpPlus mu0 mu1, sigma)
toIRNormalParams meta (Expr _ (InjF (Named "plus") [e0, e1]))
  | pType (getTypeInfo e0) == PNormal = do
      (mu0, s0) <- toIRNormalParams meta e0
      det1 <- toIRGenerate meta e1
      return (IROp OpPlus mu0 det1, s0)
toIRNormalParams meta (Expr _ (InjF (Named "plus") [e0, e1]))
  | pType (getTypeInfo e1) == PNormal = do
      (mu1, s1) <- toIRNormalParams meta e1
      det0 <- toIRGenerate meta e0
      return (IROp OpPlus mu1 det0, s1)
toIRNormalParams meta (Expr _ (InjF (Named "mult") [e0, e1]))
  | pType (getTypeInfo e0) == PNormal = do
      (mu0, s0) <- toIRNormalParams meta e0
      det1 <- toIRGenerate meta e1
      return (IROp OpMult mu0 det1, IROp OpMult s0 (IRUnaryOp OpAbs det1))
toIRNormalParams meta (Expr _ (InjF (Named "mult") [e0, e1]))
  | pType (getTypeInfo e1) == PNormal = do
      (mu1, s1) <- toIRNormalParams meta e1
      det0 <- toIRGenerate meta e0
      return (IROp OpMult mu1 det0, IROp OpMult s1 (IRUnaryOp OpAbs det0))
toIRNormalParams meta (Expr _ (InjF (Named "neg") [e]))
  | pType (getTypeInfo e) == PNormal = do
      (mu, s) <- toIRNormalParams meta e
      return (IRUnaryOp OpNeg mu, s)
toIRNormalParams meta (Expr _ (InjF (Named "log") [e]))
  | pType (getTypeInfo e) == PLogNormal = toIRLogNormalParams meta e
-- Tuple-field projection: the marginal of a literal tuple's field is that
-- field's own law, so extraction descends into the projected component. The
-- modality engine's IProd projection types e.g. @fst (Normal, Uniform * 2)@ as
-- PNormal, a shape PInfer2 never produced.
toIRNormalParams meta (Expr _ (InjF (Named "fst") [Expr _ (InjF (Named "TCons") [a, _])]))
  | pType (getTypeInfo a) == PNormal = toIRNormalParams meta a
toIRNormalParams meta (Expr _ (InjF (Named "snd") [Expr _ (InjF (Named "TCons") [_, b])]))
  | pType (getTypeInfo b) == PNormal = toIRNormalParams meta b
toIRNormalParams meta (Expr ti (InjF f@(Named n) [Expr _ (Var name)]))
  | n `elem` ["fst", "snd"]
  , Just expr <- lookup name (functions (compilingProgram meta)) =
      toIRNormalParams meta (Expr ti (InjF f [expr]))
toIRNormalParams meta (Expr _ (Var name))
  | Just expr <- lookup name (functions (compilingProgram meta)) = toIRNormalParams meta expr
toIRNormalParams meta e@(Expr _ (ReadNN _ _)) = readNNSlotNormal meta 0 e
toIRNormalParams meta e | Just act <- normalParamsViaCall meta PNormal e = act
toIRNormalParams _ e = refuse (chainName (getTypeInfo e)) $ "toIRNormalParams: cannot extract Normal params from " ++ show (pType (getTypeInfo e)) ++ " | expr: " ++ show e

-- | The mean and standard deviation of a 'collapse' operand's law, over its
-- own draws and given the values of the variables it reads (task
-- encode-07-collapse-operator). The dynamic twin of
-- 'ModalityInfer.collapseMomentable', which decides the collapse node's type;
-- a shape that answers no here is refused. A mixture @if c then a else b@ is
-- moment-matched:
--
-- > mu     = p mu_a + (1-p) mu_b
-- > sigma² = p (sigma_a² + (mu_a - mu)²) + (1-p) (sigma_b² + (mu_b - mu)²)
--
-- and sums and products of independent parts combine their moments. Only the
-- sum-product semiring has expectations to take.
momentsOf :: CompilerMetadata -> Expr -> CompilerMonad (IRExpr, IRExpr)
momentsOf meta e@(Expr ti nd)
  | semiringFamily meta /= SRSumProduct = refuse cn "collapse: moment matching needs the sum-product semiring"
  | mentionsAffineVar meta e =
      refuse cn "collapse: the operand reads a marginalised random binding, so it has no moments given its variables"
  | ModalityInfer.collapsePoint isTop e = do
      v <- toIRGenerate meta e
      return (v, IRConst (VFloat 0))
  | IfThenElse c a b <- nd, ModalityInfer.collapseMomentable isTop e = do
      let sr = semiringOf meta
      -- The condition's False weight is its True weight's complement in the
      -- semiring's sense, compiled unpruned, exactly as the IfThenElse
      -- inference equation takes it; a True outcome that is a density (a null
      -- event, dim > 0) has mass zero.
      condTrue <- toIRInference (unpruned meta) False c (IRConst (VBool True))
      condFalse <- mixWith (\_ p -> srComplement sr p) const0 (mass (srOne sr)) condTrue
      let weight r = IRIf (IROp OpEq (rDim r) (IRConst (VInt 0))) (toLinearSR sr (unP (rProb r))) (IRConst (VFloat 0))
      pT <- bind "collapse_pT" (weight condTrue)
      pF <- bind "collapse_pF" (weight condFalse)
      (muA, sA) <- momentsOf meta a >>= bindPair
      (muB, sB) <- momentsOf meta b >>= bindPair
      mu <- bind "collapse_mu" (IROp OpPlus (IROp OpMult pT muA) (IROp OpMult pF muB))
      let armVar m s = IROp OpPlus (sq s) (sq (IROp OpSub m mu))
      return (mu, irSqrt (IROp OpPlus (IROp OpMult pT (armVar muA sA)) (IROp OpMult pF (armVar muB sB))))
  | InjF (Named "plus") [a, b] <- nd, ModalityInfer.collapseMomentable isTop e = do
      (muA, sA) <- momentsOf meta a
      (muB, sB) <- momentsOf meta b
      sigma <- irHypot sA sB
      return (IROp OpPlus muA muB, sigma)
  | InjF (Named "mult") [a, b] <- nd, ModalityInfer.collapseMomentable isTop e = do
      -- Independent factors: E[ab] = mu_a mu_b and
      -- Var[ab] = (sigma_a² + mu_a²)(sigma_b² + mu_b²) - mu_a² mu_b².
      (muA, sA) <- momentsOf meta a >>= bindPair
      (muB, sB) <- momentsOf meta b >>= bindPair
      let second m s = IROp OpPlus (sq s) (sq m)
          var = IROp OpSub (IROp OpMult (second muA sA) (second muB sB)) (sq (IROp OpMult muA muB))
      -- Rounding can take the difference a hair below zero, where the square
      -- root would be NaN.
      return (IROp OpMult muA muB, irSqrt (IROp OpMax var (IRConst (VFloat 0))))
  | InjF (Named "neg") [a] <- nd, ModalityInfer.collapseMomentable isTop e = do
      (mu, s) <- momentsOf meta a
      return (IRUnaryOp OpNeg mu, s)
  | pType ti == PNormal = toIRNormalParams meta e
  | otherwise = refuse cn ("collapse: cannot read the mean and variance of " ++ show (pType ti) ++ " operand " ++ show e
                           ++ " (a Gaussian, a point, an if-mixture of such with a condition that has a probability, or sums, products and negations of independent such parts)")
  where
    cn = chainName ti
    isTop v = isJust (lookup v (functions (compilingProgram meta)))
    sq x = IROp OpMult x x
    bind tag x = do
      v <- mkVariable tag
      setVariables [(v, x)]
      return (IRVar v)
    bindPair (m, s) = (,) <$> bind "collapse_m" m <*> bind "collapse_s" s

-- | True if the expression reads a variable marginalised as an affine form
-- ('affineVars').
mentionsAffineVar :: CompilerMetadata -> Expr -> Bool
mentionsAffineVar meta e = not (Set.disjoint (freeVarsExpr e) (affineVars meta))

-- | The affine form of an expression 'isAffineOver' accepts. Subterms reading
-- no marginalised variable ('affineVars') are leaves: a Deterministic one is a constant, and a
-- Gaussian one is compiled by the ordinary scalar extractor and enters as one
-- fresh latent keyed by its own chain name. Only the four rules of design
-- affine-gaussian-forms §3 look inside a node.
affineFormOf :: CompilerMetadata -> Expr -> CompilerMonad AffineForm
affineFormOf meta e@(Expr ti nd)
  | pType ti /= Deterministic || mentionsAffineVar meta e
  , Just (pas, calleeBody) <- affineCall meta e = affineCallForm meta (chainName ti) pas calleeBody
  | probeGate == Just "A4", pType ti == PNormal
  , Apply (Expr _ (Lambda p b)) a <- nd = affineCallForm meta (chainName ti) [(p, a)] b
  | probeGate == Just "A4", pType ti == PNormal, not (mentionsAffineVar meta e)
  , Just act <- envFreeStep = act
  | not (mentionsAffineVar meta e) =
      if pType ti == Deterministic
        then do c <- toIRGenerate meta e
                return (AffineForm c Map.empty)
        else do (mu, s) <- toIRNormalParams meta e
                return (AffineForm mu (Map.singleton (chainName ti) s))
  | InjF (Named n) [_] <- nd, isCollapse n = do
      (mu, s) <- toIRNormalParams meta e
      return (AffineForm mu (Map.singleton (chainName ti) s))
  | Var n <- nd, Just form <- affineFormOfVar meta n = return form
  | InjF (Named "plus") [a, b] <- nd = do
      fa <- affineFormOf meta a
      fb <- affineFormOf meta b
      return (AffineForm (IROp OpPlus (afConst fa) (afConst fb))
                         (Map.unionWith (IROp OpPlus) (afCoeffs fa) (afCoeffs fb)))
  | InjF (Named "mult") [a, b] <- nd, isAffineConstant meta a = scaleBy a b
  | InjF (Named "mult") [a, b] <- nd, isAffineConstant meta b = scaleBy b a
  | InjF (Named "neg") [a] <- nd = do
      fa <- affineFormOf meta a
      return (AffineForm (IRUnaryOp OpNeg (afConst fa)) (Map.map (IRUnaryOp OpNeg) (afCoeffs fa)))
  -- Invariant, not a refusal (task static-refusals-become-absent-variants): 'isAffineOver' gates every call.
  | otherwise = error $ "affineFormOf: not an affine Gaussian form (guarded by isAffineOver): " ++ show e
  where
    envFreeStep = case nd of
      InjF (Named "plus") [a, b] | all ((`elem` [PNormal, Deterministic]) . pType . getTypeInfo) [a, b] -> Just $ do
        fa <- affineFormOf meta a
        fb <- affineFormOf meta b
        return (AffineForm (IROp OpPlus (afConst fa) (afConst fb))
                           (Map.unionWith (IROp OpPlus) (afCoeffs fa) (afCoeffs fb)))
      InjF (Named "mult") [a, b] | isAffineConstant meta a, pType (getTypeInfo b) == PNormal -> Just (scaleBy a b)
                                 | isAffineConstant meta b, pType (getTypeInfo a) == PNormal -> Just (scaleBy b a)
      InjF (Named "neg") [a] | pType (getTypeInfo a) == PNormal -> Just $ do
        fa <- affineFormOf meta a
        return (AffineForm (IRUnaryOp OpNeg (afConst fa)) (Map.map (IRUnaryOp OpNeg) (afCoeffs fa)))
      _ -> Nothing
    scaleBy c f = do
      cIR <- toIRGenerate meta c
      ff <- affineFormOf meta f
      return (AffineForm (IROp OpMult (afConst ff) cIR) (Map.map (\a -> IROp OpMult a cIR) (afCoeffs ff)))

-- | A subterm the affine algebra treats as a constant: Deterministic, and
-- reading no marginalised binding.
isAffineConstant :: CompilerMetadata -> Expr -> Bool
isAffineConstant meta e = pType (getTypeInfo e) == Deterministic && not (mentionsAffineVar meta e)

-- | @isAffineOver meta names e@: 'affineFormOf' can build a form for @e@ once
-- every name in @names@ is marginalised ('affineVars'). The static twin of that function;
-- keep the two in step.
isAffineOver :: CompilerMetadata -> Set.Set String -> Expr -> Bool
isAffineOver meta names e@(Expr ti nd)
  | Set.null (freeVarsExpr e `Set.intersection` names) =
      pType ti == Deterministic || (pType ti == PNormal && (not (hasOwnInferenceHandler meta e) || affineCallOver Set.empty))
  | otherwise = case nd of
      Var n -> n `Set.member` names
      Apply _ _ -> affineCallOver names
      -- A fresh Gaussian leaf whatever it reads ('affineFormOf').
      InjF (Named n) [_] | isCollapse n -> pType ti == PNormal
      InjF (Named "plus") [a, b] -> isAffineOver meta names a && isAffineOver meta names b
      InjF (Named "mult") [a, b] -> (constant a && isAffineOver meta names b)
                                 || (constant b && isAffineOver meta names a)
      InjF (Named "neg") [a] -> isAffineOver meta names a
      _ -> False
  where
    constant c = pType (getTypeInfo c) == Deterministic && Set.null (freeVarsExpr c `Set.intersection` names)
    -- A call is entered as a binding of each parameter to its argument (task
    -- binding-resolver-one-application-rule): affine when every argument is a
    -- constant or affine, and the callee's body is affine over the parameters
    -- bound to the non-constant ones.
    affineCallOver ns = case affineCall meta e of
      Just (pas, calleeBody) ->
        all (\(_, a) -> constant a || isAffineOver meta ns a) pas
          && isAffineOver meta (Set.fromList [ p | (p, a) <- pas, not (constant a) ]) calleeBody
      Nothing -> False

-- | Does top-level function @f@ reach itself through the top-level functions
-- its body names? Over-approximates as the modality fixpoint's call graph does
-- (a parameter shadowing a declaration name counts as a call).
isRecursiveFunction :: Program -> String -> Bool
isRecursiveFunction prog f = go Set.empty (callees f)
  where
    fs = functions prog
    go _ [] = False
    go seen (g : gs)
      | g == f = True
      | g `Set.member` seen = go seen gs
      | otherwise = go (Set.insert g seen) (callees g ++ gs)
    callees g = maybe [] (filter (`elem` map fst fs) . Set.toList . freeVarsExpr) (lookup g fs)

-- | A saturated call of a non-recursive top-level function, as the affine
-- algebra enters it: the callee's parameters paired with their arguments, and
-- its body. Recursion is declined: the body would meet the call again.
affineCall :: CompilerMetadata -> Expr -> Maybe ([(String, Expr)], Expr)
affineCall meta e
  | (Expr _ (Var f), args@(_:_)) <- flattenApplySpine e
  , Just decl <- lookup f (functions (compilingProgram meta))
  , let ps = lambdaParams decl
  , length ps == length args
  , nub ps == ps
  , not (isRecursiveFunction (compilingProgram meta) f)
  = Just (zip ps args, stripLambdas decl)
  | otherwise = Nothing
  where
    lambdaParams (Expr _ (Lambda p b)) = p : lambdaParams b
    lambdaParams _ = []
    stripLambdas (Expr _ (Lambda _ b)) = stripLambdas b
    stripLambdas b = b

-- | The affine form of a call ('affineCall'): the callee's body under its
-- parameters, a constant argument let-bound under a fresh name, any other
-- marginalised with its own form ('marginaliseAs'). The latents the body itself draws
-- are keyed by the call site as well as by their own chain name, so two calls
-- of one function draw independent latents (forward chaining's per-invocation
-- identity, in the affine algebra's terms); the arguments' latents keep their
-- keys, so a latent shared through an argument stays shared.
affineCallForm :: CompilerMetadata -> ChainName -> [(String, Expr)] -> Expr -> CompilerMonad AffineForm
affineCallForm meta callCN pas calleeBody = do
  bound <- forM pas $ \(p, a) ->
    if isAffineConstant meta a
      then do
        fresh <- mkVariable p
        aIR <- toIRGenerate meta a
        setVariables [(fresh, aIR)]
        return (Left (p, fresh, rType (getTypeInfo a)))
      else do
        fa <- affineFormOf meta a
        return (Right (p, fa))
  let renames = [ r | Left r <- bound ]
      forms = [ f | Right f <- bound ]
      meta' = recoverVars [ fresh | (_, fresh, _) <- renames ]
                (foldr (uncurry marginaliseAs) meta { typeEnv = [ (fresh, (rty, False)) | (_, fresh, rty) <- renames ] ++ typeEnv meta } forms)
      calleeBody' = reinferRecovered meta' [ fresh | (_, fresh, _) <- renames ]
                (foldr (\(p, fresh, _) -> renameFreeVar p fresh) calleeBody renames)
  form <- affineFormOf meta' calleeBody'
  let argKeys = Set.unions [ Map.keysSet (afCoeffs fa) | (_, fa) <- forms ]
      key k = if k `Set.member` argKeys then k else k ++ "@" ++ callCN
  return form { afCoeffs = Map.mapKeys key (afCoeffs form) }

-- | Collapse a form to a scalar Normal's @(mu, sigma)@: the constant, and the
-- Euclidean norm of the coefficient vector (the latents are independent).
collapseAffine :: AffineForm -> (IRExpr, IRExpr)
collapseAffine (AffineForm c coeffs) = case Map.elems coeffs of
  [a] -> (c, IRUnaryOp OpAbs a)
  as  -> (c, irSqrt (foldr1 (IROp OpPlus) [IROp OpMult a a | a <- as]))

-- | When the probabilistic Apply arm finds no point inversion for a let-bound
-- variable, it marginalises the variable analytically if its certificate says
-- its law is an affine Gaussian form (the argument's 'JAffine' law, read by
-- 'affineOf') and all of its uses flow into a single Gaussian density leaf.
-- Answers the bound variable and the body to compile, with the variable to be
-- marginalised ('marginaliseAs'). 'isAffineOver' stays as the check that this compiler
-- can build the form's IR ('affineFormOf' is its twin), which a certificate
-- issued over the program as written cannot promise inside a callee entered
-- at a call site.
--
-- "A single leaf" is what makes dropping the variable sound: its latents are
-- then integrated exactly once, inside one scalar Normal. It holds when every
-- occurrence sits in one affine, PNormal-typed consumer, which is either the
-- value of a directly nested binding (whose own treatment -- witnessed,
-- marginalised in turn, or refused -- then carries the latents on) or the
-- terminal expression of the let spine. Uses spread over two consumers would
-- need a joint (multivariate) density, which is design affine-gaussian-forms
-- M2; those keep today's path. So does a binding whose body cannot be compiled
-- inline here ('bindInline'), and one returning a function.
affineMarginalisable :: CompilerMetadata -> RType -> Binding -> Maybe (String, Expr)
affineMarginalisable meta rt b
  | bindInline b
  , let x = bindVar b
  , let lamBody = bindBody b
  , not (isTArrowType rt)
  , Just cert <- affineOf (chainName (getTypeInfo v)) (nodeLaw meta v)
  , not (Map.null (acLatents cert))
  , isAffineOver meta envNames v
  , spineOK (Set.insert x envNames) x lamBody
  = Just (x, lamBody)
  | otherwise = Nothing
  where
    envNames = affineVars meta
    -- The form of @v@ is built here, in the binding's scope, and read at the
    -- consumer; a binder in between that shadows one of @v@'s free variables
    -- would change what that IR refers to, so it is refused.
    v = bindArg b
    vFree = freeVarsExpr v
    spineOK names x (Expr _ (Apply lam@(Expr _ (Lambda y inner)) val))
      | x `Set.member` freeVarsExpr val =
          not (x `Set.member` freeVarsExpr lam) && consumer names val
      | y == x || y `Set.member` vFree = False
      | otherwise = spineOK names x inner
    spineOK names x t = x `Set.member` freeVarsExpr t && consumer names t
    consumer names c = pType (getTypeInfo c) == PNormal && isAffineOver meta names c

-- | The joint affine engine's plan for a binding (design affine-gaussian-forms
-- M2; 'jointAffineApplicable').
data JointAffine = JointAffine
  { jaSpine  :: [(TypeInfo, String, Expr)]
    -- ^ The bindings nested below the bound variable, outermost first: the
    -- lambda's annotation, its variable and the value bound. Each is
    -- marginalised as an affine form too, never given an engine of its own.
  , jaFields :: [([Bool], Expr)]
    -- ^ The terminal expression's tuple fields, each with its access path
    -- into the sample (@False@ for @fst@, @True@ for @snd@). A terminal that
    -- is not a tuple is one field at the empty path.
  , jaNames  :: Set.Set String
    -- ^ Every variable read through an affine form at the fields: the
    -- enclosing marginalised ones, the bound variable and the spine's.
  }

-- | When no single affine consumer takes a Gaussian binding
-- ('affineMarginalisable'), it may still be integrated out analytically if
-- its certificate is an affine form and its body is a let spine of affine
-- bindings ending in a tuple: the fields reading the spine are then jointly
-- Gaussian, with covariance the Gram matrix of their coefficient vectors
-- (design affine-gaussian-forms §3), and the fields reading none of it are
-- independent of them. The compiler's twin of
-- 'ModalityInfer.jointAffineBindingCert'; keep the two in step. At most
-- 'ModalityInfer.jointAffineMaxSlots' fields read the spine.
jointAffineApplicable :: CompilerMetadata -> RType -> Binding -> Maybe JointAffine
jointAffineApplicable meta rt b
  | bindInline b
  , not (isTArrowType rt)
  , Just cert <- affineOf (chainName (getTypeInfo v)) (nodeLaw meta v)
  , not (Map.null (acLatents cert))
  , isAffineOver meta envNames v
  = walk (Set.insert (bindVar b) envNames) (freeVarsExpr v) [] (bindBody b)
  | otherwise = Nothing
  where
    v = bindArg b
    envNames = affineVars meta
    -- @bound@ holds the free variables of the values met so far: their forms
    -- are built in their own scope and read at the fields, so a binder in
    -- between must not shadow one.
    walk names bound acc (Expr _ (Apply (Expr lti (Lambda y inner)) val))
      | y `Set.member` names || y `Set.member` bound = Nothing
      | isAffineOver meta names val =
          walk (Set.insert y names) (bound `Set.union` freeVarsExpr val) ((lti, y, val) : acc) inner
      | otherwise = Nothing
    walk names _ acc t
      | not (null affine)
      , length affine <= ModalityInfer.jointAffineMaxSlots
      , all (isAffineOver meta names . snd) affine
      = Just (JointAffine (reverse acc) fields names)
      | otherwise = Nothing
      where
        fields = tupleFieldPaths t
        affine = filter (readsAffine names . snd) fields

-- | Does an expression read one of these variables?
readsAffine :: Set.Set String -> Expr -> Bool
readsAffine names e = not (Set.null (freeVarsExpr e `Set.intersection` names))

-- | The fields of a tree of tuple constructors, each with its access path.
tupleFieldPaths :: Expr -> [([Bool], Expr)]
tupleFieldPaths (Expr _ (InjF (Named "TCons") [a, b])) =
  [ (False : p, e) | (p, e) <- tupleFieldPaths a ] ++ [ (True : p, e) | (p, e) <- tupleFieldPaths b ]
tupleFieldPaths e = [([], e)]

-- | The sample of a tuple field, and whether it is @ANY@: the field's own
-- sample or any tuple around it. The test reads each enclosing sample only
-- once the one outside it is known not to be @ANY@, since an accessor on
-- @ANY@ fails.
fieldSampleAt :: IRExpr -> [Bool] -> (IRExpr, IRExpr)
fieldSampleAt sample path = (foldl stepInto sample path, anyAlong sample path)
  where
    anyAlong s [] = IRUnaryOp OpIsAny s
    anyAlong s (b : bs) = IRIf (IRUnaryOp OpIsAny s) constTrueIR (anyAlong (stepInto s b) bs)

-- | Whether a tuple enclosing the field at this path is @ANY@ (the field's
-- own sample excluded).
anyOutsideField :: IRExpr -> [Bool] -> IRExpr
anyOutsideField _ [] = constFalseIR
anyOutsideField s [_] = IRUnaryOp OpIsAny s
anyOutsideField s (b : bs) = IRIf (IRUnaryOp OpIsAny s) constTrueIR (anyOutsideField (stepInto s b) bs)

stepInto :: IRExpr -> Bool -> IRExpr
stepInto s b = IRDestruct (if b then AcSnd else AcFst) s

-- | The joint affine engine ('jointAffineApplicable'). Every spine variable
-- is marginalised with its form. The fields reading the spine are grouped
-- into classes that covary (a covariance links two fields unless it is a
-- constant zero); a class of one is a scalar Gaussian leaf, and a larger one
-- a multivariate Gaussian density ('jointGaussianDensity') over its observed
-- fields. The other fields are independent factors, compiled as usual. A
-- cumulative query of a class of two or more is refused: the joint CDF of
-- correlated Gaussians has no closed form. A class whose covariance is a
-- constant singular matrix is declined: its law is degenerate, and its
-- measure needs the rank (affine-gaussian-forms M4).
jointAffineApply :: CompilerMetadata -> Bool -> Binding -> JointAffine -> IRExpr -> CompilerMonad (Either (Maybe String) PResult)
jointAffineApply meta cumulative binding ja sample = do
  let sr = semiringOf meta
      x = bindVar binding
      cn = chainName (getTypeInfo (bindHead binding))
  form0 <- affineFormOf meta (bindArg binding)
  let meta0 = marginaliseAs x form0 (withBindingLaw (extendMetaForLambda meta (getTypeInfo (bindHead binding)) x) binding x)
  meta' <- foldM (\m (lti, y, val) -> do
                    f <- affineFormOf m val
                    return (marginaliseAs y f (extendMetaForLambda m lti y)))
                 meta0 (jaSpine ja)
  let (affine, indep) = partition (readsAffine (jaNames ja) . snd) (jaFields ja)
  forms <- mapM (affineFormOf meta' . snd >=> shareForm) affine
  covs <- sequence [ sequence [ covEntry fi fj | fj <- forms ] | fi <- forms ]
  let n = length forms
      linked i j = i /= j && not (staticZero (covs !! i !! j))
      comps = stronglyConnComp [ (i, i, [ j | j <- [0 .. n - 1], linked i j ]) | i <- [0 .. n - 1] ]
      classes = [ sort c | CyclicSCC c <- comps ] ++ [ [i] | AcyclicSCC i <- comps ]
      covOf i j = fromMaybe const0 (covs !! i !! j)
      fieldOf i = fieldSampleAt sample (fst (affine !! i))
      staticCovOf c = mapM (\i -> mapM (\j -> maybe (Just 0) irConstFloat (covs !! i !! j)) c) c
      singular c = maybe False (not . choleskyPositive) (staticCovOf c)
      fieldNames c = intercalate ", " (map (showPath . fst . (affine !!)) c)
  case (filter ((> 1) . length) classes, filter singular classes) of
    (c : _, _) | cumulative ->
      refuse cn ("cannot compute a cumulative distribution of correlated Gaussian tuple fields "
                 ++ "(" ++ fieldNames c ++ ", sharing a latent through the binding of '" ++ x
                 ++ "'): their joint CDF has no closed form (design affine-gaussian-forms)")
    (_, c : _) -> return (Left (Just
      ("the tuple fields " ++ fieldNames c ++ " share Gaussian latents through the binding of '" ++ x
       ++ "' with a singular covariance: their joint law is degenerate, which the joint affine "
       ++ "engine does not measure (design affine-gaussian-forms M4)")))
    _ -> do
      gaussians <- forM classes $ \c -> case c of
        [i] -> do
          let (s, anyS) = fieldOf i
              form = forms !! i
              resid sigma = IROp OpDiv (IROp OpSub s (afConst form)) sigma
          r <- degenerateScaleGuard meta cumulative TFloat (afConst form) (snd (collapseAffine form)) s $ \sigma ->
                 if cumulative
                   then mass (distCumulative sr IRNormal (resid sigma))
                   else mkPResult (sealP (scaledNormalDensity sr (resid sigma) [sigma])) dim1 const1 constFalseIR
          return (zipResult (IRIf anyS) (detP (srOne sr)) r)
        _ -> do
          let guarded = isNothing (staticCovOf c)
              -- One density per subset of observed fields, selected on which
              -- are ANY: a Gaussian's marginal drops the unobserved rows.
              observed chosen [] = case reverse chosen of
                [] -> return (detP (srOne sr))
                obs -> do
                  let resid = [ IROp OpSub (fst (fieldOf i)) (afConst (forms !! i)) | i <- obs ]
                  p <- jointGaussianDensity sr guarded resid (\a b -> covOf (obs !! a) (obs !! b))
                  return (mkPResult (sealP p) (IRConst (VInt (length obs))) const1 constFalseIR)
              observed chosen (i : rest) = do
                whenObs <- observed (i : chosen) rest
                whenAny <- observed chosen rest
                return (zipResult (IRIf (snd (fieldOf i))) whenAny whenObs)
          observed [] c
      others <- forM indep $ \(path, e) -> do
        let (s, _) = fieldSampleAt sample path
            outer = anyOutsideField sample path
        if outer == constFalseIR
          then toIRInferenceSave meta' cumulative e s
          else do
            r <- guardedSubInference meta' [notIR outer] (toIRInferenceSave meta' cumulative e s)
            return (zipResult (IRIf outer) (detP (srOne sr)) r)
      return (Right (foldr1 (prodP sr) (gaussians ++ others)))
  where
    showPath [] = "the value"
    showPath p = intercalate "." (map (\b -> if b then "snd" else "fst") p)
    -- Each coefficient and constant is read by several covariances and
    -- residuals: bound once, unless it is a literal.
    shareForm (AffineForm c cs) = AffineForm <$> share "mean" c <*> traverse (share "coeff") cs
    share name e
      | Just d <- irConstFloat e = return (IRConst (VFloat d))
      | otherwise = do
          v <- mkVariable name
          setVariables [(v, e)]
          return (IRVar v)
    -- The covariance of two fields: the dot product of their coefficient
    -- vectors over the latents they share ('Nothing' when they share none).
    covEntry fa fb = case Map.elems (Map.intersectionWith (IROp OpMult) (afCoeffs fa) (afCoeffs fb)) of
      [] -> return Nothing
      ps -> Just <$> share "cov" (foldr1 (IROp OpPlus) ps)
    staticZero Nothing = True
    staticZero (Just e) = irConstFloat e == Just 0

-- | The density of a multivariate Gaussian at residual @r@ (sample minus
-- mean), covariance entries @cov i j@, through its Cholesky factor @L@: with
-- @z = L⁻¹ r@ the density is @∏ φ(zᵢ) / Lᵢᵢ@, a product of standard normal
-- leaves the semiring multiplies, so log space keeps a deep tail's precision
-- as the scalar leaf does. Unrolled into let-bindings local to the density,
-- which is selected on which fields are ANY and must not be evaluated
-- outside its arm. With @guarded@, a pivot that is not positive at run time
-- (a covariance singular for these inputs) is an error rather than a NaN.
jointGaussianDensity :: Semiring -> Bool -> [IRExpr] -> (Int -> Int -> IRExpr) -> CompilerMonad IRExpr
jointGaussianDensity sr guarded resid cov = go 0 Map.empty Map.empty []
  where
    n = length resid
    go i ls zs factors
      | i == n = return (foldr1 (srTimes sr) (reverse factors))
      | otherwise = do
          -- The off-diagonal entries of row i of L, then its pivot.
          (binds, ls') <- foldM (\(bs, m) j -> do
                v <- mkVariable "chol"
                let e = IROp OpDiv (IROp OpSub (cov i j) (sumOf [ IROp OpMult (m Map.! (i, k)) (m Map.! (j, k)) | k <- [0 .. j - 1] ]))
                                   (m Map.! (j, j))
                return (bs ++ [(v, e)], Map.insert (i, j) (IRVar v) m)) ([], ls) [0 .. i - 1]
          pv <- mkVariable "pivot"
          lv <- mkVariable "chol"
          zv <- mkVariable "z"
          let pivot = IROp OpSub (cov i i) (sumOf [ IROp OpMult (ls' Map.! (i, k)) (ls' Map.! (i, k)) | k <- [0 .. i - 1] ])
              ls'' = Map.insert (i, i) (IRVar lv) ls'
              z = IROp OpDiv (IROp OpSub (resid !! i) (sumOf [ IROp OpMult (ls'' Map.! (i, k)) (zs Map.! k) | k <- [0 .. i - 1] ])) (IRVar lv)
              factor = scaledNormalDensity sr (IRVar zv) [IRVar lv]
          rest <- go (i + 1) ls'' (Map.insert i (IRVar zv) zs) (factor : factors)
          let pivoted = IRLetIn lv (irSqrt (IRVar pv)) (IRLetIn zv z rest)
              checked
                | guarded = IRIf (IROp OpGreaterThan (IRVar pv) const0) pivoted
                    (IRError "joint Gaussian density: the covariance of the correlated tuple fields is singular for these inputs (design affine-gaussian-forms M4)")
                | otherwise = pivoted
          return (foldr (\(v, e) acc -> IRLetIn v e acc) (IRLetIn pv pivot checked) binds)
    sumOf [] = const0
    sumOf xs = foldr1 (IROp OpPlus) xs

-- | Is a constant symmetric matrix positive definite? Its Cholesky pivots
-- stay clear of zero, relative to the diagonal.
choleskyPositive :: [[Double]] -> Bool
choleskyPositive m = go 0 Map.empty
  where
    n = length m
    at i j = m !! i !! j
    go :: Int -> Map.Map (Int, Int) Double -> Bool
    go i ls
      | i == n = True
      | otherwise =
          let ls' = foldl (\acc j -> Map.insert (i, j) ((at i j - sum [ acc Map.! (i, k) * acc Map.! (j, k) | k <- [0 .. j - 1] ]) / acc Map.! (j, j)) acc) ls [0 .. i - 1]
              pivot = at i i - sum [ (ls' Map.! (i, k)) ^ (2 :: Int) | k <- [0 .. i - 1] ]
          in pivot > 1e-12 * max 1 (abs (at i i)) && go (i + 1) (Map.insert (i, i) (sqrt pivot) ls')

-- | The value of an IR expression built from number literals by arithmetic.
irConstFloat :: IRExpr -> Maybe Double
irConstFloat e = case e of
  IRConst (VFloat d) -> Just d
  IRConst (VInt k) -> Just (fromIntegral k)
  IROp OpPlus a b -> (+) <$> irConstFloat a <*> irConstFloat b
  IROp OpSub a b -> (-) <$> irConstFloat a <*> irConstFloat b
  IROp OpMult a b -> (*) <$> irConstFloat a <*> irConstFloat b
  IRUnaryOp OpNeg a -> negate <$> irConstFloat a
  IRUnaryOp OpAbs a -> abs <$> irConstFloat a
  _ -> Nothing

-- | A *saturated* call to a top-level function whose result is Normal-derived.
-- Reuse the callee's own compiled @<name>_normal@ (which returns its (mu, sigma)
-- pair) instead of re-deriving the params here: the callee's definition is an
-- unapplied Lambda whose Normal draw is parametrized by its own arguments, so
-- there is no single Normal to read params off, and descending into it hit the
-- fallthrough error (task normal-shortcut-crashes-through-function-call).
--
-- The guards mirror exactly the conditions under which 'envToIR' gives the
-- callee a 'normalFun' at all; anything else falls through to the caller's
-- error, which is the status quo.
normalParamsViaCall :: CompilerMetadata -> PType -> Expr -> Maybe (CompilerMonad (IRExpr, IRExpr))
normalParamsViaCall meta wanted expr = do
  (fname, args) <- collectCall expr []
  decl <- lookup fname (functions (compilingProgram meta))
  if pType (getTypeInfo (stripDeclLambdas decl)) == wanted
       && isNormalExtractable decl
       && length (lambdaParams decl) == length args
       -- A probabilistic argument would be *sampled* by toIRGenerate rather
       -- than conditioned on, which is not a Normal shortcut at all.
       && all ((== Deterministic) . pType . getTypeInfo) args
    then Just $ do
      argIRs <- mapM (toIRGenerate meta) args
      var <- mkVariable "normal_params"
      setVariables [(var, foldl IRApply (IRVar (fname ++ "_normal")) argIRs)]
      return (IRDestruct AcFst (IRVar var), IRDestruct AcSnd (IRVar var))
    else Nothing
  where
    collectCall (Expr _ (Apply f a)) acc      = collectCall f (a : acc)
    collectCall (Expr _ (Var n)) acc@(_ : _)  = Just (n, acc)
    collectCall _ _                           = Nothing
    lambdaParams (Expr _ (Lambda n sub)) = n : lambdaParams sub
    lambdaParams _                       = []
    stripDeclLambdas (Expr _ (Lambda _ sub)) = stripDeclLambdas sub
    stripDeclLambdas e                       = e

-- | Standard-normal CDF at 0 of the difference of two PNormal expressions.
-- left - right ~ Normal(muL - muR, sqrt(sL^2 + sR^2)); returns Phi((0 - mu) / sigma),
-- which is p(left < right). Used to give P-mode a closed form for Gaussian-vs-Gaussian
-- comparisons, where neither side is a deterministic bound.
normalDiffCdfAtZero :: CompilerMetadata -> Expr -> Expr -> CompilerMonad IRExpr
normalDiffCdfAtZero meta left right = do
  (muL, sL) <- toIRNormalParams meta left
  (muR, sR) <- toIRNormalParams meta right
  sigma <- irHypot sL sR
  let mu = IROp OpSub muL muR
  return (distCumulative (semiringOf meta) IRNormal (IROp OpDiv (IROp OpSub (IRConst (VFloat 0)) mu) sigma))

-- | Recursively extract (mu_log, sigma) as IRExprs from a PLogNormal-typed expression.
toIRLogNormalParams :: CompilerMetadata -> Expr -> CompilerMonad (IRExpr, IRExpr)
toIRLogNormalParams meta (Expr _ (InjF (Named "exp") [e]))
  | pType (getTypeInfo e) == PNormal = toIRNormalParams meta e
toIRLogNormalParams meta (Expr _ (InjF (Named "mult") [e0, e1]))
  | pType (getTypeInfo e0) == PLogNormal, pType (getTypeInfo e1) == PLogNormal = do
      (mu0, s0) <- toIRLogNormalParams meta e0
      (mu1, s1) <- toIRLogNormalParams meta e1
      sigma <- irHypot s0 s1
      return (IROp OpPlus mu0 mu1, sigma)
toIRLogNormalParams meta (Expr _ (InjF (Named "mult") [e0, e1]))
  | pType (getTypeInfo e0) == PLogNormal = do
      (mu0, s0) <- toIRLogNormalParams meta e0
      det1 <- toIRGenerate meta e1
      return (IROp OpPlus mu0 (IRUnaryOp OpLog det1), s0)
toIRLogNormalParams meta (Expr _ (InjF (Named "mult") [e0, e1]))
  | pType (getTypeInfo e1) == PLogNormal = do
      (mu1, s1) <- toIRLogNormalParams meta e1
      det0 <- toIRGenerate meta e0
      return (IROp OpPlus mu1 (IRUnaryOp OpLog det0), s1)
-- sqrt(exp x) = exp(x/2): the log-space variable is halved, so (mu_log, sigma) -> (mu_log/2, sigma/2).
toIRLogNormalParams meta (Expr _ (InjF (Named "sqrt") [e]))
  | pType (getTypeInfo e) == PLogNormal = do
      (mu, s) <- toIRLogNormalParams meta e
      return (IROp OpMult (IRConst (VFloat 0.5)) mu, IROp OpMult (IRConst (VFloat 0.5)) s)
-- sq(exp x) = (exp x)^2 = exp(2x): the log-space variable is doubled, so (mu_log, sigma) -> (2 mu_log, 2 sigma).
toIRLogNormalParams meta (Expr _ (InjF (Named "sq") [e]))
  | pType (getTypeInfo e) == PLogNormal = do
      (mu, s) <- toIRLogNormalParams meta e
      return (IROp OpMult (IRConst (VFloat 2)) mu, IROp OpMult (IRConst (VFloat 2)) s)
-- recip(exp x) = 1/exp x = exp(-x): the log-space variable is negated, so (mu_log, sigma) -> (-mu_log, sigma).
toIRLogNormalParams meta (Expr _ (InjF (Named "recip") [e]))
  | pType (getTypeInfo e) == PLogNormal = do
      (mu, s) <- toIRLogNormalParams meta e
      return (IRUnaryOp OpNeg mu, s)
-- Tuple-field projection, mirroring toIRNormalParams.
toIRLogNormalParams meta (Expr _ (InjF (Named "fst") [Expr _ (InjF (Named "TCons") [a, _])]))
  | pType (getTypeInfo a) == PLogNormal = toIRLogNormalParams meta a
toIRLogNormalParams meta (Expr _ (InjF (Named "snd") [Expr _ (InjF (Named "TCons") [_, b])]))
  | pType (getTypeInfo b) == PLogNormal = toIRLogNormalParams meta b
toIRLogNormalParams meta (Expr ti (InjF f@(Named n) [Expr _ (Var name)]))
  | n `elem` ["fst", "snd"]
  , Just expr <- lookup name (functions (compilingProgram meta)) =
      toIRLogNormalParams meta (Expr ti (InjF f [expr]))
toIRLogNormalParams meta (Expr _ (Var name))
  | Just expr <- lookup name (functions (compilingProgram meta)) = toIRLogNormalParams meta expr
toIRLogNormalParams meta e | Just act <- normalParamsViaCall meta PLogNormal e = act
toIRLogNormalParams _ e = refuse (chainName (getTypeInfo e)) $ "toIRLogNormalParams: cannot extract LogNormal params from " ++ show (pType (getTypeInfo e))

-- | True for a function type, i.e. an expression that evaluates to a callable
-- rather than to a value a density can be taken of.
isTArrowType :: RType -> Bool
isTArrowType (TArrow _ _) = True
isTArrowType _            = False

--in this implementation, I'll forget about the distinction between PDFs and Probabilities. Might need to fix that later.
-- | Expressions that have their own toIRInference handlers and must not be
-- intercepted by the PNormal/PLogNormal catch-alls below.
hasOwnInferenceHandler :: CompilerMetadata -> Expr -> Bool
-- An arrow-typed expression is a function *value*, not a distribution: what
-- probability mode wants from it is the callee's own probability function (an
-- IRLambda), which the Var and Lambda handlers produce. toIRNormalParams has no
-- Lambda case at all, and its function-name lookup resolves a Var to that
-- unapplied Lambda, so letting the catch-all in here crashed every program that
-- factors a Normal-derived computation into a helper function
-- (task normal-shortcut-crashes-through-function-call).
hasOwnInferenceHandler _    e | isTArrowType (rType (getTypeInfo e)) = True
hasOwnInferenceHandler _    (Expr _ (Apply _ _))            = True
-- A Var standing for a *local* binding -- a lambda parameter, or the variable a
-- `let` binds -- has no (mu, sigma) to read off: the Normal that earned it its
-- PNormal label was drawn at the binding site, not here, and toIRNormalParams'
-- Var equation only resolves top-level declarations. Its own equation compiles
-- it as the leaf it is (an indicator against the sample, with the value in
-- scope). Reached by a nested let whose outer variable an enclosing body-factor
-- fold has already recovered: in `let x = Normal in let y = x + 1.0 in y`, the
-- fold retypes `x + 1.0` Deterministic but leaves `y` labelled PNormal, and the
-- catch-all took the inner `Var y` (task modality-arrow-apply-crashes, bug A).
-- `Just (_, False)` is exactly the local-variable case the Var equation itself
-- dispatches on: a top-level function carries True, and Normal/Uniform are not
-- in the environment at all. (A local marginalised as an affine form is read
-- by the Gaussian catch-all through its certificate: 'readsMarginalised'.)
-- Likewise a top-level declaration whose body has no (mu, sigma) to read off
-- -- a @draw@, a call, a conditional ('isNormalExtractable') -- is answered by
-- its own probability function, which the Var equation calls: a helper with
-- no parameters, @h = draw x = Normal in x + x@, is a binding like any other
-- (task binding-resolver-one-application-rule).
hasOwnInferenceHandler meta (Expr _ (Var n))
  | Just (_, top) <- lookup n (typeEnv meta) =
      not top || maybe False (not . isNormalExtractable) (lookup n (functions (compilingProgram meta)))
-- A conditional is a *mixture*, and a mixture of two Gaussians is not a
-- Gaussian -- there is no (mu, sigma) to extract even when both arms have one,
-- and toIRNormalParams has no equation for it at all, so the catch-all could
-- only ever reach its fallthrough error. The IfThenElse equation measures the
-- arms separately and mixes them, which is right whether the condition is
-- deterministic (one arm selected) or probabilistic (a genuine mixture).
hasOwnInferenceHandler _    (Expr _ (IfThenElse _ _ _))     = True
-- Field constructors (Cons/TCons/user-ADT constructors) carry the PType of their
-- fields, which can be PNormal even though the container itself cannot be
-- inferred by toIRNormal. They have their own construction handler, so the
-- PNormal/PLogNormal catch-alls must not intercept them.
hasOwnInferenceHandler meta (Expr _ (InjF (Named name) _)) = isFieldConstructor (adtDecls meta) name
hasOwnInferenceHandler _    _                        = False

-- | A PNormal node the Gaussian catch-all answers from its (mu, sigma): one
-- reading a variable marginalised by its affine certificate, whose form
-- 'toIRNormalParams' collapses, or any node without a handler of its own.
gaussianLeaf :: CompilerMetadata -> Expr -> Bool
gaussianLeaf meta e = case probeGate of
  Just "A1" -> lawGate False meta e
  Just "A2" -> lawGate True meta e
  Just "A4" -> lawGate True meta e
  _ -> readsMarginalised meta e || not (hasOwnInferenceHandler meta e)

{-# NOINLINE probeTraceOn #-}
probeTraceOn :: Bool
probeTraceOn = unsafePerformIO (fmap (== Just "1") (lookupEnv "NEST_PROBE_TRACE"))

{-# NOINLINE probeGate #-}
probeGate :: Maybe String
probeGate = unsafePerformIO (lookupEnv "NEST_PROBE_GATE")

-- PROBE: the catch-all gate read off the codegen law (re-inferred on demand
-- under every recovered variable), the binder environment and the binding
-- certificate. @allApply@: exclude every application, not only one whose
-- head carries a binding certificate.
lawGate :: Bool -> CompilerMetadata -> Expr -> Bool
lawGate allApply meta e@(Expr ti nd)
  | isTArrowType (rType ti) = False
  | otherwise = case nd of
      Var n | Just bv <- Map.lookup n (lawEnv meta) -> isJust (bvForm bv)
      Var n | Just (_, False) <- lookup n (typeEnv meta) -> False
      Apply l _ | allApply -> False
                | headBinding l -> False
      _ -> gaussianJust (ModalityInfer.lawJust (codegenLaw meta e))
  where
    headBinding l = isBindingLaw (chainName (getTypeInfo l)) || isBindingLaw (ModalityInfer.callBindingKey (chainName ti))
    isBindingLaw k = case Map.lookup k (lawTable meta) of
      Just (ModalityInfer.Law _ (ModalityInfer.JBinding _)) -> True
      _ -> False
    gaussianJust j = case j of
      ModalityInfer.JLeaf _ _ -> True
      ModalityInfer.JAffine _ -> True
      _ -> False

codegenLaw :: CompilerMetadata -> Expr -> Law
codegenLaw meta e = case recoveredVars meta of
  [] -> nodeLaw meta e
  rec -> ModalityInfer.reinferLawGiven (reinferContext meta) rec e

-- | Does this scalar expression read a binding marginalised as an affine form
-- ('affineVars'), with an affine form over it ('isAffineOver')?
readsMarginalised :: CompilerMetadata -> Expr -> Bool
readsMarginalised meta e =
  not (isTArrowType (rType (getTypeInfo e)))
    && mentionsAffineVar meta e
    && isAffineOver meta (affineVars meta) e

-- | A Gaussian (or lognormal) leaf whose scale can be zero at run time is a
-- point mass there, not a density: @z * Normal@ with @z = 0@ is the Dirac at
-- 0, and dividing by the zero scale answered NaN at dim 1 (task
-- helper-parameter-zero-factor-answers-nan; the static-zero twin is the
-- Dirac-law clause, 'lawPoint'). @build sigma@ is the ordinary leaf;
-- when the scale may vanish ('scaleMayVanish') it is let-bound and the leaf
-- selects, at run time, between that and the point mass at @point@ (an
-- equality indicator, or a step for a cdf). A scale that is a nonzero
-- constant by construction keeps its ordinary leaf and emits no guard.
--
-- The ordinary leaf reads the scale through @if sigma == 0 then 1 else
-- sigma@. Where the scale is zero that leaf is not selected, so its value is
-- unchanged, but the batched backend's eager @torch.where@ still
-- differentiates it, and a division by the zero scale there made the sample
-- gradient NaN.
degenerateScaleGuard :: CompilerMetadata -> Bool -> RType -> IRExpr -> IRExpr -> IRExpr
                     -> (IRExpr -> PResult) -> CompilerMonad PResult
degenerateScaleGuard meta cumulative rt point sigma sample build
  | not (scaleMayVanish sigma) = return (build sigma)
  | otherwise = do
      v <- mkVariable "sigma"
      setVariables [(v, sigma)]
      let sr = semiringOf meta
          dirac | cumulative = mass (compareValueExpr sr rt point sample)
                | otherwise  = indicatorP sr (equalityGuard rt point sample)
          isZero = IROp OpEq (IRVar v) (IRConst (VFloat 0))
          safeScale = IRIf isZero (IRConst (VFloat 1)) (IRVar v)
      return (zipResult (IRIf isZero) dirac (build safeScale))

-- | False only for a scale that is nonzero whatever the program's inputs: a
-- nonzero literal, and products, absolute values, negations and Gaussian-sum
-- scales ('irSqrt' of a sum of squares, 'irHypot') built from such. Anything
-- reading a runtime value -- a parameter, a network output, a let-bound
-- scale -- may vanish.
scaleMayVanish :: IRExpr -> Bool
scaleMayVanish = not . nonzero
  where
    nonzero (IRConst (VFloat s)) = s /= 0 && not (isNaN s)
    nonzero (IROp OpMult a b) = nonzero a && nonzero b
    nonzero (IROp OpDiv a b) = nonzero a && nonzero b
    nonzero (IRUnaryOp OpAbs a) = nonzero a
    nonzero (IRUnaryOp OpNeg a) = nonzero a
    nonzero (IRUnaryOp OpExp (IROp OpMult (IRConst (VFloat 0.5)) (IRUnaryOp OpLog (IROp OpPlus (IROp OpMult a _) (IROp OpMult b _))))) =
      nonzero a || nonzero b
    nonzero _ = False

failConversion :: Expr -> IRExpr
failConversion = error "Cannot convert VClosure"

toIRInference :: CompilerMetadata -> Bool -> Expr -> IRExpr -> CompilerMonad PResult
--toIRInference meta cumulative expr sample | trace (show expr) False = undefined
-- A witnessed sample can itself be the 'VAnyExcept' placeholder an '==' (or ADT
-- constructor-test) inverse produces on its False branch ("any value other
-- than this one") -- either bare, or still wrapped in the 'IRIf' that selects
-- it. 'transportDirect' used to produce exactly this shape when it probed the
-- True/False polarity of a comparison the witnessed variable occurs in, and
-- handed it on as a point; it now turns it into a 'WExcept' set instead
-- ('witnessSet'), whose bare-complement measure is this same split. The
-- clause stays for any other producer of a sentinel-valued sample reaching
-- the bound distribution's own inference, rather than through the InjF-probability
-- 'hasAnyExcept' combinator below (which only fires when the comparison
-- itself, not some downstream consumer of its witness, is the thing being
-- queried). Arithmetic on the sentinel -- a density's '(sample - mu)/sigma',
-- say -- is undefined: 'VAnyExcept' names a set, not a point. Previously that
-- reached 'IROptimizer.forceOp' and the interpreter's own operator evaluator
-- as a raw operand and crashed both (task set-witness-eq-o2-optimizer-crash).
-- Splitting here, generically over whichever leaf is being inferred (Normal,
-- Uniform, a user function, ...), mirrors the split the direct InjF case
-- performs: the ANY-branch mass minus the excepted point's own mass/density.
-- A hole: the masked leaf of a pruned observation (design
-- witnessed-per-query-capability, task per-mask-variants-by-pruning;
-- 'SPLL.ObservationMask.pruneObservation'). It is the unit factor -- mass one,
-- dim 0, possible, no branch -- and it never reads the sample: the slot it
-- replaced is the one the query masked, so whatever value the dispatcher handed
-- this variant there is not an observation. First, so no clause below (the
-- equality guard of an ordinary 'Constant', the Boolean CDF split) gets to
-- compare against it. 'Constant VAny' cannot occur in a user program
-- ('SPLL.Validator' forbids it), so this fires on holes only.
toIRInference meta _ (Expr _ (Constant VAny)) _ = return (detP (srOne (semiringOf meta)))
toIRInference meta cumulative e sample
  | Just (binds, shape) <- anyExceptSampleShape sample = do
  let sr = semiringOf meta
  -- 'binds' are 'sample's own leading let-bindings (e.g. 'transportDirect's
  -- materialised anchors), stripped off to see the shape beneath. Registering
  -- them via 'setVariables' -- the same mechanism the InjF 'hasAnyExcept'
  -- combinator below uses for its own seeded variables -- rather than
  -- rewrapping the result afterwards keeps them properly threaded through
  -- 'guardedSubInference'/'closeResult's own let-hoisting, which floats a
  -- sub-result's binding to a scope a post-hoc rewrap would sit below.
  setVariables binds
  -- Both operands of the subtraction are compiled 'unpruned': a pruned
  -- excepted mass would inflate the difference, and a pruned marginal could
  -- drive it negative.
  let metaSub = unpruned meta
  case shape of
    Left ex -> do
      anyRes    <- anyMarginal metaSub cumulative e
      exceptRes <- toIRInferenceSave metaSub cumulative e ex
      mixSubP sr (rBranches exceptRes) anyRes exceptRes
    Right (cond, isPosAny, nonAnyExpr, exceptExpr) -> do
      let subGuard = if isPosAny then cond else notIR cond
      let nonGuard = notIR subGuard
      nonAnyRes <- guardedSubInference meta [nonGuard] (toIRInference meta cumulative e nonAnyExpr)
      anyRes    <- anyMarginal metaSub cumulative e
      exceptRes <- guardedSubInference metaSub [subGuard] (toIRInference metaSub cumulative e exceptExpr)
      subRes <- mixSubP sr (rBranches exceptRes) anyRes exceptRes
      let ifSample a na = if isPosAny then IRIf cond a na else IRIf cond na a
      return (zipResult ifSample subRes nonAnyRes)
-- CDFs on Booleans make little sense. We define that False < True. Therefor cdf(True) = 1 and cdf(False) = pdf(False)
toIRInference meta True expr sample | rType (getTypeInfo expr) == TBool = do
  false <- toIRInference meta False expr (IRConst (VBool False))
  -- cdf(True) = 1 is always attainable; cdf(False) inherits the False case.
  return (mkPResult (sealP (IRIf sample (srOne (semiringOf meta)) (unP (rProb false)))) dim0 (rBranches false)
                  (IRIf sample constFalseIR (rImposs false)))
-- A node whose certificate is a point mass of known value ('lawPoint'): the
-- value is compared against the sample, as for a literal 'Constant'. This is
-- the zero rule of @mult(0, y)@ read off the law (task
-- mult-inversion-unguarded-at-zero, design law-carrying-modality §E): the
-- product is never inverted through a division by its zero factor, and a
-- zero bound by a @draw@ or a value set {0} counts as the literal does. It
-- also measures @draw z = Normal in 0.0 * z@ at its point, whose binding
-- nothing reads the value of.
toIRInference meta cumulative e@(Expr TypeInfo {rType=rt} _) sample
  | Just v <- lawPoint meta e =
      if cumulative
        then return (mass (compareValueExpr (semiringOf meta) rt (IRConst (valueToIR v)) sample))
        else return (indicatorP (semiringOf meta) (equalityGuard rt (IRConst (valueToIR v)) sample))
-- A conjunction of clauses over enumerable draws whose clauses share the draws
-- in a cycle: variable elimination over the draws ('ConstraintNet'), instead
-- of the nested joint enumeration the stack would otherwise get.
toIRInference meta False e sample
  | Just net <- constraintNet meta e = compileConstraintNet meta net sample
toIRInference meta _ e _
  | pType (getTypeInfo e) `elem` [PNormal, PLogNormal]
  , probeTraceOn
  , trace (probeLine meta e) False = undefined
toIRInference meta False e sample | pType (getTypeInfo e) == PNormal, gaussianLeaf meta e = do
  (mu, sigma0) <- gaussianParams meta e
  degenerateScaleGuard meta False TFloat mu sigma0 sample $ \sigma ->
    density (scaledNormalDensity (semiringOf meta) (IROp OpDiv (IROp OpSub sample mu) sigma) [sigma]) sample
toIRInference meta True e sample | pType (getTypeInfo e) == PNormal, gaussianLeaf meta e = do
  (mu, sigma0) <- gaussianParams meta e
  degenerateScaleGuard meta True TFloat mu sigma0 sample $ \sigma ->
    mass (distCumulative (semiringOf meta) IRNormal (IROp OpDiv (IROp OpSub sample mu) sigma))
toIRInference meta False e sample | pType (getTypeInfo e) == PLogNormal, not (hasOwnInferenceHandler meta e) = do
  (mu, sigma0) <- toIRLogNormalParams meta e
  let sr = semiringOf meta
  let positive = IROp OpGreaterThan sample const0
  let negativeGuard x = IRIf positive x (srZero sr)
  -- A degenerate scale is a point mass at exp(mu), which is positive, so the
  -- support guard below stays right around it.
  r <- degenerateScaleGuard meta False TFloat (IRUnaryOp OpExp mu) sigma0 sample $ \sigma ->
    let correctedSample = IROp OpDiv (IROp OpSub (IRUnaryOp OpLog sample) mu) sigma
    in density (scaledNormalDensity sr correctedSample [sigma, sample]) sample
  -- A non-positive sample is outside the lognormal's support: impossible, not
  -- merely unlikely. Support boundaries are the one way a *density* leaf can be
  -- a structural zero, and they are known statically here.
  return (impossibleWhen (notIR positive) (onProb negativeGuard r))
toIRInference meta True e sample | pType (getTypeInfo e) == PLogNormal, not (hasOwnInferenceHandler meta e) = do
  (mu, sigma0) <- toIRLogNormalParams meta e
  let sr = semiringOf meta
  let positive = IROp OpGreaterThan sample const0
  let negativeGuard x = IRIf positive x (srZero sr)
  r <- degenerateScaleGuard meta True TFloat (IRUnaryOp OpExp mu) sigma0 sample $ \sigma ->
    mass (distCumulative sr IRNormal (IROp OpDiv (IROp OpSub (IRUnaryOp OpLog sample) mu) sigma))
  return (impossibleWhen (notIR positive) (onProb negativeGuard r))
-- Distribution primitives (reserved-name Vars). Normal usually reaches the PNormal
-- catch-all above; these equations are the direct density/CDF leaves for Uniform and
-- the defensive Normal fallback.
toIRInference meta False (Expr _ (Var "Normal")) sample = return (density (distDensity (semiringOf meta) IRNormal sample) sample)
-- Unlike Normal, Uniform has bounded support: off it the density is not a tiny
-- tail value but an impossible event, and saying so structurally is what keeps
-- 'mixWith' from having to read it back off the zero.
toIRInference meta False (Expr _ (Var "Uniform")) sample =
  return (impossibleWhen (outsideUnitInterval sample) (density (distDensity (semiringOf meta) IRUniform sample) sample))
toIRInference meta True (Expr _ (Var "Normal")) sample = return (mass (distCumulative (semiringOf meta) IRNormal sample))
toIRInference meta True (Expr _ (Var "Uniform")) sample = return (mass (distCumulative (semiringOf meta) IRUniform sample))
toIRInference _ _ (Expr _ (Constant (VError e))) _ = return (detP (IRError e))
toIRInference meta False (Expr TypeInfo {rType=rt} (Constant value)) sample = do
  let comp = equalityGuard rt (IRConst (fmap failConversion value)) sample
  return (indicatorP (semiringOf meta) comp)
toIRInference meta True (Expr TypeInfo {rType=rt} (Constant value)) sample = return (mass (compareValueExpr (semiringOf meta) rt (IRConst (valueToIR value)) sample))
toIRInference meta True (Expr _ (ThetaI a i)) sample = do
  a' <- toIRGenerate meta a
  return (mass (IRIf (IROp OpLessThan sample (IRDestruct (AcTheta i) a')) (srZero (semiringOf meta)) (srOne (semiringOf meta))))
toIRInference meta False (Expr _ (ThetaI a i)) sample = do
  a' <- toIRGenerate meta a
  return (indicatorP (semiringOf meta) (IROp OpApprox sample (IRDestruct (AcTheta i) a')))
-- A negated condition is the un-negated one with the arms swapped. The
-- equation below derives the False weight as the complement of the True
-- weight, and that complement cannot carry a null-set convention: the True
-- weight of @not (Normal == 0.5)@ is the mass 1, whose complement is the mass
-- 0, so the density convention of the equality's True outcome (task
-- sampling-matches-pdf-continuous-equality-density) was lost and the if-flip
-- of @if Normal == 0.5 then 1 else 2@ answered p(1) impossible. Swapping
-- measures the condition at the polarity that carries the density directly
-- (task null-set-conventions-not-preserved-under-negation).
toIRInference meta cumulative (Expr ti (IfThenElse (Expr _ (InjF (Named "not") [cond])) left right)) sample =
  toIRInference meta cumulative (Expr ti (IfThenElse cond right left)) sample
toIRInference meta cumulative (Expr _ (IfThenElse cond left right)) sample = do
  var_condT_p <- mkVariable "condT"
  var_condF_p <- mkVariable "condF"
  -- 'cond' is TBool, so its mass is an exhaustive two-way partition:
  -- p(cond=False) = 1 - p(cond=True). Deriving the complement this way
  -- (the same identity already used for gt/lt against a deterministic bound
  -- and for two-Normal comparisons, both below) avoids a second full
  -- recursive compile of 'cond' -- which, when 'cond' is itself a nested
  -- Bool IfThenElse, doubles the work at every nesting level and turned
  -- compiling a depth-d chain of nested boolean conditions into an O(2^d)
  -- blowup (fuzz-qc-compiler-bugs item 3: seconds at depth 4, unusable
  -- past depth ~6). rDim is carried over unchanged (any TBool result is
  -- structurally dim 0, same as condTrue's). rImposs is derived from the
  -- value, the same discrete-mass exception 'opaqueMass' already relies on
  -- ("only a discrete mass may derive the flag from its value" -- an exact
  -- semiring zero here genuinely means the complementary event cannot occur).
  --
  -- The complement MUST go through 'srComplement', not a literal @1 - p@:
  -- under 'logSpace' the operands are log-probabilities, where the complement
  -- is @log(1 - exp x)@ and a linear @1 - x@ is simply a different number
  -- (this is what 'LogSpaceMatchesLinear' catches).
  let sr = semiringOf meta
  -- The condition is compiled 'unpruned': its False-weight is the complement
  -- of its True-probability, and the complement of a pruned (lower-bound)
  -- value is an upper bound -- see 'unpruned'. The arms below keep pruning.
  condTrue <- toIRInference (unpruned meta) False cond (IRConst (VBool True))
  let condTrueExpr  = unP (rProb condTrue)
  -- The False weight is "certain minus p(cond=True)" in the semiring's sense
  -- ('mixSubP'), not a bare 1 - p: when the True outcome is itself a density
  -- -- a continuous @x == c@, a null event reported at dim > 0 -- a mass minus
  -- a density is the mass, so the False branch carries the whole unit mass at
  -- dim 0. A bare complement answered @1 - density@ at the density's dim there,
  -- a number with no probabilistic meaning (task
  -- sampling-matches-pdf-continuous-equality-density), and disagreed with the
  -- set-witness engine's answer for the let-bound spelling of the same program.
  -- For a dim-0 condition the two coincide: 'mixWith' only subtracts at equal
  -- dims, which is 'srComplement' exactly. The combine is spelled
  -- 'srComplement' of the subtrahend rather than 'srMinus' (the minuend is
  -- always the semiring one, so the two agree): max-product defines a
  -- complement but refuses 'srMinus' outright ('mapHasNoExcept'), and every
  -- if-then-else would otherwise stop compiling under it.
  condFalseMix <- mixWith (\_ p -> srComplement sr p) const0 (mass (srOne sr)) condTrue
  let condFalseExpr = unP (rProb condFalseMix)
  -- Every later read of a condition weight reads its binding: the raw
  -- 'condTrueExpr' is the condition's whole probability field, and the arm
  -- guards and branch-count checks below read it three to four times (task
  -- presult-unbound-block-copied-per-field).
  let condTrueV  = IRVar var_condT_p
      condFalseV = IRVar var_condF_p
  let condFalse = mkPResult (sealP condFalseExpr) (rDim condFalseMix) const0
                          (IROp OpEq condFalseV (srZero sr))
  setVariables [(var_condT_p, condTrueExpr), (var_condF_p, condFalseExpr)]

  -- The arm is weighted by the condition's probability -- an independent factor,
  -- so 'prodP'. The branch count is the exception to the product rule: both arms
  -- share ONE condition, so its count is added once, below, and each arm carries
  -- only its own count through the product.
  let weighByCond v condRes armRes =
        onBranches (const (rBranches armRes))
          (prodP sr (mkPResult (sealP (IRVar v)) (rDim condRes) const0 (rImposs condRes)) armRes)
  -- Whether the condition's own probability is (approximately) the semiring
  -- zero: linear 0.0, or log-space negative infinity. Comparing against the
  -- literal 0.0 here would falsely treat every log-space arm as live (a log
  -- probability is essentially never exactly 0.0). Log-space uses exact
  -- equality against -infinity rather than OpApprox's subtraction-based test:
  -- (-inf) - (-inf) is NaN, which would make an approx-equality test against
  -- two structurally-impossible operands wrongly report "not equal" (i.e.
  -- "live"), the wrong direction for a check whose job is to skip evaluating
  -- an arm that may hold a nonterminating recursive call.
  let deadArm c = if srLogSpace sr then IROp OpEq c (srZero sr)
                                   else IROp OpApprox c (srZero sr)
  let liveArm = notIR . deadArm
  -- Each arm is zero-checked with the same IRIf short-circuit the probability
  -- fields use, so a dead arm's count -- and any recursive call inside it --
  -- is never evaluated. That is what makes a recursive program's branch count
  -- terminate at all (task bc-recursive-prob-divergence).
  let zeroCheckBC c bc = IRIf (deadArm c) const0 bc

  let rt = rType (getTypeInfo left)
  case rt of
    -- Arrow-typed arms: each arm's compiled 'rProb' is itself a CLOSURE (see
    -- the 'Lambda' equation two cases up -- 'detP (IRLambda name irTuple)'),
    -- not a scalar, so weighing it by the condition's probability ('prodP')
    -- or summing the two arms ('mixP') is arithmetic on a function value --
    -- exactly the crash task arrow-lifted-mixture-for-function-values exists
    -- to fix ("Mult can only multiply numbers ...: VClosure"). Lift the
    -- combinators pointwise instead of applying them to the closures
    -- directly: mix(p_c, t, g) == \z -> mix(p_c, unpack(t z), unpack(g z)).
    -- Build a NEW closure over a fresh argument 'z' whose body, once applied,
    -- reduces to the ordinary scalar mixture of each arm's own
    -- (prob, dim, bc, imposs) AT that point -- ordinary, because opening a
    -- closure at one concrete 'z' always yields a plain value's PResult (a
    -- still-arrow-typed result, i.e. a curried multi-argument mixture,
    -- recurses through this very equation the next time IT is combined --
    -- not handled here; see task callee-normalize-curried-and-accessor-gaps
    -- and the arrow-lift task's own declined-scope note).
    --
    -- topK pruning is NOT implemented for this path: the pruned selection
    -- above picks among three PRE-COMPUTED packed alternatives, and here the
    -- "alternative" only exists once applied to an argument that isn't known
    -- yet. Always computing the exact (unpruned) mixture is a strict
    -- refinement of what topK would have approximated -- never a regression
    -- from the pre-fix behaviour of crashing outright -- so 'thr' is simply
    -- not consulted on this branch.
    TArrow _ _ -> do
      let metaTrue  = meta { accProb = srTimes sr (accProb meta) (IRVar var_condT_p) }
      let metaFalse = meta { accProb = srTimes sr (accProb meta) (IRVar var_condF_p) }
      trueClosure  <- toIRInference metaTrue  cumulative left  sample
      falseClosure <- toIRInference metaFalse cumulative right sample
      zVar <- mkVariable "argZ"
      closureBody <- scoped (do
        trueCallV  <- mkVariable "armTcall"
        falseCallV <- mkVariable "armFcall"
        let trueBind  = (trueCallV,  IRApply (unP (rProb trueClosure))  (IRVar zVar))
            falseBind = (falseCallV, IRApply (unP (rProb falseClosure)) (IRVar zVar))
        -- Let-bind each arm's application ONCE (mirroring the ReadNN/curried-
        -- call-spine idiom elsewhere in this module) rather than calling
        -- 'unpackResult' directly on the raw 'IRApply': that destructures its
        -- argument into four separate projections, which would otherwise
        -- inline four copies of a call that may itself be an arbitrarily
        -- expensive (or recursive) sub-inference. 'closeResult' places the
        -- binding inside the dead-arm guard below, so a call whose condition
        -- cannot hold is still never evaluated.
        trueAtZ  <- closeResult sr "armTz" [liveArm condTrueV]  (openWith [trueBind]  (unpackResult trueCallV))
        falseAtZ <- closeResult sr "armFz" [liveArm condFalseV] (openWith [falseBind] (unpackResult falseCallV))
        let weighedTrue  = weighByCond var_condT_p condTrue  trueAtZ
            weighedFalse = weighByCond var_condF_p condFalse falseAtZ
            branchesZ = IROp OpPlus (zeroCheckBC condTrueV  (rBranches weighedTrue))
                                    (zeroCheckBC condFalseV (rBranches weighedFalse))
        mixP sr branchesZ weighedTrue weighedFalse) <&> generateLetInBlock meta
      return (detP (IRLambda zVar closureBody))
    _ -> do
      -- p(y) = if p_cond < thresh then p_else(y) * (1-p_cond(y)) else if p_cond > 1 - thresh then p_then(y) * p_cond(y) else p_then(y) * p_cond(y) + p_else(y) * (1-p_cond(y))
      let thr = topKThreshold (compilerConfig meta)
      -- We need to restart the monad stack, because variables inside the branches may not be valid outside
      -- E.g. if length(a) > 0 then a[0] else ...
      -- If we were to access a[0] outside of the branch we would error
      mul1Raw <- scoped (do
        let metaTrue = meta { accProb = srTimes sr (accProb meta) (IRVar var_condT_p) }
        weighByCond var_condT_p condTrue <$> toIRInference metaTrue cumulative left sample)
      mul2Raw <- scoped (do
        let metaFalse = meta { accProb = srTimes sr (accProb meta) (IRVar var_condF_p) }
        weighByCond var_condF_p condFalse <$> toIRInference metaFalse cumulative right sample)
      -- If probability of this branch is 0 then set the product to 0 manually. This branch could throw an error multiplied by 0
      -- A condition that cannot hold makes its arm an impossible event, which is
      -- exactly what the mixture below needs to know to drop it -- so record it
      -- rather than leaving the zeroed product to be recognised numerically.
      -- The check is the arm block's guard (see 'closeResult'), so an arm whose
      -- condition cannot hold is never evaluated -- it may hold the recursive call
      -- the check exists to skip.
      mul1Zeroed <- closeResult sr "armT" [liveArm condTrueV] mul1Raw
      mul2Zeroed <- closeResult sr "armF" [liveArm condFalseV] mul2Raw
      let leftBranchesExpr  = rBranches mul1Zeroed
      let rightBranchesExpr = rBranches mul2Zeroed
      -- Dispatching is free: a node that delegates to sub-computations contributes
      -- no branch of its own, so the count is the sum of whichever arms were
      -- actually alive -- no term for evaluating the condition, and no -1 wash.
      -- (The previous formula, cond + left + right - 1, telescoped to left + right
      -- only because every condition tested so far happened to be leaf-shaped with
      -- its own count of exactly 1; a compound condition -- a nested if, a call --
      -- inflated the parent by its dispatch cost for no principled reason. Every
      -- other combinator here -- the enumerated sum, toIREnumerate, the topK dispatch --
      -- already sums surviving children and adds nothing for dispatching.)
      let branches = IROp OpPlus (zeroCheckBC condTrueV  leftBranchesExpr)
                                 (zeroCheckBC condFalseV rightBranchesExpr)
      addRes <- mixP sr branches mul1Zeroed mul2Zeroed
      case thr of
        Just _ -> do
          -- Pick among the three whole packed results ONCE, bound to a single
          -- variable, rather than wrapping each of the four PResult fields in
          -- its own copy of the accTrue/accFalse IRIf (the previous shape):
          -- that field-wise wrapping is exactly the duplication pattern
          -- 'closeResult' exists to avoid (see its docs) -- here it wasn't
          -- routed through closeResult at all, so it re-embedded mul1Zeroed's/
          -- mul2Zeroed's/addRes's own fields FOUR times per level. Since this
          -- whole 'IfThenElse' case can itself be 'cond' of an enclosing
          -- topK-guarded IfThenElse, that 4x-per-level duplication compounds
          -- with nesting depth into an exponential blowup independent of (and
          -- compounding on top of) the condTrue/condFalse fix above
          -- (fuzz-qc-compiler-bugs item 3: nested topK-guarded conditions timed
          -- out well before the plain default-config case did).
          accTrueV <- mkVariable "accTrue"
          accFalseV <- mkVariable "accFalse"
          setVariables [(accTrueV, srTimes sr (accProb meta) (IRVar var_condT_p))]
          setVariables [(accFalseV, srTimes sr (accProb meta) (IRVar var_condF_p))]
          prunedV <- mkVariable "pruned"
          let prunedExpr = IRIf
                (IROp OpLessThan (IRVar accTrueV) (IRVar topKCutoffParamName))
                (packResult mul2Zeroed)
                (IRIf (IROp OpLessThan (IRVar accFalseV) (IRVar topKCutoffParamName))
                  (packResult mul1Zeroed)
                  (packResult addRes))
          setVariables [(prunedV, prunedExpr)]
          return (unpackResult prunedV)
        -- p(y) = p_then(y) * p_cond(y) + p_else(y) * (1-p_cond(y))
        Nothing -> return addRes
-- Both sides Gaussian: left - right ~ Normal(muL - muR, sqrt(sL^2 + sR^2)), so the
-- comparison is that difference's CDF evaluated at 0. Neither side is Deterministic,
-- so the bound-based equations below do not apply. resolveCompCons types this Bool
-- as Integrate (a closed-form discrete probability), matching the dim-0 result here.
toIRInference meta False (Expr _ (InjF (Named "gt") [left, right])) sample
  | pType (getTypeInfo left) == PNormal && pType (getTypeInfo right) == PNormal = do
    cdfAt0 <- normalDiffCdfAtZero meta left right
    -- p(left > right) = p(diff > 0) = 1 - cdf(0), spelled through
    -- 'complementWhen' so the upper tail keeps its precision
    mass <$> complementWhen (semiringOf meta) sample cdfAt0
toIRInference meta False (Expr _ (InjF (Named "lt") [left, right])) sample
  | pType (getTypeInfo left) == PNormal && pType (getTypeInfo right) == PNormal = do
    cdfAt0 <- normalDiffCdfAtZero meta left right
    -- p(left < right) = p(diff < 0) = cdf(0)
    mass <$> complementWhen (semiringOf meta) (notIR sample) cdfAt0
toIRInference meta False (Expr _ (InjF (Named "gt") [left, right])) sample
  | pType (getTypeInfo left) == Deterministic = do --p(x | const > var)
    var <- mkVariable "fixed_bound"
    l <- toIRGenerate meta left
    setVariables [(var, strictBelowBound right l)]
    integ <- toIRInference (unpruned meta) True right (IRVar var)  -- complemented below, see 'unpruned'
    -- 'complementWhen' rather than a let-bound CDF and its complement, so a
    -- normal upper tail keeps its precision ('upperTailComplement')
    returnExpr <- complementWhen (semiringOf meta) (notIR sample) (unP (rProb integ))
    -- A comparison's mass, not a structural choice: possible either way.
    return (mkPResult (sealP returnExpr) dim0 (rBranches integ) constFalseIR)
  | pType (getTypeInfo right) == Deterministic = do --p(x | var >= const)
    var <- mkVariable "fixed_bound"
    r <- toIRGenerate meta right
    setVariables [(var, r)]
    integ <- toIRInference (unpruned meta) True left (IRVar var)  -- complemented below, see 'unpruned'
    -- 'complementWhen' rather than a let-bound CDF and its complement, so a
    -- normal upper tail keeps its precision ('upperTailComplement')
    returnExpr <- complementWhen (semiringOf meta) sample (unP (rProb integ))
    -- A comparison's mass, not a structural choice: possible either way.
    return (mkPResult (sealP returnExpr) dim0 (rBranches integ) constFalseIR)
toIRInference meta False (Expr _ (InjF (Named "lt") [left, right])) sample
  | pType (getTypeInfo left) == Deterministic = do --p(x | const >= var)
    var <- mkVariable "fixed_bound"
    l <- toIRGenerate meta left
    setVariables [(var, l)]
    integ <- toIRInference (unpruned meta) True right (IRVar var)  -- complemented below, see 'unpruned'
    -- 'complementWhen' rather than a let-bound CDF and its complement, so a
    -- normal upper tail keeps its precision ('upperTailComplement')
    returnExpr <- complementWhen (semiringOf meta) sample (unP (rProb integ))
    -- A comparison's mass, not a structural choice: possible either way.
    return (mkPResult (sealP returnExpr) dim0 (rBranches integ) constFalseIR)
  | pType (getTypeInfo right) == Deterministic = do --p(x | var < const)
    var <- mkVariable "fixed_bound"
    r <- toIRGenerate meta right
    setVariables [(var, strictBelowBound left r)]
    integ <- toIRInference (unpruned meta) True left (IRVar var)  -- complemented below, see 'unpruned'
    -- 'complementWhen' rather than a let-bound CDF and its complement, so a
    -- normal upper tail keeps its precision ('upperTailComplement')
    returnExpr <- complementWhen (semiringOf meta) (notIR sample) (unP (rProb integ))
    -- A comparison's mass, not a structural choice: possible either way.
    return (mkPResult (sealP returnExpr) dim0 (rBranches integ) constFalseIR)
-- A comparison against a random but enumerable bound (task
-- uniform-below-random-threshold-no-forward): a Bernoulli whose rate is
-- itself random, @Uniform < (if b then 0.9 else 0.1)@ once DrawSinking has
-- moved @draw b@ into the threshold. Neither side is Deterministic, so the
-- two equations above do not apply, and the other side has no
-- 'DiscreteValues' domain, so the enumerate-both grid does not either. The
-- operands are independent ('enumeratedBoundShape'), so
--
--   p(cmp = sample) = sum over v in dom(E) of P(E = v) * p(cmp against v = sample)
--
-- where the inner factor is exactly the fixed-bound equation's: the other
-- side's CDF at @v@, complemented when the outcome asks for its upper tail.
-- ModalityInfer's 'compareGround' admits this shape under the same
-- conditions, and this equation must not outrun it.
toIRInference meta False (Expr _ (InjF (Named cmp) [left, right])) sample
  | cmp `elem` ["gt", "lt"]
  , Just (enumLeft, enumE, cdfE) <- enumeratedBoundShape meta left right = do
    let sr = semiringOf meta
    let enumList = head [x | DiscreteValues x <- tags (getTypeInfo enumE)]
    -- The CDF side lies below the bound when it is the left operand of @<@
    -- or the right operand of @>@; the True outcome is then its CDF, and
    -- the False outcome the complement (and the other way round otherwise).
    let cdfBelow = (cmp == "lt") /= enumLeft
    bnd <- mkVariable "enumerated_bound"
    mTbl <- materializeOperandTable meta enumE
    returnO <- scoped $ do
      pE <- operandProb meta mTbl enumE (IRVar bnd)
      let cdfAt = if cdfBelow then strictBelowBound cdfE (IRVar bnd) else IRVar bnd
      integ <- toIRInference (unpruned meta) True cdfE cdfAt  -- complemented below, see 'unpruned'
      pCmp <- complementWhen sr (if cdfBelow then notIR sample else sample) (unP (rProb integ))
      return (srTimes sr pE pCmp)
    let (outerBinds, body') = hoistInvariantBindings bnd (closeExpr returnO id)
    setVariables outerBinds
    opaqueMass sr (enumSumNode sr bnd enumList body') const0
-- The run-time twin of the Dirac-law clause ('lawPoint') (task
-- helper-parameter-zero-factor-answers-nan): a deterministic factor that is
-- not statically known nonzero -- a helper's parameter, say -- can still be
-- zero when the product runs, and then the product is the same point mass,
-- while the inversion below divides by it (its applicability guard found every
-- value impossible). Branch on it: the point mass when it is zero, and the
-- ordinary compile, recorded in 'zeroGuardedProducts' so it does not branch
-- again, otherwise. A Gaussian product never gets here: the PNormal clause
-- above compiles it, and 'degenerateScaleGuard' handles its zero scale.
toIRInference meta cumulative e@(Expr TypeInfo {rType=rt, chainName=cn} (InjF (Named name) [left, right])) sample
  | name `elem` ["mult", "multI"]
  , Just factor <- runtimeZeroFactor left right
  , not (cn `Set.member` zeroGuardedProducts meta) = do
      f <- toIRGenerate meta factor
      v <- mkVariable "factor"
      setVariables [(v, f)]
      let sr = semiringOf meta
          zero = IRConst (valueToIR (zeroValueOf rt))
          isZero = IROp OpEq (IRVar v) zero
          dirac | cumulative = mass (compareValueExpr sr rt zero sample)
                | otherwise  = indicatorP sr (equalityGuard rt zero sample)
          meta' = meta { zeroGuardedProducts = Set.insert cn (zeroGuardedProducts meta) }
      rest <- guardedSubInference meta [notIR isZero] (toIRInference meta' cumulative e sample)
      return (zipResult (IRIf isZero) dirac rest)
-- The CDF of a neural read (task neural-int-read-cdf-returns-pmf). The
-- network's _auto_prob is a point mass, so the cumulative query sums it over
-- the read's enumerated domain, each value weighted by whether it lies at or
-- below the sample ('compareValueExpr'):
--
--   P(X <= x) = sum over v in dom(X) of P(X = v) * [v <= x]
--
-- in the compile's semiring. The point clause below used to answer both
-- queries, returning P(X = x). A read with a continuous leaf has no such sum
-- and is refused; a bare Bool read never gets here (the Boolean CDF split
-- above), nor does a Gaussian-headed one ('gaussianLeaf').
toIRInference meta True e@(Expr TypeInfo {rType=rt, tags=tgs, chainName=cn} (ReadNN name _)) sample =
  case enumerableDomain tgs of
    Just dom | enumerationWithinMaterializationBudget meta tgs -> do
      let sr = semiringOf meta
      v <- mkVariable "nn_cdf_value"
      summandO <- scoped $ do
        pV <- (unP . rProb) <$> toIRInference meta False e (IRVar v)
        return (srTimes sr pV (compareValueExpr sr rt (IRVar v) sample))
      let (outerBinds, body') = hoistInvariantBindings v (closeExpr summandO id)
      setVariables outerBinds
      opaqueMass sr (enumSumNode sr v dom body') const0
    _ -> refuse cn ("cannot compute the cumulative distribution of the neural read '" ++ name
                    ++ "': its domain is not a finite enumeration within the materialization budget")
toIRInference meta _ (Expr _ (ReadNN name symbol)) sample = do
  nnRaw <- mkVariable "nn_raw"
  var <- mkVariable "callNN"
  sym <- toIRGenerate meta symbol
  setVariables [(nnRaw, IRApply (IRVar name) sym)]
  setVariables [(var, IRApply (IRApply (IRVar (name ++ "_auto_prob")) (IRVar nnRaw)) sample)]
  -- Not a leaf: the network's own _auto_prob function already packed a triple.
  return (unpackResult var)
toIRInference meta cumulative (Expr t (Lambda name subExpr)) sample = do
  let newMeta = extendMetaForLambda meta t name
  irTuple <- scoped (toIRInference newMeta cumulative subExpr sample) <&> generateLetInBlock meta
  return (detP (IRLambda name irTuple))
-- Deterministic lambda and bound expression PDF
toIRInference meta False (Expr TypeInfo{rType=rt} (Apply l v)) sample | pType (getTypeInfo l) == Deterministic && pType (getTypeInfo v) == Deterministic = do
  vIR <- toIRGenerate meta v
  lIR <- toIRGenerate meta l -- Dim and BC are irrelevant here
  -- The result is not a tuple if the return value is a closure
  case rt of
    TArrow _ _ -> return (detP (IRApply lIR vIR))
    _ ->
      -- A leaf resolution: a deterministically-known value compared against the
      -- sample, exactly as the 'Constant'/'ThetaI' cases do, so it counts as one
      -- branch like they do ('indicatorP', not 'detP' -- which is reserved for
      -- results that produce no value at all, i.e. closures). See the leaf-anchor
      -- note on the 'Var'-is-a-local-variable case below.
      --
      -- Compared by 'equalityGuard', as every other deterministic leaf is: a
      -- bare 'OpEq' compared a float leaf bit-exactly and read a nested ANY
      -- (@(3.0, (ANY, 2.0))@ against @draw z = (1.0, 2.0) in (3.0, z)@) as a
      -- mismatch. Rare while a @draw@ over a recovered variable kept its
      -- stale random type; common once re-inference types it Deterministic
      -- (task reinfer-body-under-recovered-bindings). Bound once, since the
      -- guard reads the value per field.
      do
        applied <- mkVariable "det_app"
        return (indicatorP (semiringOf meta)
                  (IRLetIn applied (IRApply lIR vIR) (equalityGuard rt (IRVar applied) sample)))
-- Deterministic lambda and bound expression CDF
toIRInference meta True (Expr TypeInfo{rType=rt} (Apply l v)) sample | pType (getTypeInfo l) == Deterministic && pType (getTypeInfo v) == Deterministic = do
  vIR <- toIRGenerate meta v
  lIR <- toIRGenerate meta l -- Dim and BC are irrelevant here
  -- The result is not a tuple if the return value is a closure
  case rt of
    TArrow _ _ -> return (detP (IRApply lIR vIR))
    _ ->
      return (mass (compareValueExpr (semiringOf meta) rt (IRApply lIR vIR) sample))
-- Enumerable conditional lambda applied to a probabilistic discrete argument:
-- enumerate the argument's discrete support and weight each value by its probability,
-- compiling the body via toIREnumerate. The body need not be deterministic given the
-- bound variable -- toIREnumerate recurses into further enumerable applications
-- (nested enumerable `let`s), so this rule no longer requires `pType l == Deterministic`.
-- Gated on the materialization budget (task of-annotation-forces-dense-enumeration):
-- this arm materializes the argument's whole support, and it is the FIRST matching
-- 'Apply' equation, so an `of` annotation alone used to force dense enumeration and
-- make the plan-guided lazy path below unreachable -- a 423x pessimization on an
-- otherwise identical program. The budget that already bounds Tier-0 marginal
-- materialization now bounds this too; over budget, the equation declines and
-- dispatch falls through to the plan-guided arm ('planWitnessApply'), which
-- factorizes over the 'PartitionPlan' slots without ever materializing the support.
-- Under budget nothing changes: every program the suite already routes here still
-- routes here, so this is strictly a refusal to blow up, not a reordering.
-- Since every read is tagged with its resolved annotation, written or not (task
-- of-annotation-and-auto-derived-enumeration-divergence), this order -- dense
-- first, plan above the budget -- holds for every neural read alike.
-- A stack of enumerable draws over a field constructor whose operands fall
-- into independent groups: the product of the groups' own enumerations
-- ('drawStack'), instead of one joint loop over every draw.
toIRInference meta cumulative e@(Expr _ (Apply _ _)) sample
  | Just ds <- drawStack meta e = factoredDrawStack meta cumulative ds sample
toIRInference meta cumulative (Expr TypeInfo {rType=_} (Apply l v)) sample
  | isEnumerableApplication meta l v
  , enumerationWithinMaterializationBudget meta (tags (getTypeInfo v))
  , calleeBodyInScope meta l =
  -- The agreement fusion (task categorical-product-ov-fusion) is tried first
  -- and answers 'Nothing' for everything it does not recognise or will not
  -- take, so the ordinary joint enumeration stays the default path.
  case agreementShape meta l v of
    Just ag -> enumerateAgreement meta cumulative ag sample
    Nothing -> enumerateAppliedLambda meta cumulative l v sample
-- A conditional top-level function applied, through a curried spine, to
-- deterministic leading arguments and a probabilistic enumerable last one:
-- @match c (readAttrs s)@ with @c@ fixed. Marginalise the last argument
-- exactly as the one-argument equation above does ('enumerateCurriedArgument').
-- The leading arguments are read with the enclosing enumerated latents fixed,
-- which is what makes the shared-latent spelling
-- @draw c = readQ q in match c (readAttrs s1) ++ match c (readAttrs s2)@
-- compile per slot inside the loop over @c@ (task
-- shared-enumerated-latent-loses-per-slot-factorization).
toIRInference meta cumulative (Expr ti (Apply l v)) sample
  | Just l' <- curriedEnumerableCallee meta l v
  , enumerationWithinMaterializationBudget meta (tags (getTypeInfo v)) =
  enumerateCurriedArgument meta cumulative (\x -> Expr ti (Apply l' x)) v sample
-- Deterministic curried call spine rooted at a known top-level function: build
-- the WHOLE application (the query sample, plus every source-level argument)
-- as one contiguous 'IRApply' chain and let-bind it exactly once, instead of
-- recursing per 'Apply' node -- which is what the general "Deterministic
-- bound expression" case below does, and which let-binds the callee's partial
-- application (awaiting the remaining curried arguments) *before* applying
-- the rest of the spine to it.
--
-- That per-level split is invisible at the default -O, where the let-inliner
-- collapses the single-use intermediate bindings back into one spine before
-- codegen ever sees it. At -O0 nothing does, so codegen is handed
-- @let c0 = f_prob(sample) in c0(x)@: a *contiguous* 'IRApply' spine is what
-- the scalar backends flatten into one @f_prob(sample, x)@ call site
-- ('IROptimizer.unconditionalAnns' states the same invariant, from the CSE
-- side, for why it refuses to hoist a partial spine), and a spine broken
-- across a let is exactly what that flattening cannot see through. Julia
-- calls a partial application as if it were the fully-applied one-argument
-- function and gets an arity 'MethodError'; Python would raise 'TypeError'
-- for the same reason (task
-- curried-call-spine-needs-optimizer-to-typecheck).
--
-- Guarded to the shapes this can handle soundly: every argument in the spine
-- must be Deterministic (a probabilistic argument needs inversion machinery,
-- handled by the existing per-argument cases below, which this equation
-- leaves untouched since its guard then fails), and the spine's head must be
-- a bare reference to a top-level function -- matching exactly the case the
-- 'Var' equation further down would otherwise have let-bound as the spine's
-- first, innermost partial call.
toIRInference meta cumulative expr@(Expr TypeInfo{rType=rt} (Apply _ _)) sample
  | (Expr _ (Var n), args@(_:_)) <- flattenApplySpine expr
  , all ((== Deterministic) . pType . getTypeInfo) args
  , Just (TArrow _ _, hasInference) <- lookup n (typeEnv meta) = do
      argIRs <- mapM (toIRGenerate meta) args
      name <- if hasInference then calleeInferenceName meta cumulative n else return n
      let base = if hasInference
            then inferenceCall meta cumulative (IRVar name) sample
            else IRApply (IRVar name) sample
      let wholeCall = foldl IRApply base argIRs
      case rt of
        TArrow _ _ -> return (detP wholeCall)
        _ -> do
          retVal <- mkVariable "call"
          setVariables [(retVal, wholeCall)]
          return (unpackResult retVal)
-- A dead binding of a function value: the body never reads it, so it is
-- compiled alone, exactly as the scalar arm below does at its own
-- 'deadBindingBodyCN' check. The arms next would generate the argument (the
-- deterministic one) or the whole callee (the random one): @draw f = snd
-- (Normal, \x -> Uniform) in (\x -> Uniform) c@ -- CalleeNormalize's rewrite
-- of a projected callee, leaving @f@ unread -- generated the discarded Normal,
-- and the probability was refused as generate-backed
-- (fuzz-admission-oracle-bugs item 2).
toIRInference meta cumulative (Expr _ (Apply l v)) sample
  | isTArrowType (rType (getTypeInfo v))
  , Just deadBody <- deadBindingBody meta l =
  toIRInference meta cumulative deadBody sample
-- Deterministic bound expression
toIRInference meta cumulative expr@(Expr TypeInfo{rType=rt} (Apply l v)) sample | pType (getTypeInfo v) == Deterministic = do
  let viaCallee = do
        vIR <- toIRGenerate meta v
        lIR <- (unP . rProb) <$> toIRInference meta cumulative l sample -- Dim and BC are irrelevant here. We need to extract these from the return tuple
        let applied = IRApply lIR vIR
        -- The result is not a tuple if the return value is a closure
        case rt of
          TArrow _ _ -> return (detP applied)
          _ -> do
            retVal <- mkVariable "call"
            setVariables [(retVal, applied)]
            return (unpackResult retVal)
  -- A call whose earlier argument is random, @obs b p@ with @b@ random: the
  -- callee applied to its leading arguments is a closure whose body reads a
  -- parameter bound to a random argument, which the arms compiling @l@ alone
  -- refuse. Where they do, that argument is bound first, in parameter order
  -- ('leadingArgBinding'), as for a random last argument. Tried second, so a
  -- call they answer keeps its emitted code.
  leading <- if cumulative then return Nothing else leadingArgBinding meta expr
  let viaBinding = case leading of
        Nothing -> viaCallee
        Just b -> do
          first <- (Right <$> scoped viaCallee) `catchError` (return . Left)
          case first of
            Right o -> inline o
            Left _ -> applyBinding meta cumulative rt b sample
  -- The call's one random argument, in a leading position and enumerable
  -- (@cont (trans fog) n@), is marginalised over its domain as a random last
  -- argument is ('enumerateCurriedArgument'), where the arms above refuse:
  -- the binding engines none enumerate a finite domain, so which refusal a
  -- call met depended on where its author put the random parameter (task
  -- random-leading-argument-into-recursion-refused). Tried last, so a call
  -- they answer keeps its emitted code; where all refuse, the enumeration's
  -- own refusal is the one reported. Not for the cumulative variant, which
  -- the binding path does not take either: there it would admit integrate
  -- variants that were absent before (corpus observePredicateParameterLambda),
  -- which batched mode cannot tensorize. Both restrictions work around
  -- symptoms and are not design choices. The engine order now depends on the
  -- argument's position, and nested leading calls compile in exponential time
  -- through these retries. Docs-repo tasks
  -- leading-argument-enumeration-as-binding-engine and
  -- nested-leading-random-argument-compile-exponential.
  case leadingEnumerableArgument meta expr of
    Just (mkBody, ai) | not cumulative
                      , enumerationWithinMaterializationBudget meta (tags (getTypeInfo ai)) -> do
      first <- (Right <$> scoped viaBinding) `catchError` (return . Left)
      case first of
        Right o -> inline o
        Left _ -> enumerateCurriedArgument meta False mkBody ai sample
    _ -> viaBinding
-- Probabilistic bound expression
toIRInference meta cumulative (Expr TypeInfo{rType=rt, chainName=_} (Apply l v)) sample | isTArrowType (rType (getTypeInfo v)) && (pType (getTypeInfo v) == Integrate || pType (getTypeInfo v) == PNormal || pType (getTypeInfo v) == PLogNormal) = do
  lIR <- toIRGenerate meta l
  vIR <- (unP . rProb) <$> toIRInference meta cumulative v sample
  -- The result is not a tuple if the return value is a closure, as in the
  -- deterministic arms above: @app g x@ with @g@ random reaches here as
  -- @(app g) x@, and @app g@ is a function still awaiting @x@. Unpacking it
  -- projected @fst@ out of a closure (task
  -- named-hof-random-function-argument-miscompiled); the enclosing
  -- application applies it and unpacks the PResult it then returns.
  case rt of
    TArrow _ _ -> return (detP (IRApply lIR vIR))
    _ -> do
      applied <- mkVariable "call"
      setVariables [(applied, IRApply lIR vIR)]
      return (unpackResult applied)
toIRInference meta cumulative expr@(Expr TypeInfo{rType=rt, chainName=_} (Apply l v)) sample | pType (getTypeInfo v) == Integrate || pType (getTypeInfo v) == PNormal || pType (getTypeInfo v) == PLogNormal = do
  -- This is the probabilistic inference of a known, deterministic lambda with a probabilistic parameter
  -- The inference looks like this: p(l(v) == sample) = p(l^-1(sample) == v)
  -- The inverse can not be created using recursive descend, therefor we use forward chaining for the inverse only
  -- Chain name of the callable
  let lChainName = chainName (getTypeInfo l)

  -- This logic is here to wrap the expression back into lambdas if the lambda we look at returns a lambda
  -- A callee forward chaining cannot resolve to a lambda is a shape this arm
  -- does not support, not a broken invariant: CalleeNormalize reduces the
  -- selections it knows (projections, an @if@, a redex), and anything it does
  -- not reach is refused rather than crashing the compile.
  case findEquivalentExpression (fcData meta) lChainName of
    Just (_, LambdaInfo{}, _) -> return ()
    other -> refuse lChainName ("the callee of this application does not resolve to a lambda the compiler can see"
                                ++ " (it resolved to " ++ show other ++ "); a function value selected some other way"
                                ++ " than by a projection, an if, or a redex is not supported here")
  let binding0 = resolveBinding meta l v

  -- Dead binding: if the bound variable never appears in the body, the body is independent
  -- of the argument. In that case p(result = sample) = p(body = sample).
  -- Scoped to THIS lambda's body: a same-named variable bound elsewhere must not count.
  -- 'deadBindingBodyCN' is the shared predicate; the Bottom-argument arm below asks it
  -- too, so a dead binding compiles the same way whether or not its argument happens
  -- to have a measurable distribution. It returns this very 'lambdaBodyCN' -- both
  -- resolve l's chain name through 'findEquivalentExpression'.
  let deadBinding = isJust (deadBindingBodyCN meta l)
  if deadBinding then
    toIRInference (withBindingLaw meta binding0 (bindVar binding0)) cumulative (bindBody binding0) sample
  else do
   -- A call whose body reads a leading parameter bound to a random argument
   -- binds that argument first ('leadingArgBinding').
   leading <- if isJust (bindScope binding0) then return Nothing else leadingArgBinding meta expr
   case leading of
     Just _ | cumulative -> refuse lChainName ("cannot compute a cumulative distribution through a call of '"
                 ++ fromMaybe "?" (bindTopLevel binding0) ++ "' binding more than one random argument:"
                 ++ " the slots they reach are correlated, and their joint CDF is not a product of per-slot factors")
     _ -> applyBinding meta cumulative rt (fromMaybe binding0 leading) sample

-- Dead binding over an *intractable* argument. The arms above all require the
-- argument's own pType to be one the compiler can measure (Deterministic, or one
-- of the three probabilistic rungs); a `Bottom` argument matches none of them and
-- used to reach the catch-all below. But a dead binding never reads the value, so
-- the argument's tractability is beside the point: p(result = sample) =
-- p(body = sample), exactly the reduction the probabilistic arm makes at its own
-- `deadBinding` check -- and the same predicate ('deadBindingBodyCN') decides it, so
-- the two agree on branch counts as well as on probability. This is what makes
-- `let x = Uniform * Uniform in Uniform` compile: the binding is unmeasurable and
-- unread, and ModalityInfer types the application by the *body*, so the program as
-- a whole is not Bottom and does get a probability function.
toIRInference meta cumulative (Expr TypeInfo{rType=_} (Apply l _)) sample
  | Just bodyExpr <- deadBindingBody meta l =
  toIRInference meta cumulative bodyExpr sample
-- What is left is an application whose argument has no measurable distribution and
-- whose value the body actually reads. There is no probability to compute: the
-- correct answer would be an integral over the argument's law, which is precisely
-- what `Bottom` says is unavailable. Reaching here is normally impossible --
-- a live occurrence of a Bottom-typed binding makes the body, hence the
-- application, Bottom too, and ModalityInfer then emits no probability function
-- at all -- so this is a diagnostic for a modality/codegen disagreement rather
-- than a user-facing refusal.
toIRInference _ cumulative (Expr TypeInfo{rType=rt, chainName=cnApp} (Apply l v)) _ =
  refuse cnApp ("Cannot compile an application in " ++ (if cumulative then "cumulative" else "probability")
    ++ " mode: the argument has pType " ++ show (pType (getTypeInfo v))
    ++ " (no measurable distribution) and the callee (pType "
    ++ show (pType (getTypeInfo l)) ++ ", chain name '" ++ chainName (getTypeInfo l)
    ++ "') reads its value. Result type: " ++ show rt)
-- Generic inference for multi-field constructor InjFs (Cons, TCons, user-ADT
-- constructors). Each field is independently recoverable from the constructed
-- sample via a deconstructing inverse, so we infer each field against its
-- recovered sub-sample and combine: probabilities multiply, dimensions add,
-- branch counts add. The components are independent, hence product (not the
-- additive PlusConstraint) semantics. Fires for >= 1 probabilistic parameter;
-- the all-deterministic case is handled by the generate-and-compare branch below.
toIRInference meta cumulative (Expr TypeInfo{rType=rt} (InjF (Named name) params)) sample
  | isFieldConstructor (adtDecls meta) name && countProbParams params >= 1 = do
  let resolvedName = resolveInjF rt name
  let localAdts = adtDecls meta
  FPair fwd inversions <- instantiate mkVariable localAdts resolvedName
  let inVars = inputVars fwd
  let outV = soleOutputVar fwd
  -- Inline the sample directly into each inverse body (instead of binding it to
  -- outV) so the optimizer can fold deconstructions like head(prepend(s, ANY))
  -- back to s. A let-binding referenced by every field plus the guard would
  -- survive optimization and force materialising the reconstructed container.
  let inlineSample = irMap (\e -> case e of IRVar n | n == outV -> sample; _ -> e)
  -- Fields are compiled LEFT TO RIGHT rather than independently, threading the
  -- disjunction of the impossibility flags established so far, so that a field
  -- whose predecessors have already ruled this construction out is never
  -- evaluated (task recursive-list-prob-missed-cse, second half). The product
  -- below is impossible as soon as any one factor is ('prodP' ORs the flags),
  -- so a later factor's value cannot affect the answer once an earlier one has
  -- set its flag -- but 'prodP' is an arithmetic combination of already-computed
  -- results, so without this the later factor is computed regardless and only
  -- then multiplied into a product known to be impossible.
  --
  -- This matters exactly where a cheap discriminating field precedes an
  -- expensive one, which is the shape of every branching recursive list: an
  -- 'A : rec' / 'B : rec' mixture compiles each arm as (head indicator, tail
  -- recursion), and the head indicator rules its arm out for all but one
  -- symbol. Unpruned, BOTH arms recurse at every level, doubling the work per
  -- element -- measured at exactly 2.0x/element, i.e. 2^n in list length, on
  -- 'rec = if Uniform < 0.5 then [] else (if Uniform < 0.5 then A : rec else
  -- B : rec)'. This is NOT the duplicate-evaluation bug the first half of that
  -- task fixed (that was one call emitted twice); here the two recursive calls
  -- are distinct and each emitted once, just not pruned by a sample that has
  -- already ruled one out.
  --
  -- The guard is threaded through 'guardedSubInference' -- the same mechanism
  -- the applicability test already uses -- so it is baked INTO the bound value
  -- by 'closeResult' rather than applied to the returned 'PResult' afterwards.
  -- That is what makes it prune rather than merely zero: a shared let-in block
  -- is evaluated where it is bound, so a guard layered on top of the result
  -- would come too late to stop the recursion.
  --
  -- 'rImposs' is taken AFTER guarding, so it already carries this field's own
  -- applicability test and prune guard; a field is thus pruned if any
  -- predecessor was impossible for any reason, not only an indicator mismatch.
  -- An all-constant accumulator adds no guard at all, which is what keeps
  -- cumulative mode untouched: its deterministic fields are 'mass'es with no
  -- impossibility flag, so nothing ever accumulates there.
  let pruneGuards fieldType accImposs
        | accImposs == constFalseIR        = []
        | not (dimZeroByType localAdts fieldType) = []
        | otherwise                        = [notIR accImposs]
  (revFieldResults, _) <- foldM
    (\(acc, accImposs) (inV, p) -> do
      let inv = inversionFor resolvedName inV inversions
      let FDecl {body=invBody, applicability=appT, deconstructing=decons} = inv
      -- Deconstructing inverses need the Any-safe inference variant.
      let probF = if decons then toIRInferenceSave else toIRInference
      let appTExpr = inlineSample appT
      -- A field can be a self-recursive probability call -- the tail of a
      -- recursive list, e.g. 'main = if Uniform>p then [] else X:main'
      -- compiles its tail field exactly here -- so this field's own
      -- computation is isolated and re-guarded on its own applicability test
      -- rather than left in the ambient scope (see 'guardedSubInference').
      fieldRes <- guardedSubInference meta
                    (appTExpr : pruneGuards (rType (getTypeInfo p)) accImposs)
                    (probF meta cumulative p (inlineSample invBody))
      -- Bind the accumulator: an inline field's flag already contains
      -- 'accImposs' (through its prune guard), so the unbound OR would hold
      -- it twice and N fields would copy the first flag 2^N times. Binding
      -- eagerly is safe -- each flag carries its own applicability test, and
      -- the product evaluates every field's flag anyway.
      accV <- case orIR accImposs (rImposs fieldRes) of
        c@(IRConst _) -> return c
        v@(IRVar _)   -> return v
        e             -> do
          accName <- mkVariable "acc_imposs"
          setVariables [(accName, e)]
          return (IRVar accName)
      return ((fieldRes, appTExpr) : acc, accV))
    ([], constFalseIR) (zip inVars params)
  let fieldResults = reverse revFieldResults
  -- The fields are independent, so the whole construction is their product.
  let combined = foldl1 (prodP (semiringOf meta)) (map fst fieldResults)
  -- Guard the result by the conjunction of all field applicability tests (e.g.
  -- the non-empty-list test carried by the Cons inverses).
  let guardCond = foldr1 (IROp OpAnd) (map snd fieldResults)
  return (guardP (semiringOf meta) [guardCond] combined)
toIRInference meta cumulative (Expr ti (InjF (Named name) params)) sample | isHigherOrder (adtDecls meta) name = do
  let localAdts = adtDecls meta
  let resolvedName = resolveInjF (rType ti) name
  -- FPair of the InjF with unique names
  fPair <- instantiate mkVariable localAdts resolvedName
  -- Unary InjF has a single inversion
  inv <- case fPair of
        FPair _ [i] -> return i
        FPair _ is -> refuse (chainName ti) ("Higher-order InjF '" ++ resolvedName ++ "' must declare exactly one inversion, but declares " ++ show (length is))
  let FDecl {inputVars=inVars, body=invExpr, applicability=appTest, deconstructing=decons, derivatives=derivs} = inv
  --Handle the function being in different positions of the signature
  let aPoss = [0 .. (length params - 1)] \\ getFunctionParamIdx localAdts name
  aPos <- case aPoss of
        [n] -> return n
        x -> refuse (chainName ti) ("Higher-order InjF '" ++ resolvedName ++ "' expects exactly one non-function parameter, but got " ++ show (length x))
  let a = params !! aPos
  let aVar = inVars !! aPos
  let fs = map (params !!) (getFunctionParamIdx localAdts name)
  let fVars = map (inVars !!) (getFunctionParamIdx localAdts name)
  let invDerivExpr = inverseDerivative resolvedName aVar derivs
  -- Set sample value to the variable name in the InjF
  setVariables [(aVar, sample)]
  -- Use the save probabilistic inference in case the InjF decustructs types (for Any checks)
  let probF = if decons then toIRInferenceSave else toIRInference
  -- Create all inverses of the ho functions and save them on the variable stack
  -- Then create a substitution that substitutes f^-1 to f_prob. All substitutions are then composed in the fold
  renVar <- foldM (\sub tup -> createHOInverse meta tup <&> (.) sub) id (zip fVars fs)
  -- When deconstructing an Either and sample contains a nested VAny (e.g. Left ANY),
  -- arithmetic in invExpr would crash before isAny can fire. Replace invExpr with a
  -- safe alternative (Left VAny / Right VAny) that lets OpEq handle the comparison.
  let renamedInvExpr = renVar invExpr
  let finalInvExpr = case (decons, rType (getTypeInfo a)) of
        (True, TEither _ _) ->
          let deepCheck = mkDeepAnyCheck (TEither undefined undefined) sample
          in IRIf deepCheck (mkSafeInvExpr sample) renamedInvExpr
        _ -> renamedInvExpr
  -- Isolated and re-guarded on appTest (see 'guardedSubInference') so a
  -- shared let-in block from inside 'a's own compilation -- e.g. a
  -- self-recursive probability call -- cannot escape into the ambient
  -- scope ahead of the applicability test 'guardP' applies below.
  -- Unpruned when the cumulative CoV below may flip it through a complement.
  let metaOp = covOperandMeta cumulative invDerivExpr meta
  paramRes <- guardedSubInference metaOp [appTest] (probF metaOp cumulative a finalInvExpr)
  -- Add a test whether the inversion is applicable. Scale the result according to the CoV formula
  return (substResult renVar (guardP (semiringOf meta) [appTest] (scaleCoV (semiringOf meta) cumulative invDerivExpr paramRes)))
-- A function value computed by an InjF with no probabilistic operand --
-- @head ((\v3 -> [\v4 -> Uniform]) 1.0)@, @left (\r1 -> ..)@ -- would be
-- answered by the two leaf equations below, which generate the value and
-- compare it against the sample. A function is not a value a sample can be
-- compared with: the CDF has no order to integrate along (it reached
-- 'compareValueExpr''s internal-invariant 'error'), and an arrow-typed result
-- is consumed as a probability CLOSURE (the arrow-lifted @if@ mixture, the
-- arrow-typed probabilistic-argument 'Apply' arm), which an equality indicator
-- is not -- and one whose body draws trips the central generate-backed guard,
-- refusing the whole program, generate included. Refused here instead, as an
-- absent variant (task function-value-compared-in-probability-mode).
toIRInference _ _ (Expr TypeInfo {rType=rt, chainName=cn} (InjF (Named name) params)) _
  | containsArrow rt, countProbParams params == 0, allParamsMeasurable params =
  refuse cn ("'" ++ name ++ "' here yields a value containing a function (" ++ show rt ++ "), selected some"
             ++ " other way than by a lambda, an if, or a call the compiler can see through; a function value"
             ++ " is not compared against a query sample, so no probability or cumulative closure can be built for it")
toIRInference meta False e@(Expr TypeInfo {tags=_, rType=rt} (InjF (Named _) params)) sample
  | countProbParams params == 0 && allParamsMeasurable params = do
  -- There is no probabilistic parameter
  -- Check whether the value of the function is equal to the sample
  expr <- toIRGenerate meta e
  -- Leaf resolution, one branch -- see the leaf-anchor note on the
  -- 'Var'-is-a-local-variable case below.
  return (indicatorP (semiringOf meta) (equalityGuard rt expr sample))
toIRInference meta True e@(Expr TypeInfo {tags=_, rType=rt} (InjF (Named _) params)) sample
  | countProbParams params == 0 && allParamsMeasurable params = do
  -- There is no probabilistic parameter
  -- Check whether the value of the function is less than the sample
  expr <- toIRGenerate meta e
  return (mass (compareValueExpr (semiringOf meta) rt expr sample))
-- Exactly one probabilistic operand, as 'theProbIndex' presumes: a
-- comparison of two random operands, or of a deterministic one against an
-- unmeasurable (Bottom) one -- @False == (Uniform > Uniform)@ -- is left to
-- the arms below, and was an uncaught 'error' here (task
-- single-prob-param-injf-with-no-probabilistic-operand).
toIRInference meta cumulative (Expr TypeInfo {tags=_, chainName=cnAE} (InjF (Named name) params)) sample
  | hasAnyExcept (adtDecls meta) name
  , countProbParams params == 1 = do
  -- FPair of the InjF with unique names
  FPair fwd inversions <- instantiate mkVariable (adtDecls meta) name
  let inVars = inputVars fwd
  let v1 = soleOutputVar fwd
  -- Index of the deterministic and the probabilistic parameter (Left -> 0, Right -> 1)
  let probIdx = theProbIndex name params
  let detIdxs = [0..length params - 1] \\ [probIdx]
  -- Find the inversion with all deterministic input parameters
  let invDecl = inversionFor name (inVars !! probIdx) inversions
  let FDecl {inputVars=invVars, body=invExpr, applicability=appTest, deconstructing=decons, derivatives=invDerivs} = invDecl
  -- All deterministic variable names
  let detVars = filter (v1 /=) invVars
  let detEs = map (params !!) detIdxs

  (v1', invPosExpr, invNegExpr) <- case invExpr of
        IRIf (IRVar v) pos neg -> return (v, pos, neg)
        _ -> refuse cnAE ("Form of InjF is not supported, its inverse must be an if on the sample: " ++ name)
  when (v1 /= v1') $ refuse cnAE ("Form of InjF is not supported, sample has to be the condition: " ++ name)
  (isPosAny, nonAnyExpr, exceptExpr) <-
        case (invPosExpr, invNegExpr) of
          (IRConst (VAnyExcept [expt]), non) -> return (True, non, expt)
          (non, IRConst (VAnyExcept [expt])) -> return (False, non, expt)
          _ -> refuse cnAE ("AnyExcept in InjF must be the first expression inside the if: " ++ name)

  -- Find the relevant derivative of the inversion
  let invDeriv = inverseDerivative name v1 invDerivs
  -- Generate the probabilistic sub expressions
  mapM_ (\(eVar, e) -> toIRGenerate meta e >>= \x -> setVariables [(eVar, x)]) (zip detVars detEs)
  setVariables [(v1, sample)]
  -- Use the save probabilistic inference in case the InjF decustructs types (for Any checks)
  let probF = if decons then toIRInferenceSave else toIRInference
  -- Get the probabilistic inference expression of the non-deterministic
  -- subexpression. Both 'nonAnyRes' and 'exceptRes' are compiled here
  -- unconditionally and only later selected between at runtime by
  -- 'ifSample'/'zipResult' below -- so, mirroring that selection exactly,
  -- each is isolated and re-guarded on the condition under which it is the
  -- one actually read (see 'guardedSubInference'): a shared let-in block
  -- from inside either's own compilation (e.g. a deconstructing inverse
  -- crashing on the untaken arm, or a self-recursive call) must not run
  -- when that arm is not selected.
  let subResGuard = if isPosAny then IRVar v1 else notIR (IRVar v1)
  let nonAnyGuard = notIR subResGuard
  -- The subtraction's operands are compiled 'unpruned' (a pruned excepted
  -- mass inflates the difference); the plain arm only needs that when the
  -- cumulative CoV below may flip it through a complement.
  let metaNon = covOperandMeta cumulative invDeriv meta
  let metaSub = unpruned meta
  nonAnyRes <- guardedSubInference metaNon [nonAnyGuard] (probF metaNon cumulative (params !! probIdx) nonAnyExpr)
  anyRes    <- anyMarginal metaSub cumulative (params !! probIdx)
  exceptRes <- guardedSubInference metaSub [subResGuard] (probF metaSub cumulative (params !! probIdx) exceptExpr)
  let ifSample a na = if isPosAny then IRIf (IRVar v1) a na else IRIf (IRVar v1) na a
  -- The ANY arm is the marginal minus the excepted value's mass; its branch count
  -- is the excepted value's, not a sum (this is a select between the two arms).
  subRes <- mixSubP (semiringOf meta) (rBranches exceptRes) anyRes exceptRes
  let ifRes = zipResult ifSample subRes nonAnyRes
  -- Add a test whether the inversion is applicable. Scale the result according to the CoV formula if dim > 0
  return (guardP (semiringOf meta) [appTest] (scaleCoV (semiringOf meta) cumulative invDeriv ifRes))
-- Single-operand enumeration for forward-only binary InjFs (and/or) when exactly
-- one operand is deterministic and the other is a single tractable random Bool
-- (Integrate/PNormal/PLogNormal). Forward-only ops (see 'isForwardOnly') declare
-- no inversions, so the generic single-inversion clause below has nothing to
-- invert and crashes with "Non-exhaustive patterns in [invDecl]" on exactly this
-- shape (found by TestFuzz's typed generator, e.g. @(Uniform < 0.4) and True@).
-- Mirrors the two-operand enumerate-both case further down: the deterministic
-- side doesn't depend on the enum variable, so it's evaluated once outside the
-- loop; the random side's own (already-tractable) enum is then looped, keeping
-- cells where forward(l,r) == sample.
toIRInference meta False (Expr TypeInfo {rType=rt} (InjF (Named name) [left, right])) sample
  | isForwardOnly (adtDecls meta) (resolveInjF rt name)
    && (pType (getTypeInfo left) == Deterministic || pType (getTypeInfo right) == Deterministic)
    && countProbParams [left, right] == 1
    && isEnumerable (tags (getTypeInfo (if pType (getTypeInfo left) == Deterministic then right else left))) = do
  let resolvedName = resolveInjF rt name
  let leftDet = pType (getTypeInfo left) == Deterministic
  let (detExprSrc, randExprSrc) = if leftDet then (left, right) else (right, left)
  let enumList = head [x | DiscreteValues x <- tags (getTypeInfo randExprSrc)]
  fPair <- instantiate mkVariable (adtDecls meta) resolvedName
  let FPair fwd _ = fPair
  let (v1, v2) = binaryInputVars resolvedName fwd
  let f = body fwd
  let (detVar, randVar) = if leftDet then (v1, v2) else (v2, v1)
  detIR <- toIRGenerate meta detExprSrc
  setVariables [(detVar, detIR)]
  let sr = semiringOf meta
  mTblRand <- materializeOperandTable meta randExprSrc
  returnO <- scoped $ do
    pRand <- operandProb meta mTblRand randExprSrc (IRVar randVar)
    return (IRIf (IROp OpEq f sample) pRand (srZero sr))
  let (outerBinds, body') = hoistInvariantBindings randVar (closeExpr returnO id)
  setVariables outerBinds
  opaqueMass sr (enumSumNode sr randVar enumList body') const0
-- Cumulative (cdf) counterpart of the single-operand enumeration case above.
toIRInference meta True (Expr TypeInfo {rType=rt} (InjF (Named name) [left, right])) sample
  | isForwardOnly (adtDecls meta) (resolveInjF rt name)
    && (pType (getTypeInfo left) == Deterministic || pType (getTypeInfo right) == Deterministic)
    && countProbParams [left, right] == 1
    && isEnumerable (tags (getTypeInfo (if pType (getTypeInfo left) == Deterministic then right else left))) = do
  let resolvedName = resolveInjF rt name
  let leftDet = pType (getTypeInfo left) == Deterministic
  let (detExprSrc, randExprSrc) = if leftDet then (left, right) else (right, left)
  let enumList = head [x | DiscreteValues x <- tags (getTypeInfo randExprSrc)]
  fPair <- instantiate mkVariable (adtDecls meta) resolvedName
  let FPair fwd _ = fPair
  let (v1, v2) = binaryInputVars resolvedName fwd
  let f = body fwd
  let (detVar, randVar) = if leftDet then (v1, v2) else (v2, v1)
  detIR <- toIRGenerate meta detExprSrc
  setVariables [(detVar, detIR)]
  let sr = semiringOf meta
  mTblRand <- materializeOperandTable meta randExprSrc
  returnO <- scoped $ do
    pRand <- operandProb meta mTblRand randExprSrc (IRVar randVar)
    return (IRIf (IROp OpLessThan sample f) (srZero sr) pRand)
  let (outerBinds, body') = hoistInvariantBindings randVar (closeExpr returnO id)
  setVariables outerBinds
  opaqueMass sr (enumSumNode sr randVar enumList body') const0
-- A Boolean connective with one deterministic operand: @d || b@ is True where
-- @d@ holds and @b@ elsewhere, and @d && b@ dually. The connective has no
-- inverse (the arm below would need one), and before this a random operand
-- without an enumerable tag had no rule at all (fuzz-let-witness-bugs item 4,
-- @False || isLeft (left Uniform)@).
toIRInference meta cumulative (Expr _ (InjF (Named name) [a, b])) sample
  | name `elem` ["and", "or"]
  , countProbParams [a, b] == 1 && allParamsMeasurable [a, b] = do
  let sr = semiringOf meta
  let (detE, randE) = if pType (getTypeInfo a) == Deterministic then (a, b) else (b, a)
  d <- toIRGenerate meta detE
  r <- toIRInference meta cumulative randE sample
  let absorbing = name == "or"
  let absorbed = if cumulative
        then mass (compareValueExpr sr TBool (IRConst (VBool absorbing)) sample)
        else indicatorP sr (equalityGuard TBool (IRConst (VBool absorbing)) sample)
  -- The deterministic operand selects every field, so it is bound once rather
  -- than copied into each ('zipResult'); a literal stays inline and folds.
  dv <- case d of
    IRConst _ -> return d
    IRVar _   -> return d
    _ -> do
      v <- mkVariable "and_or_det"
      setVariables [(v, d)]
      return (IRVar v)
  let decides = if absorbing then dv else IRUnaryOp OpNot dv
  return (zipResult (IRIf decides) absorbed r)
--
-- Not for a forward-only InjF (@and@/@or@): it has no inverse to solve for the
-- probabilistic operand, and asking 'inversionFor' for one was an uncaught
-- error (fuzz-let-witness-bugs item 4, @False || isLeft (left Uniform)@).
toIRInference meta cumulative (Expr TypeInfo {tags=_, rType=rt} (InjF (Named name) params)) sample
  | countProbParams params == 1 && allParamsMeasurable params
  , not (isForwardOnly (adtDecls meta) (resolveInjF rt name)) = do
  let resolvedName = resolveInjF rt name
  -- FPair of the InjF with unique names
  FPair fwd inversions <- instantiate mkVariable (adtDecls meta) resolvedName
  let inVars = inputVars fwd
  let v1 = soleOutputVar fwd
  -- Index of the deterministic and the probabilistic parameter (Left -> 0, Right -> 1)
  let probIdx = theProbIndex name params
  let detIdxs = [0..length params - 1] \\ [probIdx]
  -- Find the inversion with all deterministic input parameters
  let invDecl = inversionFor name (inVars !! probIdx) inversions
  let FDecl {inputVars=invVars, deconstructing=decons, derivatives=invDerivs} = invDecl
  -- All deterministic variable names
  let detVars = filter (v1 /=) invVars
  let detEs = map (params !!) detIdxs

  -- Find the relevant derivative of the inversion
  let invDeriv = inverseDerivative name v1 invDerivs
  -- The bound to invert through, rounded for a cumulative integer quotient
  -- ('modeInverse').
  let (invExpr, appTest) = modeInverse cumulative invDecl invDeriv
  -- Generate the probabilistic sub expressions
  mapM_ (\(eVar, e) -> toIRGenerate meta e >>= \x -> setVariables [(eVar, x)]) (zip detVars detEs)
  setVariables [(v1, sample)]
  -- Use the save probabilistic inference in case the InjF decustructs types (for Any checks)
  let probF = if decons then toIRInferenceSave else toIRInference
  -- Get the probabilistic inference expression of the non-deterministic
  -- subexpression, isolated and re-guarded on appTest (see
  -- 'guardedSubInference') so a shared let-in block cannot escape the
  -- applicability test 'guardP' applies below.
  -- Unpruned when the cumulative CoV below may flip it through a complement.
  let metaOp = covOperandMeta cumulative invDeriv meta
  let operandAt c = guardedSubInference metaOp [appTest] (probF metaOp c (params !! probIdx) invExpr)
  paramRes <- operandAt cumulative
  -- Scale the result according to the CoV formula (the point mass at the
  -- bound joins a decreasing CDF flip), then test whether the inversion is
  -- applicable.
  scaled <- pointInverseCoV meta cumulative invDeriv paramRes (operandAt False)
  return (guardP (semiringOf meta) [appTest] scaled)
-- Enumerate-both discrete path for forward-only binary InjFs (and/or). No point
-- inverse exists, so loop the |L|x|R| grid and keep cells where forward(l,r) == sample,
-- accumulating pLeft(l) * pRight(r). Mirrors the cumulative double-enum path below.
--
-- Also for @==@ of two random enumerable operands (@camNN img == depthNN
-- depth@): its inverse on the False polarity is the 'VAnyExcept' set, which
-- the invertible grid below would hand to 'IRIsPossible' and the text
-- backends cannot render, so it is compared forward here instead. Before the
-- 'hasAnyExcept' arm above required one probabilistic operand, this shape died
-- there ("More than one probabilistic argument", task
-- bare-equality-of-two-neural-reads-crashes, whose O(V) agreement fusion this
-- O(V^2) grid is not).
toIRInference meta False (Expr TypeInfo {rType=rt} (InjF (Named name) [left, right])) sample
  | (isForwardOnly (adtDecls meta) (resolveInjF rt name) || hasAnyExcept (adtDecls meta) name)
    && isEnumerable (tags (getTypeInfo left)) && isEnumerable (tags (getTypeInfo right))
    && pType (getTypeInfo left) /= Deterministic && pType (getTypeInfo right) /= Deterministic = do
  let resolvedName = resolveInjF rt name
  let enumListL = head [x | DiscreteValues x <- tags (getTypeInfo left)]
  let enumListR = head [x | DiscreteValues x <- tags (getTypeInfo right)]
  fPair <- instantiate mkVariable (adtDecls meta) resolvedName
  let FPair fwd _ = fPair
  let (v1, v2) = binaryInputVars resolvedName fwd
  let f = body fwd
  let sr = semiringOf meta
  mTblL <- materializeOperandTable meta left
  mTblR <- materializeOperandTable meta right
  returnO <- scoped $ do
    pLeft <- operandProb meta mTblL left (IRVar v1)
    pRight <- operandProb meta mTblR right (IRVar v2)
    return (IRIf (IROp OpEq f sample) (srTimes sr pLeft pRight) (srZero sr))
  let (v2InvBinds, v2Body) = hoistInvariantBindings v2 (closeExpr returnO id)
  let innerSum = buildLetIns v2InvBinds (enumSumNode sr v2 enumListR v2Body)
  let (outerBinds, v1Body) = hoistInvariantBindings v1 innerSum
  setVariables outerBinds
  opaqueMass sr (enumSumNode sr v1 enumListL v1Body) const0
toIRInference meta False (Expr TypeInfo {rType=rt} (InjF (Named name) [left, right])) sample
  | isEnumerable (tags (getTypeInfo left)) && isEnumerable (tags (getTypeInfo right))
    && pType (getTypeInfo left) /= Deterministic && pType (getTypeInfo right) /= Deterministic = do
  let resolvedName = resolveInjF rt name
  -- Get all possible values for subexpressions
  let extrasLeft = tags $ getTypeInfo left
  let extrasRight = tags $ getTypeInfo right
  let enumListL = head [x | DiscreteValues x <- extrasLeft]
  let enumListR = head [x | DiscreteValues x <- extrasRight]
  -- mult/multI's own absorbing element, in this node's type -- see the
  -- zero-atom mix below.
  let zeroValL = zeroValueOf rt

  fPair <- instantiate mkVariable (adtDecls meta) resolvedName -- FPair of the InjF with unique names
  let FPair fwd inversions = fPair
  let (_, v3) = binaryInputVars resolvedName fwd
  -- We get the inversion to the right side
  let invDecl = inversionFor resolvedName v3 inversions
  let (x2, x3) = binaryInputVars resolvedName invDecl
  let invExpr = body invDecl
  let appTest = applicability invDecl

  -- We now compute
  -- for each e in leftEnum:
  --   sum += if invExpr(e, sample) in rightEnum then pLeft(e) * pRight(sample - e) else 0
  -- For that we name e like the lhs of
  -- We need to unfold the monad stack, because the EnumSum Works like a lambda expression and has a local scope
  let sr = semiringOf meta
  -- Materialized operand marginals, when the operand is itself a nested
  -- enumerable chain: built here, in the enclosing scope, so their cells are
  -- computed once instead of once per iteration of the enumeration below.
  mTblL <- materializeOperandTable meta left
  mTblR <- materializeOperandTable meta right
  irTuple <- scoped (do
    -- the subexpr in the loop must compute p(enumVar| left) * p(inverse | right)
    setVariables [(x3, sample)]
    -- The inversion's own applicability (task mult-enumerable-zero-divisor-crash):
    -- 'invExpr' (e.g. mult's c/e) is undefined at some enumerated values (e.g.
    -- e=0), and it sits as an argument to 'IRIsPossible', so it must be
    -- evaluated before any membership test can run. Gating via 'IRIf' rather
    -- than 'OpAnd' matters here: both operands of an IR boolean op are
    -- evaluated, so an 'OpAnd' would still divide by zero.
    let possibleExpr = IRIf appTest (IRIsPossible (multiValueToIR enumListR) invExpr) (IRConst (VBool False))
    -- Without topK, pLeft is read once, inside the 'possible' arm below, and the
    -- optimizer's let-inlining moves its bindings there: a cell whose inverted
    -- value lies outside the right-hand domain never descends into @left@.
    -- Under topK the cutoff test reads pLeft a second time, so its bindings
    -- stayed in front of the guard and every cell descended into @left@
    -- whether or not it was possible. On a left-nested chain that eager
    -- descent compounds per level into a product of the domain sizes, where
    -- the guarded one only walks the possible splits (task
    -- topk-compiled-scene-count-query-exponential-in-slots: p(0) on a 7-slot
    -- scene count took 34 s against 0.1 s topK-off). So under topK pLeft is
    -- bound once, behind 'possible', and reads as zero elsewhere -- a value
    -- nothing consumes there, since the cutoff test is conjoined with
    -- 'possible'. Its pure loop-invariant bindings (a network call) are
    -- released into the writer first, as pRight's are below, so hoisting
    -- still lifts them out of the loop.
    (pLeft, leftNames, possible) <- case topKThreshold (compilerConfig meta) of
      Nothing -> do
        oL <- scoped (operandProb meta mTblL left (IRVar x2))
        pL <- inline oL
        return (pL, openNames oL, possibleExpr)
      Just _ -> do
        oL <- scoped (operandProb meta mTblL left (IRVar x2))
        let (lFree, lGuarded) = splitOpen (splitHoistable [x2, x3]) oL
        inline lFree
        possibleV <- mkVariable "possible"
        pLeftV <- mkVariable "pLeft"
        setVariables [ (possibleV, possibleExpr)
                     , (pLeftV, IRIf (IRVar possibleV) (closeExpr lGuarded id) (srZero sr)) ]
        return (IRVar pLeftV, openNames lGuarded ++ [possibleV, pLeftV], IRVar possibleV)
    -- pRight is computed in a nested writer so its bindings can be guarded by the topK check,
    -- avoiding the inner right-side inference work whenever acc_prob * pLeft is already below cutoff.
    -- The right-hand key is the INVERTED value, an expression rather than an
    -- enumeration variable, so a table read has to bind it first: the lookup
    -- reads its key once per arm.
    pRightO <- scoped $ case mTblR of
          Just tbl -> do
            keyName <- mkVariable "mat_key"
            setVariables [(keyName, invExpr)]
            return (mass (lookupMarginal meta tbl (IRVar keyName)))
          Nothing -> toIRInference meta False right invExpr
    -- The guard below keeps pRight's per-cell work out of cells that fail it,
    -- but it also used to trap pRight's loop-invariant bindings -- a neural
    -- operand's raw network call, @nn_raw = n(b)@ -- inside the loop body,
    -- where 'hoistInvariantBindings' below never sees them. pLeft's matching
    -- call is in this writer and so was hoisted: @n(a) ++ n(b)@ ran the
    -- network once for @a@ and once per enumerated cell for @b@ (task
    -- plusi-second-operand-oracle-not-hoisted: 1 vs 1900 on the two-digit
    -- MNIST sum). Pure bindings that read no loop variable and nothing bound
    -- per iteration are released into this writer instead, so they are
    -- hoisted exactly like pLeft's; everything else stays guarded.
    let (rFree, rGuarded) = splitOpen (splitHoistable (x2 : x3 : leftNames)) pRightO
    inline rFree
    -- accProb * pLeft is a semiring product (srTimes): under logSpace both
    -- operands are log-probabilities, so a hardcoded OpMult here silently
    -- pruned every branch (task topk-logspace-unsound). The comparison against
    -- the cutoff stays OpGreaterThan either way -- log is monotone, and the
    -- runtime cutoff parameter is passed in the matching space.
    let cutoffOk = case topKThreshold (compilerConfig meta) of
          Nothing -> possible
          Just _  -> IROp OpAnd possible
                       (IROp OpGreaterThan
                          (srTimes sr (accProb meta) pLeft)
                          (IRVar topKCutoffParamName))
    let returnExpr   = IRIf cutoffOk (closeExpr rGuarded (srTimes sr pLeft . unP . rProb)) (srZero sr)
    let branchesExpr = IRIf cutoffOk (IRConst (VFloat 1)) (IRConst (VFloat 0))
    return (mkPResult (sealP returnExpr) dim0 branchesExpr (notIR cutoffOk))
    ) <&> generateLetInBlock meta
  uniquePrefix <- mkVariable ""
  let applyUnique = irMap (uniqueify [x2, x3] uniquePrefix)
  let (outerBinds, innerTuple) = hoistInvariantBindings x2 irTuple
  let renameHoisted (n, v) = (if n `elem` [x2, x3] then uniquePrefix ++ n else n, applyUnique v)
  setVariables (map renameHoisted outerBinds)
  summed <- enumSumP (semiringOf meta) (countBranches (compilerConfig meta)) applyUnique x2 enumListL innerTuple
  -- mult(0, y) = 0 for every y: the applicability guard above correctly drops
  -- that enumerated cell (a=0 is not point-invertible -- its fiber is the
  -- whole right-hand domain, not a point), but dropping it silently
  -- under-reports p(sample=0) by exactly P(a=0) (task
  -- mult-inverse-unguarded-zero-division: "the marginal should be trivially
  -- 1" for that cell). Mixed back in the same way an explicit
  -- `if coinflip then ... else 0` mixture already is: as its own alternative,
  -- picked by 'mixP' (lower dim / possibility wins) rather than folded into
  -- the enumerated sum, which assumes every term is a point-invertible
  -- density/mass of the same shape.
  if resolvedName `elem` ["mult", "multI"] && zeroValL `elem` multiValueToValueList enumListL
    then do
      pLeftZero <- operandProb meta mTblL left (IRConst (valueToIR zeroValL))
      let zeroAtom = prodP sr (mass pLeftZero) (indicatorP sr (equalityGuard rt sample (IRConst (valueToIR zeroValL))))
      mixP sr (IROp OpPlus (rBranches summed) (rBranches zeroAtom)) zeroAtom summed
    else return summed
-- For the cumulative case we cant get around two enum sums
toIRInference meta True (Expr TypeInfo {rType=rt} (InjF (Named name) [left, right])) sample
  | isEnumerable (tags (getTypeInfo left)) && isEnumerable (tags (getTypeInfo right))
    && pType (getTypeInfo left) /= Deterministic && pType (getTypeInfo right) /= Deterministic = do
  let resolvedName = resolveInjF rt name
  -- Get all possible values for subexpressions
  let extrasLeft = tags $ getTypeInfo left
  let extrasRight = tags $ getTypeInfo right
  let enumListL = head [x | DiscreteValues x <- extrasLeft]
  let enumListR = head [x | DiscreteValues x <- extrasRight]

  fPair <- instantiate mkVariable (adtDecls meta) resolvedName -- FPair of the InjF with unique names
  let FPair fwd _ = fPair
  let (v1, v2) = binaryInputVars resolvedName fwd
  let f = body fwd
  let sr = semiringOf meta
  -- Compute the loop body in a nested writer so its bindings can be captured rather
  -- than leaking to the enclosing function scope: those bindings reference the enum
  -- variables v1/v2 (the coin_prob calls) and must be scoped *inside* the matching
  -- enumSum, not above it.
  mTblL <- materializeOperandTable meta left
  mTblR <- materializeOperandTable meta right
  returnO <- scoped $ do
    pLeft <- operandProb meta mTblL left (IRVar v1)
    pRight <- operandProb meta mTblR right (IRVar v2)
    return (IRIf (IROp OpLessThan sample f) (srZero sr) (srTimes sr pLeft pRight))
  -- Place each binding at the outermost scope where it remains well-formed: fully
  -- invariant bindings are hoisted to the function top level, bindings depending only
  -- on v1 sit between the two enumSums, and bindings depending on v2 stay innermost.
  let (v2InvBinds, v2Body) = hoistInvariantBindings v2 (closeExpr returnO id)
  let innerSum = buildLetIns v2InvBinds (enumSumNode sr v2 enumListR v2Body)
  let (outerBinds, v1Body) = hoistInvariantBindings v1 innerSum
  setVariables outerBinds
  opaqueMass sr (enumSumNode sr v1 enumListL v1Body) const0
toIRInference meta cumulative (Expr TypeInfo {rType=rt} (Var n)) sample = do
  -- Variable might be a function
  case lookup n (typeEnv meta) of
    -- Var is a function
    Just(TArrow _ _, hasInference) -> do
      var <- mkVariable "call"
      name <- if hasInference then calleeInferenceName meta cumulative n else return n
      let callExpr = if hasInference
            then inferenceCall meta cumulative (IRVar name) sample
            else IRApply (IRVar name) sample
      setVariables [(var, callExpr)]
      -- The return value is still a function. No need to do dim and branch counting here
      return (detP (IRVar var))
    -- Var is a top level declaration (an therefor has a _prob function)
    Just (_, True) -> do
      var <- mkVariable "call"
      calleeName <- calleeInferenceName meta cumulative n
      let callExpr = inferenceCall meta cumulative (IRVar calleeName) sample
      setVariables [(var, callExpr)]
      return (unpackResult var)
    -- Var is a local variable
    -- A bound parameter used directly as a return value is a LEAF resolution:
    -- it compares a deterministically-known value against the sample and stops,
    -- the identical operation the 'Constant'/'ThetaI' cases perform. It
    -- therefore counts as one branch like they do -- 'mass'/'indicatorP', not
    -- 'detP'. The branch-count anchor is "every terminal leaf counts 1,
    -- deterministic or random", so which AST constructor happens to carry the
    -- same value into the same comparison must not change the count (task
    -- bc-recursive-prob-divergence; pinned by prop_BCLeafSpellingIndependence).
    -- 'detP' -- zero branches -- stays for results that resolve to no value at
    -- all: closures, lambdas, the TArrow arms above.
    Just (_, False) ->
      if cumulative then
        return (mass (compareValueExpr (semiringOf meta) rt (IRVar n) sample))
      else
        return (indicatorP (semiringOf meta) (equalityGuard rt (IRVar n) sample))
    -- Invariant, not a refusal (task static-refusals-become-absent-variants): every bound name is in the type env (a miss is filed: fuzz-admission-oracle-bugs item 7).
    Nothing -> error ("Could not find name in TypeEnv: " ++ n)
-- Mixed enumerate-and-shift/scale convolution: exactly ONE operand is a
-- finite-discrete enumerable (a `DiscreteValues`-tagged mixture of point
-- masses), the other is a continuous scalar with a density. The marginal
--
--   f_Z(z) = sum_e p_X(e) * f_Y(g^-1_y(e, z)) * |d g^-1_y / dz|
--
-- is exactly what 'marginalize's `keepD` guard promises for this shape (a
-- finite mixture convolved with a Normal/LogNormal has a closed-form density),
-- and until task marginalize-keepd-overclaims-density-for-generic-plus-mult
-- nothing here built it: the node typed 'Integrate', matched no equation, and
-- fell through to the catch-all `error` below.
--
-- It is the composition of the two clauses either side of it: the
-- both-enumerable path's `enumSumP` loop over the finite operand's support,
-- with the generic single-inversion path's body (invert to the continuous
-- operand, evaluate its density there, apply the change-of-variables Jacobian)
-- as the loop body. The `IRIsPossible` membership test the both-enumerable
-- path applies to the inverted value is absent here on purpose: the other
-- operand is continuous, so every inverted point is in its support.
--
-- The result's `dim` cannot come through 'enumSumP', which packs only
-- (prob, branches) and hardcodes dim 0 for the discrete mass it normally
-- builds. It is supplied here instead, and it is a static property rather
-- than a per-iteration one: the enumerated side contributes dim 0, the
-- change of variables is dimension-preserving, so the node's dim is the
-- continuous operand's. In probability mode that is dim 1, ANY-guarded on
-- this node's own sample; in cumulative mode a CDF value is a mass, so it is
-- dim 0 (what the continuous operand's own cumulative result reports). The
-- guard's `rType` test is what earns reading that off statically: a
-- non-'Deterministic', non-enumerable 'TFloat' operand under
-- 'allParamsMeasurable' is a continuous scalar.
--
-- The override happens outside the loop and so does not disturb 'scaleCoV',
-- which reads the per-iteration operand's own `rDim` inside it.
toIRInference meta cumulative (Expr TypeInfo {rType=rt} (InjF (Named name) [left, right])) sample
  | rt == TFloat
  , not (isForwardOnly (adtDecls meta) (resolveInjF rt name))
  , pType (getTypeInfo left) /= Deterministic
  , pType (getTypeInfo right) /= Deterministic
  , isEnumerable (tags (getTypeInfo left)) /= isEnumerable (tags (getTypeInfo right))
  , rType (getTypeInfo (if isEnumerable (tags (getTypeInfo left)) then right else left)) == TFloat
  , allParamsMeasurable [left, right] = do
  let resolvedName = resolveInjF rt name
  let leftEnum = isEnumerable (tags (getTypeInfo left))
  let (enumE, contE) = if leftEnum then (left, right) else (right, left)
  let enumList = head [x | DiscreteValues x <- tags (getTypeInfo enumE)]
  FPair fwd inversions <- instantiate mkVariable (adtDecls meta) resolvedName
  let (vL, vR) = binaryInputVars resolvedName fwd
  let contVar = if leftEnum then vR else vL
  -- The inversion that solves for the CONTINUOUS operand; its two inputs are
  -- the enumerated operand's value and this node's observation.
  let invDecl = inversionFor resolvedName contVar inversions
  let FDecl {body=invExpr, applicability=appTest, deconstructing=decons, derivatives=invDerivs} = invDecl
  let (xEnum, xSample) = binaryInputVars resolvedName invDecl
  -- d(inverse)/d(observation), keyed by the forward declaration's output var
  -- (for `mult` this is the 1/e that makes the scaled mixture integrate to 1).
  let invDeriv = inverseDerivative resolvedName (soleOutputVar fwd) invDerivs
  let sr = semiringOf meta
  let probF = if decons then toIRInferenceSave else toIRInference
  let metaOp = covOperandMeta cumulative invDeriv meta
  mTblEnum <- materializeOperandTable meta enumE
  -- With no table for the enumerated operand, the loop below re-derives
  -- p(enumE = e) for every value e of its domain, and that is a full
  -- enumeration of the draws it is a function of: |dom(enumE)| x 10^N cells
  -- for N digit reads (task noisy-observation-mixes-over-result-value-domain).
  -- When the operand is such a function, sum over its draws' cells directly
  -- instead ('latentCellSum'): one term per cell, at the cell's forward value.
  let cellDraws = latentCellBinders meta enumE
  perCell <- case (mTblEnum, cellDraws) of
    (Nothing, ds@(_:_)) | not (any (`Set.member` freeVarsExpr contE) ds) -> do
      uniquePrefix <- mkVariable ""
      let un = irMap (uniqueify [xEnum, xSample] uniquePrefix)
          metaOpU = covOperandMeta cumulative (un invDeriv) meta
      -- Built in a scope of its own: a leaf that turns out to draw fresh
      -- randomness declines the whole attempt, and its bindings are dropped.
      attemptO <- scoped $
        latentCellSum meta cumulative (anyGuardedDim sample) enumE (\fv -> fmap Just $ do
          setVariables [(uniquePrefix ++ xSample, sample), (uniquePrefix ++ xEnum, fv)]
          contRes <- guardedSubInference metaOpU [un appTest]
                       (probF metaOpU cumulative contE (un invExpr))
          return (guardP sr [un appTest] (scaleCoV sr cumulative (un invDeriv) contRes)))
      inlineIfJust attemptO
    _ -> return Nothing
  summedTyped <- case perCell of
   Just r -> return r
   Nothing -> do
    irTuple <- scoped (do
      setVariables [(xSample, sample)]
      pEnumRaw <- operandProb meta mTblEnum enumE (IRVar xEnum)
      pEnumVar <- mkVariable "p_enum"
      setVariables [(pEnumVar, pEnumRaw)]
      let pEnum = IRVar pEnumVar
      contRes <- guardedSubInference metaOp [appTest]
                   (probF metaOp cumulative contE invExpr)
      let scaled = guardP sr [appTest] (scaleCoV sr cumulative invDeriv contRes)
      -- A value of the enumerated operand's domain with no mass is an
      -- impossible term, not a possible zero: 'enumMixP' below lets the
      -- lowest-dim possible term decide the result's dim, and a zero-weight
      -- atom must not outvote a real density. The tag over-approximates the
      -- support, so such values are ordinary. Exact zero is sound here for the
      -- reason 'opaqueMass' gives: this is a discrete mass.
      return (prodP sr (impossibleWhen (IROp OpEq pEnum (srZero sr)) (mass pEnum)) scaled)
      ) <&> generateLetInBlock meta
    uniquePrefix <- mkVariable ""
    let applyUnique = irMap (uniqueify [xEnum, xSample] uniquePrefix)
    let (outerBinds, innerTuple) = hoistInvariantBindings xEnum irTuple
    let renameHoisted (n, v) = (if n `elem` [xEnum, xSample] then uniquePrefix ++ n else n, applyUnique v)
    setVariables (map renameHoisted outerBinds)
    -- The "continuous" operand is only known to be a real scalar (its rType),
    -- not to have a density: an operand no tag reaches -- a fold through a
    -- recursive helper, which Analysis refuses to look through -- may be a
    -- discrete count the plan path answers as a mass, or a mixture of atoms and
    -- a density. So in probability mode each term keeps the dim its own
    -- inference reports, and 'enumMixP' combines them as a mixture (possible
    -- atoms outvote densities), instead of stamping dim 1 on the sum (task
    -- plan-sum-with-sunk-discrete-draw-reports-density). A term that is a true
    -- density reports 'anyGuardedDim', so a genuinely continuous operand gets
    -- exactly the result it did before. Cumulative mode is a CDF, dim 0,
    -- whatever the terms are.
    if cumulative
      then enumSumP sr (countBranches (compilerConfig meta)) applyUnique xEnum enumList innerTuple
      else enumMixP sr (countBranches (compilerConfig meta)) applyUnique (anyGuardedDim sample) xEnum enumList innerTuple
  -- mult(0, y) = 0 for every y (task mult-inversion-unguarded-at-zero, symptom
  -- 3): 'appTest' above already keeps the guarded scaling from dividing by
  -- e=0, but that just drops the term -- the true contribution of that
  -- enumerated cell is the DEGENERATE law "the result is deterministically 0",
  -- an atom the density sum can't represent (it has no Lebesgue density).
  -- Mixed back in exactly the way an explicit `if coinflip then 0 else 2*Normal`
  -- already is: as its own alternative, picked by 'mixP' (lower dim wins) in
  -- probability mode, or added in cumulative mode where both sides are dim 0
  -- CDF contributions anyway.
  if resolvedName == "mult" && VFloat 0 `elem` multiValueToValueList enumList
    then do
      pEnumZero <- operandProb meta mTblEnum enumE (IRConst (VFloat 0))
      let zeroIndicator = if cumulative
                            then mass (compareValueExpr sr rt (IRConst (VFloat 0)) sample)
                            else indicatorP sr (equalityGuard rt sample (IRConst (VFloat 0)))
      let zeroAtom = prodP sr (mass pEnumZero) zeroIndicator
      mixP sr (IROp OpPlus (rBranches summedTyped) (rBranches zeroAtom)) zeroAtom summedTyped
    else return summedTyped
toIRInference _ _ (Expr ti (Subtree _ _)) _ = refuse (chainName ti) "Cannot infer prob on subtree expression. Please check your syntax"
-- The catch-all: no inference equation covers this node. Reached only when
-- the modality engine admitted a shape no IR equation builds (an over-promise,
-- design pipeline-coherence F2); it is a refusal of the variant, not a crash.
toIRInference _ cumulative x _ = refuse (chainName (getTypeInfo x))
  ("found no way to convert to IR in " ++ (if cumulative then "cumulative" else "probability")
   ++ " mode (pType " ++ show (pType (getTypeInfo x)) ++ "): " ++ show x)

-- | Does this expression contain a @let@ (an applied literal lambda) whose
-- bound value is still random? That is the shape the witnessed-let fold in
-- 'toIRInference' nests through, one body factor inside another, and so the
-- shape whose body factor it binds once rather than inlines per field.
holdsProbabilisticLet :: Expr -> Bool
holdsProbabilisticLet e = case e of
  Expr _ (Apply (Expr _ (Lambda _ _)) v) | pType (getTypeInfo v) /= Deterministic -> True
  _ -> any holdsProbabilisticLet (getSubExprs e)

-- Bind the forward-chaining anchors a generated inverse lands on. An anchor
-- chain name that appears free in the inverse (e.g. a ThetaI/Subtree operand FC
-- inverted through) is not bound by the wrapping sample lambda, so we materialise
-- its value from the anchor node's generate-mode IR and let-bind it. Plain
-- constants need no binding (they render as IRConst); only non-constant anchors
-- show up free here (modality-split-forwardchaining, anchor wiring).
materializeAnchors :: CompilerMetadata -> IRExpr -> CompilerMonad IRExpr
materializeAnchors meta expr = foldM bindAnchor expr usedAnchors
  where
    usedAnchors = filter (`freeInIR` expr) (Set.toList (fcAnchors (fcData meta)))
    fns = map snd (functions (compilingProgram meta))
    -- The free var is a (possibly invocation-tagged) anchor chain name; the
    -- source node to generate its value from is the untagged original.
    bindAnchor irBody cn = do
      anchorIR <- toIRGenerate meta (anchorAtCall meta (getTag cn) (findExprWithCN fns (untag cn)))
      return (IRLetIn cn anchorIR irBody)

-- | An anchor node as its value is computed at this call site. An anchor in a
-- callee's per-invocation copy (tag @t@) reads the callee's parameters, which
-- are not in scope here: each such occurrence is replaced by the argument
-- the invocation passed ('boundArgument'), itself resolved the same way where
-- the call sits in another copied body. Going by the clause rather than by
-- name is what keeps the anchor from reading whatever the caller happens to
-- bind under the parameter's name, or crashing on an unbound name when it
-- binds none (task callee-body-name-sensitive-across-call). An untagged
-- anchor sits in the scope being compiled and is left as it is.
anchorAtCall :: CompilerMetadata -> String -> Expr -> Expr
anchorAtCall _ "" e = e
anchorAtCall meta tag e0 = go Set.empty e0
  where
    go bound e@(Expr _ (Var n))
      | not (n `Set.member` bound)
      , Just argCN <- boundArgument (fcData meta) (chainName (getTypeInfo e) ++ tag)
      = anchorAtCall meta (getTag argCN) (exprWithCN meta (untag argCN))
    go bound (Expr t (Lambda x b)) = Expr t (Lambda x (go (Set.insert x bound) b))
    go bound (Expr t f) = Expr t (fmap (go bound) f)

createHOInverse :: CompilerMetadata -> (String, Expr) -> CompilerMonad (IRExpr -> IRExpr)
createHOInverse meta (fVar, f) = do
  let fcData' = fcData meta
  let localAdts = adtDecls meta
  -- NB: the applicability guard (3rd component, see observe-partials-umbrella
  -- N1b) is not threaded through the higher-order inverse path yet -- a
  -- deconstructing InjF crossed while inverting a user-defined function passed
  -- through createHOInverse can still crash. Not hit by any current test case;
  -- tracked as follow-up alongside the other HO-inverse gaps.
  let InvChain{invValue = inverseF0, invCoV = inverseCoV0} = toInvExpr fcData' localAdts (chainName $ getTypeInfo f)
  inverseF   <- materializeAnchors meta inverseF0
  inverseCoV <- materializeAnchors meta inverseCoV0
  let (_, _, lBodyChainName, tag) = equivalentLambda "createHOInverse" fcData' (chainName $ getTypeInfo f)
  let inverseLambdaProb = IRLambda (lBodyChainName ++ tag) inverseF
  let inverseLambdaCoV = IRLambda (lBodyChainName ++ tag) inverseCoV
  -- Rename all occurances of f^-1 from the definition to f_prob
  let renVar = renameVar (fVar ++ "^-1") (fVar ++ "_prob")
  let renDeriv = renameVar (fVar ++ "^-1'") (fVar ++ "_prob_deriv")
  setVariables [(fVar ++ "_prob", inverseLambdaProb), (fVar ++ "_prob_deriv", inverseLambdaCoV)]
  return (renVar . renDeriv)

countProbParams :: [Expr] -> Int
countProbParams es = length probParams
  where
    probParams = filter (\p -> p == Integrate || p == PNormal || p == PLogNormal) pTypes
    pt x = pType (getTypeInfo x)
    pTypes = map pt es

-- True when no parameter is 'Bottom' -- i.e. every parameter is either
-- 'Deterministic' or one of the three tractable probabilistic rungs
-- (Integrate/PNormal/PLogNormal). A 'countProbParams params == k' guard by
-- itself only counts the tractable rungs, so a 'Bottom' parameter (no
-- measurable distribution at all -- "nothing better than sampling is
-- available") is silently indistinguishable from an absent one: a clause
-- guarded by 'countProbParams params == 0' would treat "every parameter is
-- Deterministic" and "one parameter is Bottom, the rest Deterministic" as
-- the same case, and fall through to 'toIRGenerate' on the Bottom
-- parameter -- a fresh random draw compared against the query sample,
-- silently wrong rather than refused (task
-- projection-discards-intractable-sibling-generate-backed, reached via
-- 'fst'/'snd' projecting away an intractable sibling: 'fst (Uniform,
-- Uniform * Uniform)'). Every 'countProbParams params == k' guard on an
-- InjF clause must therefore also assert this.
allParamsMeasurable :: [Expr] -> Bool
allParamsMeasurable = all ((/= Bottom) . pType . getTypeInfo)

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

-- | 'mult'/'multI's absorbing element, in a given return type -- shared by the
-- zero-multiplier InjF clause above and the enumerable-domain zero-atom fixes
-- below (tasks mult-inversion-unguarded-at-zero,
-- mult-enumerable-zero-divisor-crash, mult-inverse-unguarded-zero-division).
zeroValueOf :: RType -> Value
zeroValueOf TInt = VInt 0
zeroValueOf _    = VFloat 0

-- | The factor of a product that is deterministic, may be zero at run time,
-- and multiplies a random operand -- the one 'mult' must branch on (see the
-- run-time zero-factor clause). Not a factor that is statically zero (the
-- static clauses take it) or statically nonzero (a nonzero literal, or a
-- 'DiscreteValues' set without zero), nor a product of two random operands.
runtimeZeroFactor :: Expr -> Expr -> Maybe Expr
runtimeZeroFactor a b = case (det a, det b) of
  (True, False) | mayBeZero a -> Just a
  (False, True) | mayBeZero b -> Just b
  _ -> Nothing
  where
    det x = pType (getTypeInfo x) == Deterministic
    mayBeZero x@(Expr ti nd)
      | isStaticZero x = False
      | Constant _ <- nd = False
      | (MultiDiscretes vs : _) <- [ mv | DiscreteValues mv <- tags ti ] = any isZeroLit vs
      | otherwise = True
    isZeroLit (VFloat 0) = True
    isZeroLit (VInt 0) = True
    isZeroLit _ = False

-- | Discrete value-equality / step-CDF masses (used both for a deterministic
-- Constant's cumulative "0 below, 1 at-or-above" step function and for
-- equality indicators), built as semiring one/zero rather than the literal
-- linear 1.0/0.0 so it stays correct under 'logSpace' (task
-- log-space-probability-computation).
--
-- A scalar wildcard in the sample bounds nothing: P(v <= ANY) is the semiring
-- one, tested before the comparison reads the sentinel. The root wildcard is
-- answered by 'anySafe', but one inside a tuple reaches here whenever the
-- sample was built by an inverse rather than queried -- @snd@'s inverse puts
-- ANY in the slot it discards (fuzz-admission-oracle-bugs item 5). The test
-- folds away wherever the sample component is statically concrete.
compareValueExpr :: Semiring -> RType -> IRExpr -> IRExpr -> IRExpr
compareValueExpr sr TFloat v sample = anyBoundsNothing sr sample (IRIf (IROp OpLessThan sample v) (srZero sr) (srOne sr))
compareValueExpr sr TInt v sample = anyBoundsNothing sr sample (IRIf (IROp OpLessThan sample v) (srZero sr) (srOne sr))
compareValueExpr sr TBool v sample = anyBoundsNothing sr sample (IRIf (IROp OpAnd (IRUnaryOp OpNot sample) v) (srZero sr) (srOne sr))
compareValueExpr sr TUnit _ _ = srOne sr
compareValueExpr sr (Tuple ft st) v sample = srTimes sr (compareValueExpr sr ft (IRDestruct AcFst v) (IRDestruct AcFst sample)) (compareValueExpr sr st (IRDestruct AcSnd v) (IRDestruct AcSnd sample))
compareValueExpr sr (TEither lr rr) v sample =
  IRIf (IRDestruct AcIsLeft v)
    (IRIf (IRDestruct AcIsLeft sample) (compareValueExpr sr lr (IRDestruct AcFromLeft v) (IRDestruct AcFromLeft sample)) (srZero sr))
    (IRIf (IRDestruct AcIsRight sample) (compareValueExpr sr rr (IRDestruct AcFromRight v) (IRDestruct AcFromRight sample)) (srZero sr))
compareValueExpr sr (TVarR _) v sample = anyBoundsNothing sr sample (IRIf (IROp OpLessThan sample v) (srZero sr) (srOne sr))
-- A deterministic list contributes an equality indicator: it is the semiring
-- one exactly when the sample matches (in particular the empty-list base of a
-- Cons chain yields the semiring one, the multiplicative identity, so a list
-- CDF reduces to the product of its element CDFs).
compareValueExpr sr (ListOf _) v sample = maskSR sr (IROp OpEq sample v)
-- A literal @[]@ can keep its own 'NullList' annotation through typing:
-- 'SPLL.Typing.RInfer.unifies' accepts @ListOf _ ~ NullList@ without binding
-- anything, so whether the literal's type variable ends up 'ListOf' or
-- 'NullList' depends on constraint order (a @[]@ in a nested-if branch of a
-- recursive list), and a bare @main = []@ has no element type to learn at
-- all. Either way the only inhabitant is the empty list, so it takes the same
-- equality indicator as 'ListOf' (task comparevalueexpr-nulllist-cdf-gap).
compareValueExpr sr NullList v sample = maskSR sr (IROp OpEq sample v)
-- An ADT carries no order, so there is nothing for a CDF to integrate along.
-- This case and the TSymbol one below are refusals rather than gaps: every call
-- site is on the @cumulative = True@ path, so reaching it means a cdf() query was
-- asked of an ADT-valued program. See 'adtCdfMessage'.
compareValueExpr _ (TADT n) _ _ = IRError (adtCdfMessage n)
-- A Symbol is unordered too, so it gets the same treatment as an ADT. Here it is
-- also routine to build the comparison: a helper that returns a Symbol (picking
-- a board image by index, say) gets an integrate variant like every other
-- function, so this has to compile to an IRError that only fires when it is
-- called. The callers' own CDFs, over ordered types, don't call it (task
-- symbol-selected-by-helper-crashes-cdf-compile).
compareValueExpr _ TSymbol _ _ = IRError symbolCdfMessage
-- A function is unordered as well. The leaf sites that would compare a whole
-- function value refuse statically (see the arrow-typed InjF equation of
-- 'toIRInference'); what still gets here is a function in a component of a
-- tuple or Either reached some other way, whose sample slot may be a wildcard
-- an inverse put there -- then it bounds nothing, as for a scalar -- or a
-- concrete closure, which no CDF is defined over (task
-- function-value-compared-in-probability-mode).
compareValueExpr sr (TArrow _ _) _ sample = anyBoundsNothing sr sample (IRError functionCdfMessage)
-- A tensor has no CDF here either: its order would be the componentwise one,
-- which nothing compiles (task tensor-gaussian-heads-rd-diffusion). Built
-- routinely -- a trajectory of tensors gets an integrate variant like any list
-- -- so it is a runtime error that fires only when a cdf() reaches it.
compareValueExpr sr (TTensor _ _) _ sample = anyBoundsNothing sr sample (IRError tensorCdfMessage)

-- Invariant, not a refusal (task static-refusals-become-absent-variants): a CDF comparison is only built for first-order result types.
compareValueExpr _ rt _ _ = error $ "Comparison not implemented for type: " ++ show rt

-- | The runtime diagnostic for a cdf() query that reaches a function-valued component.
functionCdfMessage :: String
functionCdfMessage =
  "cdf(): no cumulative distribution is defined over a function value -- functions "
  ++ "carry no order to integrate along."

-- | Whether a value of this type has a function anywhere inside it.
containsArrow :: RType -> Bool
containsArrow (TArrow _ _)      = True
containsArrow (ListOf t)        = containsArrow t
containsArrow (Tuple a b)       = containsArrow a || containsArrow b
containsArrow (TEither a b)     = containsArrow a || containsArrow b
containsArrow (TTensor _ t)     = containsArrow t
containsArrow (GreaterType a b) = containsArrow a || containsArrow b
-- Spelled out rather than a catch-all, so a new 'RType' constructor is a
-- compile error here instead of a silent False.
containsArrow TBool       = False
containsArrow TInt        = False
containsArrow TSymbol     = False
containsArrow TFloat      = False
containsArrow TUnit       = False
containsArrow TThetaTree  = False
containsArrow (TADT _)    = False
containsArrow NullList    = False
containsArrow BottomTuple = False
containsArrow (TVarR _)   = False
containsArrow SPLL.Typing.RType.NotSetYet = False

-- | The runtime diagnostic for a cdf() query that reaches a Symbol-valued node.
tensorCdfMessage :: String
tensorCdfMessage =
  "cdf(): no cumulative distribution is defined over a tensor value -- its "
  ++ "componentwise order is not compiled. Use p() for a point query on this value."

symbolCdfMessage :: String
symbolCdfMessage =
  "cdf(): no cumulative distribution is defined over a Symbol -- symbols carry "
  ++ "no order to integrate along. Use p() for a point query on this value."

-- | See 'compareValueExpr': a wildcard sample component is the whole mass.
anyBoundsNothing :: Semiring -> IRExpr -> IRExpr -> IRExpr
anyBoundsNothing sr sample = IRIf (IRUnaryOp OpIsAny sample) (srOne sr)

-- | Bool-valued IR: is deterministic value @v@ equal to @sample@? This is the
-- equality analogue of 'compareValueExpr' (which builds a '<='-style CDF
-- indicator): a continuous leaf (TFloat/TVarR) recovered via inverse
-- arithmetic is one ulp away from the query point far more often than it is
-- bit-identical, so it is compared with 'OpApprox' (floatApproxEqThresh,
-- 1e-10 -- well inside the .tst harness's 1e-4 probTolerance) rather than
-- bit-exact 'OpEq'. Discrete/exact types (Bool, Int, ListOf, TADT, Symbol)
-- keep bit-exact 'OpEq': their values are never fp-recovered, so exactness is
-- both correct and cheaper. Tuple/Either recurse structurally so a compound
-- value's float leaves get the approximate treatment too, mirroring
-- compareValueExpr's own recursion shape.
--
-- Every recursion step of 'equalityGuard' additionally wraps an Any-wildcard
-- guard around itself first: the plain 'OpEq'/'OpApprox' this replaces relied
-- on a single flat comparison whose runtime semantics (IRInterpreter's
-- 'cmp', pythonLib's 'T'/'Left'/'Right' '__eq__') already treat a VAny
-- operand at *any* depth as an automatic match (a partial marginal query
-- like @p((0.5, ANY))@ or @p(Left ANY)@). Once the comparison is decomposed
-- into per-field IR (IRDestruct AcFst/AcFromLeft), that recursive Any-awareness must
-- be rebuilt explicitly at each step, or a nested ANY reaches a leaf
-- comparison op that errors (OpApprox on a non-float) or silently returns
-- False (OpEq's own base case treats VAny as never equal to anything --
-- correct as a *fallback*, wrong as the first thing tried). The guard is
-- spelled as nested 'IRIf', never 'IROp OpOr'/'OpAnd': both operands of an
-- IR boolean op are evaluated, and the real comparison beneath the guard is
-- exactly the op that would crash on a genuine VAny operand.
--
-- 'equalityGuardStatic' is the same structural recursion without that guard,
-- for the plan-guided-lazy-enumeration caller ('planDetGuard'): it builds
-- purely compile-time constraint IR over concrete plan values that are never
-- themselves a runtime VAny, and the Any-check nodes confuse that engine's
-- own static analysis of the guard IR (occurrence counting for accessor
-- pruning) -- adding it there produced spurious "constructor ... not present
-- in the plan" refusals on the plan-enum corpus without fixing anything the
-- guard is for. The set-witness engine's 'memberGuard' used to share it and
-- no longer does: its point is a projection of the query sample, which a
-- marginal query does make a runtime VAny (see there).
equalityGuard :: RType -> IRExpr -> IRExpr -> IRExpr
--
-- The sample is tested first, and a tuple @v@ builds syntactically (under
-- its let-bindings) is compared field by field, each field under its own
-- let-bindings only: an observed wildcard constrains nothing, and the part of
-- @v@ it observes need not be evaluable there. A residue factor fixes a bound
-- variable at a wildcard witness ('transportDirect'), and @(x + 0.0, 1.0)@ at
-- @x = ANY@ against @(ANY, 1.0)@ evaluated @x + 0.0@ -- a raw type error --
-- to test the whole tuple, and again to project its second field (task
-- any-slot-through-injf-inverse-reaches-condition). A constructed tuple is
-- never itself a wildcard, so its own 'OpIsAny' test is not needed.
equalityGuard rt v sample =
  IRIf (IRUnaryOp OpIsAny sample) constTrueIR $ case (rt, constructedTuple v) of
    (Tuple ft st, Just (wrap, a, b)) ->
      IROp OpAnd (equalityGuard ft (wrap a) (IRDestruct AcFst sample))
                 (equalityGuard st (wrap b) (IRDestruct AcSnd sample))
    _ -> IRIf (IRUnaryOp OpIsAny v) constTrueIR (equalityGuardBody equalityGuard rt v sample)
  where
    constructedTuple (IRConstruct TgTuple [a, b]) = Just (id, a, b)
    -- A nested tuple's field is its own let-bound construction.
    constructedTuple (IRLetIn n e (IRVar n')) | n == n' = constructedTuple e
    constructedTuple (IRLetIn n e inner) = do
      (wrap, a, b) <- constructedTuple inner
      return (pruneDeadLetIns . IRLetIn n e . wrap, a, b)
    constructedTuple _ = Nothing

equalityGuardStatic :: RType -> IRExpr -> IRExpr -> IRExpr
equalityGuardStatic = equalityGuardBody equalityGuardStatic

equalityGuardBody :: (RType -> IRExpr -> IRExpr -> IRExpr) -> RType -> IRExpr -> IRExpr -> IRExpr
equalityGuardBody _    TFloat    v sample = leafEqIR TFloat sample v
equalityGuardBody _    rt@(TVarR _) v sample = leafEqIR rt sample v
equalityGuardBody _    TUnit _ _ = constTrueIR
equalityGuardBody self (Tuple ft st) v sample =
  IROp OpAnd (self ft (IRDestruct AcFst v) (IRDestruct AcFst sample)) (self st (IRDestruct AcSnd v) (IRDestruct AcSnd sample))
equalityGuardBody self (TEither lr rr) v sample =
  IRIf (IRDestruct AcIsLeft v)
    (IRIf (IRDestruct AcIsLeft sample) (self lr (IRDestruct AcFromLeft v) (IRDestruct AcFromLeft sample)) (IRConst $ VBool False))
    (IRIf (IRDestruct AcIsLeft sample) (IRConst $ VBool False) (self rr (IRDestruct AcFromRight v) (IRDestruct AcFromRight sample)))
-- A function has no equality (the IR contract's 'OpEq' takes none, and the
-- interpreter has no case for a closure). A function in a component of a
-- tuple or Either is compared only where its query slot is not a wildcard,
-- and no query value holds a concrete closure, so this is a run-time error
-- that a reachable comparison would raise, as the cdf's is
-- ('functionCdfMessage'). Before, @(\y -> (\x -> x, y)) 1.0@ at
-- @(ANY, 1.0)@ emitted @fst sample == fst v@ at the function type behind the
-- slot's wildcard test (task ir-contract-violations-in-compiler-output).
equalityGuardBody _    (TArrow _ _) _ _ = IRError functionProbMessage
equalityGuardBody _    _ v sample = IROp OpEq sample v

-- | The runtime diagnostic for a p() query that compares a function-valued component.
functionProbMessage :: String
functionProbMessage =
  "p(): no probability is defined at a function value -- functions carry no "
  ++ "equality to compare a query value against."

-- | Bool-valued IR comparing two leaves of type @rt@ (callers pass the query
-- sample first). A float is compared with 'OpApprox' (see 'equalityGuard' for
-- why), anything with an exact representation with 'OpEq'.
--
-- A type variable is neither: nothing in the function constrained it, so the
-- value may be a float at one call and a Bool, Int, tuple or ADT at another.
-- 'OpApprox' is defined on floats only (the interpreter refuses anything
-- else), and 'OpEq' alone would lose the tolerance for a float the caller
-- computed, so it dispatches on the run-time tag of @a@ (task
-- polymorphic-parameter-compared-as-float). 'IRConformsTo' accepts a wildcard
-- as a float, so an ANY operand reaches 'OpApprox' exactly as it did before
-- this dispatch existed; callers keep owning the ANY guard. The batched
-- backend emits the tag test as a bucket-uniform dtype check
-- ('SPLL.CodeGenPyTorchBatched.structural').
leafEqIR :: RType -> IRExpr -> IRExpr -> IRExpr
leafEqIR TFloat    a b = IROp OpApprox a b
leafEqIR (TVarR _) a b = IRIf (IRConformsTo ITFloat a) (IROp OpApprox a b) (IROp OpEq a b)
leafEqIR _         a b = IROp OpEq a b


-- Must be used in conjunction with irMap, as it does not recurse
uniqueify :: [Varname] -> String -> IRExpr -> IRExpr
uniqueify vars prefix (IRVar name) | name `elem` vars = IRVar (prefix ++ name)
uniqueify vars prefix (IRLetIn name boundExpr bodyExpr) | name `elem` vars = IRLetIn (prefix ++ name) (uniqueify vars prefix boundExpr) (uniqueify vars prefix bodyExpr)
-- 'SPLL.Semiring.enumSumNode'/'enumSumP' build an enumerated reduction as
-- 'IRBuiltin BMap [IRLambda v body, ...]', reusing the SAME enumeration
-- variable name as the 'IRLambda's binder. Without this case, 'irMap's generic
-- descent (this function relies on for recursion -- see the comment above)
-- renames free occurrences of that name inside 'bodyExpr' (correctly, per the
-- 'IRVar' case above) while leaving the 'IRLambda' binder untouched, splitting
-- one identifier into two: every *use* of the loop variable pointed at a name
-- nothing bound any more. Added for the max-product semiring, whose reduction
-- was the first built in tensor form (testCases/applyEnumOperandPair.ppl under
-- '--semiring=map' is the canary); task retire-irenumsum made every enumerated
-- reduction that shape, so it now guards the whole double-enumeration
-- ('applyUnique') site rather than one semiring's corner of it.
uniqueify vars prefix (IRLambda name bodyExpr) | name `elem` vars = IRLambda (prefix ++ name) (uniqueify vars prefix bodyExpr)
uniqueify _ _ e = e

--folding detGen and Gen into one, as the distinction is one to make sure things that are det are indeed det.
-- That's what the type system is for though.
toIRGenerate :: CompilerMetadata -> Expr -> CompilerMonad  IRExpr
toIRGenerate meta (Expr _ (IfThenElse cond left right)) = do
  c <- toIRGenerate meta cond
  l <- toIRGenerate meta left
  r <- toIRGenerate meta right
  return $ IRIf c l r
toIRGenerate meta (Expr _ (ThetaI a ix)) = do
  a' <- toIRGenerate meta a
  return $ IRDestruct (AcTheta ix) a'
toIRGenerate meta (Expr _ (Subtree a ix)) = do
  a' <- toIRGenerate meta a
  return $ IRDestruct (AcSubtree ix) a'
toIRGenerate _ (Expr _ (Constant (VError e))) = return $ IRError e
toIRGenerate _ (Expr _ (Constant x)) = return (IRConst (fmap failConversion x))
-- Distribution primitives (reserved-name Vars): each occurrence is a fresh draw.
toIRGenerate _ (Expr _ (Var "Uniform")) = return $ IRSample IRUniform
toIRGenerate _ (Expr _ (Var "Normal")) = return $ IRSample IRNormal
-- A product with a statically-zero factor is zero whatever the other factor
-- draws (its law is a point, 'lawPoint'). Emitting the
-- other factor would put its unread draw into every generate-and-compare
-- probability over the product, which the generate-backed guard then refused
-- (fuzz-admission-oracle-bugs item 6).
toIRGenerate meta e@(Expr _ (InjF (Named name) [_, _]))
  | name `elem` ["mult", "multI"], Just v <- lawPoint meta e =
  return (IRConst (valueToIR v))
-- A random 'collapse' draws from the Gaussian of its operand's moments, not
-- from the operand; a point operand is the point, which the generic equation
-- below gives through the identity forward. The moments' bindings are scoped
-- to the draw: generate code closes no block of its own.
toIRGenerate meta (Expr ti (InjF (Named name) [a]))
  | isCollapse name, pType ti /= Deterministic = do
  moments <- scoped (momentsOf meta a)
  return (closeExpr moments (\(mu, sigma) -> IROp OpPlus mu (IROp OpMult sigma (IRSample IRNormal))))
toIRGenerate meta (Expr ti (InjF (Named name) params)) = do
  -- Assuming that the logic within packParamsIntoLetinsGen typeEnv is correct.
  -- You will need to process vars and params, followed by recursive calls to fwdExpr.
  let resolvedName = resolveInjF (rType ti) name
  fPair <- instantiate mkVariable (adtDecls meta) resolvedName
  let FPair fwd _ = fPair
  let FDecl {inputVars=vars, body=fwdExpr} = fwd
  prefix <- mkVariable ""
  letInBlock <- packParamsIntoLetinsGen meta vars params fwdExpr
  return $ irMap (uniqueify vars prefix) letInBlock
toIRGenerate meta (Expr _ (Var name)) = do
  case lookup name (typeEnv meta) of
    -- Var is a function
    Just (TArrow _ _, hasInference) ->
      let fullName = if hasInference then name ++ "_gen" else name in
        return $ IRVar fullName
    -- Var is a top level declaration (an therefor has a _gen function)
    Just (_, True) -> do
      return $ IRVar (name ++ "_gen")
    -- Var is a local variable
    Just (_, False) -> do
      return $ IRVar name
    -- Invariant, not a refusal (task static-refusals-become-absent-variants): every bound name is in the type env.
    Nothing -> error ("Could not find name in TypeEnv: " ++ name)
toIRGenerate meta (Expr t (Lambda name subExpr)) =
  IRLambda name <$> toIRGenerate (extendMetaForLambda meta t name) subExpr
-- A dead binding draws nothing anyone reads, so its argument is not emitted:
-- the value is the body's either way. Beyond saving the work, this is what
-- keeps a Deterministic expression's generate-and-compare probability free of
-- a sample -- @(\a -> (\b -> a) (if Uniform < 0.5 then 2 else 1)) 0.0@ is
-- typed Deterministic, and its probability function used to carry the unread
-- draw and be refused as generate-backed (fuzz-admission-oracle-bugs item 7).
toIRGenerate meta (Expr _ (Apply (Expr t (Lambda x deadBody)) _))
  | not (x `Set.member` freeVarsExpr deadBody) =
  toIRGenerate (extendMetaForLambda meta t x) deadBody
toIRGenerate meta (Expr _ (Apply l v)) = do
  l' <- toIRGenerate meta l
  v' <- toIRGenerate meta v
  return $ IRApply l' v'
toIRGenerate meta (Expr _ (ReadNN name subexpr)) = do
  sub <- toIRGenerate meta subexpr
  return $ IRApply (IRVar (name ++ "_auto_gen")) sub


packParamsIntoLetinsGen :: CompilerMetadata -> [String] -> [Expr] -> IRExpr -> CompilerMonad  IRExpr
packParamsIntoLetinsGen _ [] [] expr = return $ expr
-- Invariant, not a refusal (task static-refusals-become-absent-variants): an InjF's declared input variables match its arity.
packParamsIntoLetinsGen _ [] _ _ = error "More parameters than variables"
packParamsIntoLetinsGen _ _ [] _ = error "More variables than parameters"
packParamsIntoLetinsGen meta (v:vars) (p:params) expr = do
  pExpr <- toIRGenerate meta p
  e <- packParamsIntoLetinsGen meta vars params expr
  return $ IRLetIn v pExpr e

-- | Enumerate the application of a conditional/enumerable lambda to a discrete
-- argument. Computes sum over the argument's discrete support of
-- P(arg = value) * P_enum(body | bound = value). Shared by the top-level inference
-- rule and by toIREnumerate, so that nested enumerable `let`s
-- (`let c = .. in let d = .. in ..`) enumerate at every level instead of generating
-- the inner draws forward.
enumerateAppliedLambda :: CompilerMetadata -> Bool -> Expr -> Expr -> IRExpr -> CompilerMonad PResult
enumerateAppliedLambda meta cumulative l v sample =
  enumerateBinding meta l v Nothing (\bodyMeta lBodyExpr -> toIREnumerate bodyMeta cumulative lBodyExpr sample)

-- | 'enumerateAppliedLambda' with the body's compilation handed in: the sum
-- over the argument's support of P(arg = value) times what @body@ returns,
-- given the meta with the bound variable fixed and the lambda's body (renamed
-- if its parameter clashed with a variable the argument reads).
-- 'factoredDrawStack' passes a body of its own, the operands of one
-- independent component, and may pass the argument's measure already
-- tabulated ('drawMeasureTable').
enumerateBinding :: CompilerMetadata -> Expr -> Expr -> Maybe MarginalTable
                 -> (CompilerMetadata -> Expr -> CompilerMonad PResult) -> CompilerMonad PResult
enumerateBinding meta l v preTable compileBody = do
  let lCn = chainName (getTypeInfo l)
  let (_, paramVar, bodyCn, _) = equivalentLambda "enumerateAppliedLambda" (fcData meta) lCn
  let fExprs = map snd (functions (compilingProgram meta))
  -- The loop binds the lambda's parameter around both the body and the
  -- argument's own measure, so an argument mentioning a variable of the same
  -- name -- @h b = ..@ called as @h b@ from inside an enclosing @draw b@ --
  -- would read the loop variable instead: its measure became @b == b@, always
  -- true, and the draw's weight vanished from the sum. Such a parameter is
  -- renamed to a fresh name first (task
  -- rewrite-invariance-net-draw-apply-helper-alias). A name the argument
  -- binds clashes as well: the measure is compiled at the loop variable, so a
  -- binder of the same name inside the argument (@observe .. (\m -> m > 0)@
  -- passed to @f m = ..@) shadows it, and the measure compared the argument's
  -- own value with itself (task callee-body-name-sensitive-across-call).
  (boundVar, lBodyExpr) <-
    if paramVar `Set.member` allNamesExpr v
      then do
        fresh <- mkVariable paramVar
        return (fresh, renameFreeVar paramVar fresh (findExprWithCN fExprs bodyCn))
      else return (paramVar, findExprWithCN fExprs bodyCn)
  let newTypeEnv = (boundVar, (rType (getTypeInfo v), False)):typeEnv meta
  let discreteVVals = head [x | DiscreteValues x <- tags (getTypeInfo v)]
  -- Inside an enclosing enumeration, the argument's measure is tabulated once
  -- per domain value ahead of this loop rather than recomputed in it (task
  -- split-read-field-leaf-rebuilt-per-world). The cells depend on this loop's
  -- variable only through the constant key each is compiled at, so they land
  -- in the enclosing scope, and every enclosing loop whose variable they do
  -- not read hoists them out in turn ('hoistInvariantBindings'). A field read
  -- of a split neural record at enumeration depth @k@ is then measured @2k@
  -- times instead of @2^(k+1) - 2@. At the outermost loop the table would
  -- only rearrange the same @|domain|@ measures, so it is not built there.
  -- Under --batched, 'SPLL.IRLeafTablePass' tabulates a nested neural leaf
  -- after optimization instead, as one gathered table ('nestedDrawTables').
  table <- case preTable of
    Just t -> return (Just t)
    Nothing
      | not (nestedDrawTables meta) -> return Nothing
      | otherwise -> drawMeasureTable meta v
  irTuple <- scoped (do
    pBranch <- case table of
      Just tbl -> return (lookupMarginal meta tbl (IRVar boundVar))
      Nothing  -> (unP . rProb) <$> toIRInference meta False (drawMeasured meta v) (IRVar boundVar)
    -- Inside the loop the bound variable holds one fixed domain value, so it is
    -- recorded as recovered, exactly as 'residueFactor' records a variable fixed
    -- at its witness. Only a body that leaves the enumeration for 'toIRInference'
    -- reads this (the over-budget nested application in 'toIREnumerate'); there
    -- the plan traversal must see the loop variable as fixed, not as an enclosing
    -- random binding shared across factors ('planFactorExternals').
    let bodyMeta = recoverVars [boundVar] meta{ typeEnv=newTypeEnv
                       , fixedLatents = Set.insert (chainName (getTypeInfo v)) (fixedLatents meta)
                       , dimAwareEnum = keepsDims }
    bodyRes <- compileBody bodyMeta lBodyExpr
    return (pBranch, bodyRes))
  enumSumTerms meta dimBound boundVar discreteVVals irTuple
  where
    (keepsDims, dimBound) = enumSumDims meta (rType (getTypeInfo l))

-- | A draw's argument as 'enumerateBinding' measures it: with the enclosing
-- enumerated latents fixed. Inside their loops each holds one value, and a
-- curried helper call such as @contrib u 1@ (u enumerated outside) is only
-- measurable as a call with deterministic arguments once @u@ reads as one.
drawMeasured :: CompilerMetadata -> Expr -> Expr
drawMeasured meta v = reinferRecovered meta (recoveredVars meta) v

-- | Whether 'enumerateBinding' tabulates a draw's measure ahead of its loop:
-- inside an enclosing enumeration, and not under --batched.
nestedDrawTables :: CompilerMetadata -> Bool
nestedDrawTables meta = not (Set.null (fixedLatents meta)) && not (batched (compilerConfig meta))

-- | The measure of a draw's argument at each value of its domain, one
-- let-bound cell per value, bound in the current scope ('pointQueryTable',
-- which declines a domain or a measure too large to unroll).
drawMeasureTable :: CompilerMetadata -> Expr -> CompilerMonad (Maybe MarginalTable)
drawMeasureTable meta v =
  pointQueryTable meta (drawMeasured meta v)
    (multiValueToValueList (head [x | DiscreteValues x <- tags (getTypeInfo v)]))

-- | A stack of enumerable @draw@s directly over a field constructor, with its
-- operands split into the groups that share nothing random (task
-- answer-record-shared-fields-enumerated-jointly).
--
-- > draw a1 = .. in draw b1 = .. in draw a2 = .. in draw b2 = .. in
-- > Ans a1 b1 (a1 && b1) a2 b2 (a2 && b2)
--
-- is what 'SPLL.DrawSinking' leaves of a record of answers over one split
-- neural read: @a1@ is read by two operands, so it cannot sink into either,
-- and the stack enumerates every field jointly, @2^(2N)@ worlds at @N@ groups.
-- Given the scope the stack sits in, a draw is an independent sample of the
-- variables its value reads, and a constructor's probability is the product
-- of its fields' ('isFieldConstructor'). So operands that share no draw,
-- transitively through the draws' own values, and no random enclosing local,
-- are independent, and the probability is the product over the groups of
-- each group's own sum over its own draws: @N * 4@ worlds here.
--
-- A group is a component of the graph linking an operand to each stack draw
-- it reads, a draw to each earlier draw its value reads, and anything that
-- reads a random enclosing local to every other reader of it. A local counts
-- as random unless an enclosing enumeration or witness fixed it
-- ('recoveredVars') or every occurrence of it is typed 'Deterministic' (a
-- query argument, @img@ above). Taken only when that yields two groups or
-- more, and declined when a draw is read by no operand at all: such a draw is
-- a factor of its own, which this would have to prove sums to one.
data DrawStack = DrawStack
  { dsBinds :: [(Expr, Expr)]
    -- ^ each draw's lambda and value, outermost first
  , dsCtor  :: (RType, String, [Expr])
    -- ^ the constructor's type, name and operands
  , dsComps :: [([Int], [Int])]
    -- ^ per group, its draws (indices into 'dsBinds', in stack order) and its
    -- operands (indices into the constructor's operands)
  }

drawStack :: CompilerMetadata -> Expr -> Maybe DrawStack
drawStack meta e0 = do
  (binds, (rt, c, ops)) <- peel e0
  if null binds then Nothing else Just ()
  let k = length binds
      stackVars = Set.fromList [ x | (Expr _ (Lambda x _), _) <- binds ]
      bindReads = [ freeVarsExpr v | (_, v) <- binds ]
      opReads = map freeVarsExpr ops
      nodeExprs = map snd binds ++ ops
      nodeReads = bindReads ++ opReads
      linkingOuter i = Set.toList (Set.filter isRandomLocal (randomReads (nodeExprs !! i)
                                     `Set.intersection` (nodeReads !! i)))
      isRandomLocal u = not (u `Set.member` stackVars) && u `notElem` recoveredVars meta
                        && case lookup u (typeEnv meta) of
                             Just (t, False) -> not (isTArrowType t)
                             _ -> False
      bindIdx = Map.fromList [ (x, j) | (j, (Expr _ (Lambda x _), _)) <- zip [0 :: Int ..] binds ]
      outerNames = nub (concatMap linkingOuter [0 .. length nodeExprs - 1])
      outerIdx u = length nodeExprs + fromJust (elemIndex u outerNames)
      edges i = [ j | x <- Set.toList (nodeReads !! i), Just j <- [Map.lookup x bindIdx] ]
                ++ map outerIdx (linkingOuter i)
      directed = [ (i, j) | i <- [0 .. length nodeExprs - 1], j <- edges i ]
      undirected = directed ++ [ (j, i) | (i, j) <- directed ]
      allNodes = [0 .. length nodeExprs + length outerNames - 1]
      graph = [ (n, n, [ j | (i, j) <- undirected, i == n ]) | n <- allNodes ]
      comps = [ (sort [ n | n <- ns, n < k ], sort [ n - k | n <- ns, n >= k, n < k + length ops ])
              | scc <- stronglyConnComp graph, let ns = flattenSCC scc ]
      groups = filter (\(bs, os) -> not (null bs && null os)) comps
  if length (filter (not . null . snd) groups) < 2 then Nothing else Just ()
  if any (null . snd) groups then Nothing else Just ()
  return (DrawStack binds (rt, c, ops) groups)
  where
    peel (Expr _ (Apply l@(Expr _ (Lambda x b)) v))
      | isEnumerableApplication meta l v
      , enumerationWithinMaterializationBudget meta (tags (getTypeInfo v))
      , calleeBodyInScope meta l
      , isNothing (agreementShape meta l v)
      , not (x `Set.member` freeVarsExpr v)
      , not (isRecoveredVar v) = do
          (rest, ctor) <- peel b
          return ((l, v) : rest, ctor)
    peel (Expr ti (InjF (Named c) ops))
      | isFieldConstructor (adtDecls meta) c = Just ([], (rType ti, c, ops))
    peel _ = Nothing
    isRecoveredVar (Expr _ (Var x)) = x `elem` recoveredVars meta
    isRecoveredVar _ = False
    randomReads ex = Set.fromList [ n | Expr ti (Var n) <- subtreesOf ex, pType ti /= Deterministic ]
    subtreesOf ex = ex : concatMap subtreesOf (getSubExprs ex)

-- | The probability of a 'DrawStack': the product over its groups of each
-- group's sum over its own draws, nested in stack order with
-- 'enumerateBinding' exactly as 'enumerateAppliedLambda' nests them, of the
-- product of its operands' fields. Inside the loops an operand is compiled as
-- 'toIREnumerate' compiles the whole constructor (forward and compare, or
-- handed to inference where it draws fresh randomness); a group without draws
-- is plain inference, as in the field-constructor rule.
factoredDrawStack :: CompilerMetadata -> Bool -> DrawStack -> IRExpr -> CompilerMonad PResult
factoredDrawStack meta cumulative ds sample = do
  let (rt, c, ops) = dsCtor ds
      resolvedName = resolveInjF rt c
  FPair fwd inversions <- instantiate mkVariable (adtDecls meta) resolvedName
  let outV = soleOutputVar fwd
      inlineSample = irMap (\e -> case e of IRVar n | n == outV -> sample; _ -> e)
      fields = [ (inlineSample invBody, inlineSample appT, decons)
               | inV <- inputVars fwd
               , let FDecl {body=invBody, applicability=appT, deconstructing=decons} = inversionFor resolvedName inV inversions ]
  -- The conjunction of the fields' applicability tests guards every group and
  -- the product, so it is bound once rather than copied into each.
  applicable <- case foldr1 (IROp OpAnd) [ a | (_, a, _) <- fields ] of
    c'@(IRConst _) -> return c'
    conj -> do
      v <- mkVariable "applicable"
      setVariables [(v, conj)]
      return (IRVar v)
  -- Nested in an enclosing enumeration, a draw whose value reads no other
  -- draw of the stack is tabulated here, outside the guard below: inside it
  -- the cells could not leave the guarded block, which reads the enclosing
  -- loop's variable, and would be rebuilt at every enclosing world (task
  -- split-read-field-leaf-rebuilt-per-world). Out here the enclosing loops
  -- hoist them as they hoist any invariant binding. The cells read no part of
  -- the sample, which is all the guard protects.
  let stackVars = Set.fromList [ x | (Expr _ (Lambda x _), _) <- dsBinds ds ]
  tables <- if not (nestedDrawTables meta) then return [] else
    fmap catMaybes $ forM (zip [0 :: Int ..] (dsBinds ds)) $ \(j, (_, v)) ->
      if Set.null (freeVarsExpr v `Set.intersection` stackVars)
        then fmap (\t -> (j, t)) <$> drawMeasureTable meta v
        else return Nothing
  groupRes <- forM (dsComps ds) $ \(bis, ois) ->
    guardedSubInference meta [applicable]
      (group meta [ (dsBinds ds !! j, lookup j tables) | j <- bis ] [ (ops !! i, fields !! i) | i <- ois ])
  return (guardP sr [applicable] (foldl1 (prodP sr) groupRes))
  where
    sr = semiringOf meta
    group m [] opFs = productOf <$> mapM (\(op, (fs, _, decons)) ->
                        (if decons then toIRInferenceSave else toIRInference) m cumulative op fs) opFs
    group m binds opFs = inLoops m binds opFs
    inLoops m [] opFs = productOf <$> mapM (\(op, (fs, _, _)) -> leaf m op fs) opFs
    inLoops m (((l, v), tbl) : rest) opFs = enumerateBinding m l v tbl (\bm _ -> inLoops bm rest opFs)
    -- An ANY field matches anything, which the whole-constructor comparison
    -- this replaces got from comparing ADT values; the operand's own term is
    -- compiled only for a field that is not ANY.
    leaf m op fs = do
      let anyField = IRUnaryOp OpIsAny fs
      res <- guardedSubInference m [notIR anyField] (operandTerm m op fs)
      return (zipResult (IRIf anyField) (detP (srOne sr)) res)
    -- A bare draw: compare its value to the field.
    operandTerm m op@(Expr _ (Var _)) fs = do
      opIR <- toIRGenerate m op
      let rt = rType (getTypeInfo op)
      forwardOrInfer m cumulative op fs [("operand", op, opIR)] $ return $
        if cumulative
          then mass (compareValueExpr sr rt opIR fs)
          else indicatorP sr (leafEqIR rt fs opIR)
    operandTerm m op fs = toIREnumerate m cumulative op fs
    productOf = foldl1 (prodP sr)


-- | A conjunction of Boolean clauses over enumerable draws, compiled by
-- variable elimination (task grid-constraint-network-enumerated-jointly).
--
-- > draw x1 = readD a in .. draw x9 = readD i in
-- > diff3 x1 x2 x3 && diff3 x4 x5 x6 && .. && diff3 x3 x6 x9
--
-- Every draw sits in two clauses (a row and a column), so after
-- 'SPLL.DrawSinking' most of them still sit above the whole conjunction, and
-- the nested enumeration walks close to the joint of all nine reads: @10^9@
-- terms per call, more than ten minutes. The probability that the conjunction
-- holds is a sum over the draws of a product of factors, one per draw (its
-- measure) and one indicator per clause, which variable elimination sums one
-- draw at a time: summing out a draw multiplies the factors that mention it
-- into a table over the draws they also mention ('eliminationOrder' picks the
-- draw whose table is smallest). The tables are nested rank-1 tensors indexed
-- by domain position ('BIota'), built at run time, so the code stays linear in
-- the program and the cost is the sum of the table sizes times the eliminated
-- domain.
--
-- The shape is a tree of @&&@ whose inner nodes may carry draws (where
-- sinking left them) and whose leaves are the clauses. It is sound to hoist
-- every draw to the top: each is still one sample covering every use of its
-- name, which the checks below make unique and not captured; and a draw's
-- measure is a factor of the joint whether or not the clause that reads it is
-- evaluated. The leaves must be deterministic given the draws (re-inferred
-- with the draws pinned), and no draw may read another draw or a random
-- enclosing local, so the draws are independent and their factors unary.
--
-- @P(False)@ is the total measure (the product of the draws' own totals)
-- minus @P(True)@, a subtraction on exact sums, which is why the rule is
-- declined under topK (and under branch counting, whose counts it does not
-- reproduce) and under a semiring that has no subtraction (max-product). It is
-- taken only where it pays: the clause hypergraph has a cycle (an acyclic
-- network is what sinking already factorises) and the elimination costs less
-- than a quarter of the joint enumeration.
data ConstraintNet = ConstraintNet
  { cnDraws   :: [(String, Expr)]
    -- ^ each draw's binder and value, in the order the walk met them
  , cnClauses :: [(Expr, [Int])]
    -- ^ each clause and the draws it reads (indices into 'cnDraws')
  , cnOrder   :: [Int]
    -- ^ the elimination order
  }

constraintNet :: CompilerMetadata -> Expr -> Maybe ConstraintNet
constraintNet meta e0 = do
  let conf = compilerConfig meta
      sr = semiringOf meta
  need (not (countBranches conf) && isNothing (topKThreshold conf))
  need (srReduceOp sr `elem` [ROpAdd, ROpLogSumExp])
  need (rType (getTypeInfo e0) == TBool && rootShape e0)
  (draws, leaves) <- collect e0
  let names = map fst draws
      nameSet = Set.fromList names
      domains = [ take 1 [ mv | DiscreteValues mv <- tags (getTypeInfo v) ] | (_, v) <- draws ]
  need (length draws >= 2 && Set.size nameSet == length names)
  need (Set.null (nameSet `Set.intersection` freeVarsExpr e0))
  need (all ((== 1) . length) domains)
  need (all (Set.null . Set.intersection nameSet . freeVarsExpr . snd) draws)
  let sizes = [ length (multiValueToValueList mv) | [mv] <- domains ]
      idx = Map.fromList (zip names [0 :: Int ..])
      clauses = [ (c, sort [ j | x <- Set.toList (freeVarsExpr c), Just j <- [Map.lookup x idx] ]) | c <- leaves ]
  need (all ((== TBool) . rType . getTypeInfo) leaves)
  -- a pruned observation's hole is a unit factor, not a value to compare
  need (null [ () | Expr _ (Constant VAny) <- concatMap subtreesOf leaves ])
  need (cyclicIncidence (length draws) (map snd clauses))
  let (order, veCost) = eliminationOrder sizes (map snd clauses)
  need (4 * veCost < product (map toInteger sizes))
  -- The semantic checks last: they re-run modality inference.
  need (not (any (readsRandomLocal nameSet) (map snd draws ++ leaves)))
  let pins = names ++ recoveredVars meta
  need (all (\c -> pType (getTypeInfo (reinferRecovered meta pins c)) == Deterministic) leaves)
  return (ConstraintNet draws clauses order)
  where
    need b = if b then Just () else Nothing
    rootShape (Expr _ (Apply (Expr _ (Lambda _ _)) _)) = True
    rootShape (Expr _ (InjF (Named "and") [_, _])) = True
    rootShape _ = False
    collect (Expr _ (Apply l@(Expr _ (Lambda x b)) v))
      | isDraw l v = do
          (ds, cs) <- collect b
          return ((x, v) : ds, cs)
    collect (Expr _ (InjF (Named "and") [p, q])) = do
      (d1, c1) <- collect p
      (d2, c2) <- collect q
      return (d1 ++ d2, c1 ++ c2)
    collect leaf = Just ([], [leaf])
    -- The lambda is literal, and its body is walked here rather than
    -- resolved through chain names, so 'calleeBodyInScope' does not apply
    -- (it would see the names the enclosing draws of the net bind as unbound).
    isDraw l v = pType (getTypeInfo v) /= Deterministic
      && isEnumerableApplication meta l v
      && enumerationWithinMaterializationBudget meta (tags (getTypeInfo v))
      && isNothing (agreementShape meta l v)
    -- as in 'drawStack': a local neither fixed by an enclosing engine nor
    -- typed 'Deterministic' at every occurrence couples what reads it
    readsRandomLocal netVars ex = any (isRandomLocal netVars) (Set.toList (randomReads ex))
    isRandomLocal netVars u = not (u `Set.member` netVars) && u `notElem` recoveredVars meta
      && case lookup u (typeEnv meta) of
           Just (t, False) -> not (isTArrowType t)
           _ -> False
    randomReads ex = Set.fromList [ n | Expr ti (Var n) <- subtreesOf ex, pType ti /= Deterministic ]
    subtreesOf ex = ex : concatMap subtreesOf (getSubExprs ex)

-- | Whether the incidence graph of @n@ variables and the clauses over them
-- (each a list of variables) has a cycle: more edges than a forest on its
-- nodes could hold.
cyclicIncidence :: Int -> [[Int]] -> Bool
cyclicIncidence n scopes0 =
  let scopes = filter (not . null) scopes0
      nodes = n + length scopes
      edges = [ (n + c, v) | (c, s) <- zip [0 ..] scopes, v <- s ]
      adj = Map.fromListWith (++) (concat [ [(a, [b]), (b, [a])] | (a, b) <- edges ])
      graph = [ (u, u, Map.findWithDefault [] u adj) | u <- [0 .. nodes - 1] ]
      comps = length (stronglyConnComp graph)
  in length edges > nodes - comps

-- | A greedy elimination order for variables of the given domain sizes under
-- factors over the given scopes (one unary factor per variable is implied),
-- and its cost: the sum, over the eliminations, of the size of the table
-- built times the eliminated domain. Each step eliminates the variable whose
-- factors span the fewest assignments.
eliminationOrder :: [Int] -> [[Int]] -> ([Int], Integer)
eliminationOrder sizes scopes0 =
  go (Set.fromList [0 .. n - 1]) (map Set.fromList (filter (not . null) scopes0)) [] 0
  where
    n = length sizes
    sz v = toInteger (sizes !! v)
    span' fs v = Set.insert v (Set.unions [ s | s <- fs, v `Set.member` s ])
    weight fs v = product (map sz (Set.toList (span' fs v)))
    go remaining fs acc cost
      | Set.null remaining = (reverse acc, cost)
      | otherwise =
          let v = snd (minimum [ (weight fs u, u) | u <- Set.toList remaining ])
              (touch, rest) = partition (Set.member v) fs
              merged = Set.delete v (Set.unions touch)
              fs' = if Set.null merged then rest else merged : rest
          in go (Set.delete v remaining) fs' (v : acc) (cost + weight fs v)

-- | A factor of a 'ConstraintNet' during elimination.
data NetFactor
  = NFUnary Int            -- ^ a draw's measure, indexed by its position
  | NFClause IRExpr [Int]  -- ^ a clause, reading the draws by name
  | NFTable Varname [Int]  -- ^ a table built by an elimination, nested in scope order

netFactorScope :: NetFactor -> [Int]
netFactorScope (NFUnary k) = [k]
netFactorScope (NFClause _ s) = s
netFactorScope (NFTable _ s) = s

-- | The probability of a 'ConstraintNet' by variable elimination; see
-- 'ConstraintNet'. Every table is let-bound in the current scope, ahead of
-- the result, which reads the sample only at its root.
compileConstraintNet :: CompilerMetadata -> ConstraintNet -> IRExpr -> CompilerMonad PResult
compileConstraintNet meta net sample = do
  let draws = cnDraws net
      doms = [ head [ mv | DiscreteValues mv <- tags (getTypeInfo v) ] | (_, v) <- draws ]
      sizes = map (length . multiValueToValueList) doms
      reduceSum t = IRBuiltin (BReduce (srReduceOp sr) 0) [t]
      iota k = IRBuiltin (BIota [EFixed (sizes !! k)]) []
  domVars <- forM draws (const (mkVariable "net_dom"))
  setVariables (zip domVars (map tensorDomainSR doms))
  unaryVars <- forM (zip draws doms) $ \((_, v), mv) -> do
    xv <- mkVariable "net_val"
    o <- scoped (unP . rProb <$> toIRInference meta False (drawMeasured meta v) (IRVar xv))
    u <- mkVariable "net_unary"
    setVariables [(u, IRBuiltin BMap [IRLambda xv (closeExpr o id), tensorDomainSR mv])]
    return u
  let metaC = recoverVars (map fst draws) meta { typeEnv = [ (x, (rType (getTypeInfo v), False)) | (x, v) <- draws ] ++ typeEnv meta }
  clauseIRs <- mapM (toIRGenerate metaC . fst) (cnClauses net)
  let eliminate fs k = do
        let (touch, rest) = partition (elem k . netFactorScope) fs
            newScope = sort (nub (concatMap netFactorScope touch)) \\ [k]
        ivs <- Map.fromList <$> forM (k : newScope) (\v -> (,) v <$> mkVariable "net_i")
        let ix v = IRVar (ivs Map.! v)
            weightOf (NFUnary j) = Just (IRBuiltin (BIndex 0) [IRVar (unaryVars !! j), ix j])
            weightOf (NFTable t s) = Just (foldl (\acc v -> IRBuiltin (BIndex 0) [acc, ix v]) (IRVar t) s)
            weightOf NFClause{} = Nothing
            conds = [ c | NFClause c _ <- touch ]
            prod = foldl1 (srTimes sr) (mapMaybe weightOf touch)
            guarded = if null conds then prod else IRIf (foldr1 andIR conds) prod (srZero sr)
            -- the clauses read the draws by name: bound from the indices
            readVars = nub (concat [ s | NFClause _ s <- touch ])
            summand = foldr (\v acc -> IRLetIn (fst (draws !! v)) (IRBuiltin (BIndex 0) [IRVar (domVars !! v), ix v]) acc)
                            guarded readVars
            inner = reduceSum (IRBuiltin BMap [IRLambda (ivs Map.! k) summand, iota k])
            table = foldr (\v acc -> IRBuiltin BMap [IRLambda (ivs Map.! v) acc, iota v]) inner newScope
        t <- mkVariable "net_table"
        setVariables [(t, table)]
        return (NFTable t newScope : rest)
  final <- foldM eliminate ([ NFUnary k | k <- [0 .. length draws - 1] ]
                            ++ [ NFClause c s | (c, (_, s)) <- zip clauseIRs (cnClauses net) ])
                   (cnOrder net)
  let constConds = [ c | NFClause c [] <- final ]
      scalars = [ IRVar t | NFTable t [] <- final ]
      holds = foldl1 (srTimes sr) scalars
      truth = if null constConds then holds else IRIf (foldr1 andIR constConds) holds (srZero sr)
  tVar <- mkVariable "net_true"
  zVar <- mkVariable "net_total"
  setVariables [ (tVar, truth)
               , (zVar, foldl1 (srTimes sr) [ reduceSum (IRVar u) | u <- unaryVars ]) ]
  opaqueMass sr (IRIf (IRUnaryOp OpIsAny sample) (IRVar zVar)
                   (IRIf sample (IRVar tVar) (measureDiffSR sr (IRVar zVar) (IRVar tVar))))
             const0
  where
    sr = semiringOf meta

-- | The enumerable @draw@s an expression reads through the shapes
-- 'latentCellSum' walks: a draw (an applied literal lambda whose argument is
-- random and enumerable within the dense budget given the draws above it),
-- and an 'InjF' over such operands. Whatever else is reached is a leaf, which
-- 'latentCellSum' generates forward and declines if it draws fresh
-- randomness. That is the shape 'DrawSinking' leaves the enumerated operand
-- of a noisy observation in: @(draw x = r1 in draw y = r2 in f x y) + Normal
-- * s@, or with the draws sunk further into @f@'s operands.
--
-- Purely structural on purpose: whether a leaf is deterministic given the
-- draws is asked of its generated IR ('randomDrawSites', the test
-- 'toIREnumerate' applies to an enumerated body), not by re-inferring the
-- leaf -- a re-inference is a whole modality pass, and on the 1090-value
-- operator fold it cost several times the rest of the compile.
latentCellBinders :: CompilerMetadata -> Expr -> [String]
latentCellBinders meta = go (recoveredVars meta)
  where
    go fixed e
      | Expr _ (Apply (Expr _ (Lambda x b)) v) <- e
      , latentCellDraw meta fixed v = x : go (x : fixed) b
      | Expr _ (InjF (Named _) ops) <- e = concatMap (go fixed) ops
      | otherwise = []

-- | Is @v@, the value of a @draw@ with @fixed@ already enumerated, one
-- 'latentCellSum' loops over: random given them, with a finite domain within
-- the dense-enumeration budget ('enumerateAppliedLambda''s own gate).
latentCellDraw :: CompilerMetadata -> [String] -> Expr -> Bool
latentCellDraw meta fixed v =
  enumerationWithinMaterializationBudget meta (tags (getTypeInfo v))
  && pType (getTypeInfo (reinferReading meta fixed v)) /= Deterministic

-- | 'reinferRecovered' over only the recovered names @e@ reads. The others
-- cannot change its typing, and with none left there is no re-inference at
-- all -- a draw over a neural read of an argument, the common case, is typed
-- as it stands. A re-inference re-runs the modality engine, which costs a
-- tenth of a second per call on the operator fold of
-- 'latentCellBinders''s note, however small @e@ is.
reinferReading :: CompilerMetadata -> [String] -> Expr -> Expr
reinferReading meta names e = reinferRecovered meta (filter (`Set.member` freeVarsExpr e) names) e

-- | @sum_cells p(cell) * k(value(cell))@ over the joint cells of the draws
-- 'latentCellBinders' finds in @e@, one nested loop per draw, where @k@
-- compiles the term for one forward value of @e@ (an 'IRExpr' over the loop
-- variables). The terms keep their own dims and are combined as a mixture
-- ('enumMixP', @densityDim@ being the density terms' dim) in probability mode
-- and summed as CDF masses ('enumSumP') in cumulative mode -- the sums the
-- value-domain loop of the mixed enumerate-and-shift equation builds, over
-- cells instead of values. A cell with no mass is an impossible term, as a
-- value with none is there.
--
-- @k@ runs once, inside the innermost loop, and binds what it needs through
-- the writer, so its loop-invariant bindings are hoisted like any loop body's.
-- 'Nothing' (from @k@, or) when a leaf is not deterministic given the draws; the caller
-- then discards the scope this ran in.
latentCellSum :: CompilerMetadata -> Bool -> IRExpr -> Expr -> (IRExpr -> CompilerMonad (Maybe PResult)) -> CompilerMonad (Maybe PResult)
latentCellSum meta cumulative densityDim e k
  | Expr _ (Apply (Expr _ (Lambda x b)) v) <- e
  , latentCellDraw meta (recoveredVars meta) v = do
      -- As in 'enumerateAppliedLambda': the loop binds @x@ around the draw's
      -- own measure too, so a value reading another @x@ is renamed apart.
      (boundVar, drawBody) <-
        if x `Set.member` freeVarsExpr v
          then do
            fresh <- mkVariable x
            return (fresh, renameFreeVar x fresh b)
          else return (x, b)
      let sr = semiringOf meta
          bodyMeta = recoverVars [boundVar] meta{ typeEnv = (boundVar, (rType (getTypeInfo v), False)) : typeEnv meta
                         , fixedLatents = Set.insert (chainName (getTypeInfo v)) (fixedLatents meta) }
      innerO <- scoped (do
        pRaw <- (unP . rProb) <$> toIRInference meta False (reinferReading meta (recoveredVars meta) v) (IRVar boundVar)
        pVar <- mkVariable "cell_p"
        setVariables [(pVar, pRaw)]
        bodyRes <- latentCellSum bodyMeta cumulative densityDim drawBody k
        return (prodP sr (impossibleWhen (IROp OpEq (IRVar pVar) (srZero sr)) (mass (IRVar pVar))) <$> bodyRes))
      forM (openValue innerO) $ \res -> do
        let irTuple = generateLetInBlock meta (res <$ innerO)
            (outerBinds, innerTuple) = hoistInvariantBindings boundVar irTuple
            dom = head [mv | DiscreteValues mv <- tags (getTypeInfo v)]
            bc = countBranches (compilerConfig meta)
        setVariables outerBinds
        if cumulative
          then enumSumP sr bc id boundVar dom innerTuple
          else enumMixP sr bc id densityDim boundVar dom innerTuple
  | Expr ti (InjF (Named name) ops) <- e = do
      let go acc [] = do
            FPair fwd _ <- instantiate mkVariable (adtDecls meta) (resolveInjF (rType ti) name)
            let FDecl {inputVars=vars, body=fwdExpr} = fwd
            prefix <- mkVariable ""
            k (irMap (uniqueify vars prefix) (buildLetIns (zip vars (reverse acc)) fwdExpr))
          go acc (o : os) = latentCellSum meta cumulative densityDim o (\val -> go (val : acc) os)
      go [] ops
  | otherwise = do
      ir <- toIRGenerate meta e
      if null (randomDrawSites (detGenNames meta) ir)
        then k ir
        else return Nothing

-- | The partial application @f a1 .. ak@ (k >= 1) of 'Apply' @l v@, retyped
-- with the enclosing enumerated latents fixed, when the application should be
-- compiled by enumerating @v@: @f@ is a conditional top-level function, every
-- @ai@ is deterministic given the enclosing latents, the application is
-- saturated, and @v@ is a probabilistic enumerable draw. The one-argument case
-- is 'isEnumerableApplication''s; this is its curried generalisation, which
-- 'SPLL.Analysis.applyTags' tags since the same task.
--
-- A random /leading/ argument is not handled here -- 'enumerateCurriedArgument'
-- marginalises the last argument only -- and declines, leaving the node to the
-- equations that follow, exactly as before.
curriedEnumerableCallee :: CompilerMetadata -> Expr -> Expr -> Maybe Expr
curriedEnumerableCallee meta l v
  | (hd@(Expr _ (Var f)), args@(_:_)) <- flattenApplySpine l'
  , headIsConditional (fcData meta) (compilingProgram meta) hd
  , Just (TArrow _ _, True) <- lookup f (typeEnv meta)
  , all ((== Deterministic) . pType . getTypeInfo) args
  , isEnumerable (tags (getTypeInfo v))
  , pType (getTypeInfo v) /= Deterministic
  , not (returnsFunction (rType (getTypeInfo l)))
  = Just l'
  | otherwise = Nothing
  where
    l' = reinferRecovered meta (recoveredVars meta) l
    returnsFunction (TArrow _ (TArrow _ _)) = True
    returnsFunction _ = False

-- | A saturated call @f a1 .. an@ of a conditional top-level function whose
-- one non-deterministic argument @ai@ is enumerable and is not the last one
-- (that case is 'curriedEnumerableCallee''s): every other argument is
-- deterministic given the enclosing latents. Answers the call with @ai@
-- replaced by a given expression, and @ai@ itself. Two or more random
-- arguments decline, leaving the call to 'leadingArgBinding'.
leadingEnumerableArgument :: CompilerMetadata -> Expr -> Maybe (Expr -> Expr, Expr)
leadingEnumerableArgument meta expr0
  | not (isTArrowType (rType (getTypeInfo expr)))
  , (hd@(Expr _ (Var f)), args@(_:_:_)) <- flattenApplySpine expr
  , Just (TArrow _ _, True) <- lookup f (typeEnv meta)
  , [i] <- [ k | (k, a) <- zip [0 ..] args, pType (getTypeInfo a) /= Deterministic ]
  , i < length args - 1
  , ai <- args !! i
  , isEnumerable (tags (getTypeInfo ai))
  , headIsConditional (fcData meta) (compilingProgram meta) hd
  = Just (\x -> replaceSpineArg (length args - 1 - i) x expr, ai)
  | otherwise = Nothing
  where
    expr = reinferRecovered meta (recoveredVars meta) expr0

-- | @sum_x P(v = x) * P(body x = sample)@ over @v@'s domain, where @body x@ is
-- the call with @v@'s position fixed at @x@: for the curried spine
-- 'curriedEnumerableCallee' accepted, @l x@; for a leading argument,
-- 'leadingEnumerableArgument''s spine. The counterpart of
-- 'enumerateAppliedLambda', which marginalises a 'let'-bound argument through
-- its lambda body; a partial application has no lambda body of its own to
-- resolve, so the loop body is the application itself with a fresh loop
-- variable in the argument position. Inside the loop every argument is fixed,
-- so 'toIREnumerate' compiles it forward and compares (or, for a helper that
-- draws fresh randomness, hands it to the ordinary inference rules).
enumerateCurriedArgument :: CompilerMetadata -> Bool -> (Expr -> Expr) -> Expr -> IRExpr -> CompilerMonad PResult
enumerateCurriedArgument meta cumulative mkBody v sample = do
  boundVar <- mkVariable "enum_arg"
  let vTi = getTypeInfo v
      loopVar = Expr (vTi {pType = Deterministic, tags = []}) (Var boundVar)
      loopBody = mkBody loopVar
      (keepsDims, dimBound) = enumSumDims meta (rType (getTypeInfo loopBody))
      bodyMeta = recoverVars [boundVar] meta { typeEnv = (boundVar, (rType vTi, False)) : typeEnv meta
                      , dimAwareEnum = keepsDims }
  irTuple <- scoped (do
    pBranch <- (unP . rProb) <$> toIRInference meta False (reinferRecovered meta (recoveredVars meta) v) (IRVar boundVar)
    bodyRes <- toIREnumerate bodyMeta cumulative loopBody sample
    return (pBranch, bodyRes))
  let discreteVVals = head [x | DiscreteValues x <- tags vTi]
  enumSumTerms meta dimBound boundVar discreteVVals irTuple

-- | How an enumerated sum whose body measures a value of type @rt@ combines
-- its terms (task enumerated-sum-over-density-body). The first component is
-- 'dimAwareEnum' for the body: whether this sum, and every one enclosing it,
-- reports the body's dim faithfully. The second is the static dim bound the
-- dim-aware sum ('enumMinDimP') is built with, 'Nothing' when every term is
-- a mass anyway (a float-free type, which 'floatFree' covers).
--
-- A type with no static bound ('floatLeafBound' 'Nothing': a list of reals)
-- keeps the old sum, which reports a mass: there 'forwardOrInfer''s run-time
-- guard stays, and raises on a density rather than mislabelling it.
enumSumDims :: CompilerMetadata -> RType -> (Bool, Maybe Int)
enumSumDims meta rt = case floatLeafBound (adtDecls meta) (resultOf rt) of
  Nothing -> (False, Nothing)
  Just d -> (dimAwareEnum meta, if d > 0 then Just d else Nothing)
  where
    -- The bound is taken on what the enumerated body returns, which for a
    -- lambda being applied is its codomain.
    resultOf (TArrow _ b) = b
    resultOf t = t

-- | Sum the scoped terms of an enumerated variable's domain, each the body's
-- result and the mass @pBranch@ of its value, over the domain: the body
-- weighted by that mass. With a dim bound ('enumSumDims') and a body whose
-- dim is not statically 0 ('packedStaticDim') the sum keeps the terms' dims
-- ('enumMinDimP'); otherwise it is the plain mass sum 'enumSumP'. A
-- forward-and-compare indicator's dim is always statically 0, so those sums
-- emit what they did before. In the dim-aware sum a value with no mass is an
-- impossible term rather than a possible zero: the lowest possible dim
-- decides the sum's dim, and a zero-weight atom must not outvote a real
-- density (the tag over-approximates the support).
enumSumTerms :: CompilerMetadata -> Maybe Int -> Varname -> MultiValue -> Open (IRExpr, PResult) -> CompilerMonad PResult
enumSumTerms meta dimBound boundVar vals o = do
  let sr = semiringOf meta
      bc = countBranches (compilerConfig meta)
      weighted (pBranch, r) = onProb (\p -> srTimes sr p pBranch) r
      sumWith f o' = do
        let irTuple = generateLetInBlock meta o'
            (outerBinds, innerTuple) = hoistInvariantBindings boundVar irTuple
        setVariables outerBinds
        f boundVar vals innerTuple
  case dimBound of
    Just d | packedStaticDim (generateLetInBlock meta (snd <$> o)) /= Just 0 -> do
      o' <- scoped (do
        (pBranch, r) <- inline o
        w <- mkVariable "enum_weight"
        setVariables [(w, pBranch)]
        return (impossibleWhen (IROp OpEq (IRVar w) (srZero sr)) (weighted (IRVar w, r))))
      sumWith (enumMinDimP sr bc id d) o'
    _ -> sumWith (enumSumP sr bc id) (weighted <$> o)

-- | The dim of a packed result ('packResult' under its let block) when it is
-- a compile-time constant: read through the block's bindings, tuple
-- projections of constructed tuples (and of both arms of a guarded block), an
-- @if@ whose arms agree and a sum of dims. 'Nothing' when the dim depends on anything else (a run-time
-- projection of a call, a binding outside the block, an @ANY@ test).
packedStaticDim :: IRExpr -> Maybe Int
packedStaticDim e = case flattenLetIns e of
  (binds, IRConstruct TgTuple [_, IRConstruct TgTuple [d, _]]) -> staticInt (Map.fromList binds) d
  _ -> Nothing
  where
    staticInt env x = case resolve env x of
      IRConst (VInt n) -> Just n
      IRIf _ a b -> do
        n <- staticInt env a
        m <- staticInt env b
        if n == m then Just n else Nothing
      IROp OpPlus a b -> (+) <$> staticInt env a <*> staticInt env b
      _ -> Nothing
    resolve env x = case x of
      IRVar v | Just b <- Map.lookup v env -> resolve (Map.delete v env) b
      IRLetIn v b rest -> resolve (Map.insert v b env) rest
      IRDestruct AcFst t | IRConstruct TgTuple [a, _] <- resolve env t -> resolve env a
      IRDestruct AcSnd t | IRConstruct TgTuple [_, b] <- resolve env t -> resolve env b
      -- a projection of a guarded block ('closeResult'): project both arms
      IRDestruct acc t | IRIf c a b <- resolve env t -> IRIf c (IRDestruct acc a) (IRDestruct acc b)
      _ -> x


-- ===== Agreement fusion (task categorical-product-ov-fusion) =====
--
-- Two categorical variables combined by /agreement/ -- @let a = .. in let b =
-- .. in if a == b then X else Y@ -- are the product-of-experts shape: the kept
-- mass is @P_a(k) * P_b(k)@ per class, and @sum_k P_a(k) * P_b(k)@ is the
-- fusion evidence. The corpus spells it as @showcase_poe_discrete@ and
-- @observeDiscretePoE@.
--
-- Compiled by the ordinary path this is a /joint/ enumeration: the outer
-- 'enumerateAppliedLambda' loops over @a@'s domain and, inside that loop,
-- 'toIREnumerate' reaches the inner @let@ and loops over @b@'s domain again,
-- evaluating @b@'s marginal V times per outer value. That is O(V^2) and it
-- calls the second network V^2 times. At the vocabulary scale this exists for
-- (V in the tens of thousands) V^2 is four to five orders of magnitude too
-- slow, so the complexity bound is the feature, not an optimisation of it.
--
-- The fusion rewrites the double sum into dense vector algebra over the shared
-- domain. Writing @pa@/@pb@ for the two marginals, @T@/@E@ for the two arms'
-- masses against the query, and @Sb = sum_k pb(k)@:
--
-- @
--   sum_j pa(j) * sum_k pb(k) * ( [j==k] * T(j) + [j/=k] * E(j) )
--     = sum_j pa(j) * pb(j) * T(j)          -- the diagonal
--     + sum_j pa(j) * (Sb - pb(j)) * E(j)   -- everything off it
-- @
--
-- Both lines are O(V): four 'BMap's build the @[V]@ vectors, a 'BZip' with the
-- semiring's own multiply is the elementwise product the task is named for,
-- and a 'BReduce' sums. @Sb@ is one reduction of a vector that is built once.
--
-- The off-diagonal line is a /subtraction/, and that is forced rather than
-- chosen: any O(V) form of "sum over everything but the diagonal" is the total
-- minus the diagonal, because summing the off-diagonal terms directly is the
-- O(V^2) we are removing. It loses precision exactly when the agreement mass
-- approaches @Sa*Sb@ (near-certain agreement), which is the same cancellation
-- the existing @AnyExcept@ marginal-minus-one-branch site already accepts, and
-- is why 'srMinus' rather than a hand-rolled @-@ is used: log space needs
-- 'logSubExpIR'.
--
-- WHAT IS NOT FUSED, and why each refusal is cheap. Every one of them falls
-- back to 'enumerateAppliedLambda', so the behaviour is exactly today's:
--
--   * __branch counting__ (@-c@). The fused artifact really does traverse
--     fewer leaves, so its branch count is not the enumerated path's -- and
--     'bc' is documented as a measure of the compiled artifact rather than an
--     invariant of the distribution, so it /should/ differ. Refusing under
--     @-c@ keeps every existing @-c@ number exactly as it was and, better,
--     turns the corpus's own "branch counting does not change the
--     probability" property into a differential test of the fused path
--     against the unfused one.
--   * __topK__. Pruning is a per-branch decision inside the enumeration
--     loop, and the fused form has no per-branch site to hang it on. A fused
--     result would silently ignore the cutoff.
--   * __the max-product semiring__. The algebra above distributes a product
--     over a /sum/ and takes a complement; neither is valid for max, whose
--     'srMinus' is 'mapHasNoExcept' for the same reason.
--   * __an arm that reads the inner variable__. Then @E@ is @E(j,k)@, the
--     off-diagonal sum does not factor, and there is no O(V) form at all.
--   * __unequal domains__, which would make the elementwise product a
--     shape error.
--   * __operands that may share an enumerated latent__. This is the
--     correctness gate, not a performance one: @sum_k pa(k) * pb(k)@ is the
--     right joint only when the two subexpressions are independent. It is
--     answered by the decomposability analysis ('latentVerdicts'), which is
--     keyed by binary-'InjF' chain name and scope-correct -- and the
--     agreement condition @a == b@ /is/ a binary 'InjF', so the verdict for
--     exactly this node's two operands is already computed. That analysis was
--     built (design materialize-discrete-marginals) with no consumer; this is
--     its consumer. @let a = camNN i in let b = f a in if a == b then ..@ is
--     the shape it refuses.
data AgreementShape = AgreementShape
  { agVar    :: Varname     -- ^ the outer bound variable, reused as the loop variable of every emitted 'BMap'
  , agInner  :: Varname     -- ^ the inner bound variable, which the arms must not read
  , agOpA    :: Expr        -- ^ the outer operand, whose marginal is the left factor
  , agOpB    :: Expr        -- ^ the inner operand, whose marginal is the right factor
  , agDomain :: MultiValue  -- ^ the shared enumerated domain
  , agThen   :: Expr        -- ^ the arm taken when the two agree
  , agElse   :: Expr        -- ^ the arm taken when they do not
  , agRType  :: RType       -- ^ the conditional's return type, picking the query comparison
  }

-- | Recognise the agreement shape at an enumerable application, or answer
-- 'Nothing' so the caller takes the ordinary enumeration.
--
-- Recognition is at the surface-language level -- it matches the SPLL AST
-- (a nested enumerable @let@ whose body is an @if@ over an @InjF (Named "eq")@ of the
-- two bound variables), not an IR peephole. An IR-level rewrite would have to
-- prove that an arbitrary loop body is affine in an equality indicator, which
-- is symbolic algebra over IR; the source shape states it outright.
--
-- Callable only where 'enumerateAppliedLambda' is, since it resolves chain
-- names with the same partial 'equivalentLambda'.
-- | 'Control.Monad.guard' for 'Maybe', spelled locally: this module already
-- binds @guard@ as a local name for an IR guard expression in two unrelated
-- places, and importing the 'Alternative' one would shadow them.
require :: Bool -> Maybe ()
require True  = Just ()
require False = Nothing

agreementShape :: CompilerMetadata -> Expr -> Expr -> Maybe AgreementShape
agreementShape meta l v = do
  let cfg = compilerConfig meta
  -- Refusals that do not depend on the shape at all, checked first so the
  -- common non-fusing compile does no AST walking.
  require (not (countBranches cfg))
  require (topKThreshold cfg == Nothing)
  require (srReduceOp (semiringOf meta) /= ROpMax)
  let fcd = fcData meta
      fExprs = map snd (functions (compilingProgram meta))
      (_, vOuter, bodyACN, _) = equivalentLambda "agreementShape" fcd (chainName (getTypeInfo l))
      bodyA = findExprWithCN fExprs bodyACN
  (l2, v2) <- case node bodyA of
    Apply a b | isEnumerableApplication meta a b -> Just (a, b)
    _ -> Nothing
  let (_, vInner, bodyBCN, _) = equivalentLambda "agreementShape/inner" fcd (chainName (getTypeInfo l2))
      bodyB = findExprWithCN fExprs bodyBCN
  (cond, thenE, elseE) <- case node bodyB of
    IfThenElse c t e -> Just (c, t, e)
    _ -> Nothing
  -- The condition must be exactly the two bound variables compared for
  -- equality, in either order.
  case node cond of
    InjF (Named "eq") [Expr _ (Var x), Expr _ (Var y)]
      | (x, y) == (vOuter, vInner) || (x, y) == (vInner, vOuter) -> Just ()
    _ -> Nothing
  -- Neither arm may read the inner variable: the off-diagonal sum only
  -- factors because the arms are constant in it. Anywhere in the arm, not
  -- just at its root -- 'varsOfExpr' alone sees only the root node, so
  -- @left (b + 10)@ used to pass and the fused body read an unbound @b@
  -- (test/cases/neural/agreementArmReadsInnerNested).
  require (Set.notMember vInner (containedVars varsOfExpr thenE))
  require (Set.notMember vInner (containedVars varsOfExpr elseE))
  -- Independence, from the decomposability analysis keyed by this very node.
  require (Map.lookup (chainName (getTypeInfo cond)) (latentVerdicts meta) == Just False)
  domA <- enumeratedDomain v
  domB <- enumeratedDomain v2
  require (domA == domB)
  return AgreementShape
    { agVar = vOuter, agInner = vInner, agOpA = v, agOpB = v2
    , agDomain = domA, agThen = thenE, agElse = elseE
    , agRType = rType (getTypeInfo bodyB) }

-- | A node's single 'DiscreteValues' domain, if it has exactly one. Total
-- where 'enumerateAppliedLambda' uses a @head@ on the same list, because a
-- missing tag here means "do not fuse" rather than a compiler bug.
enumeratedDomain :: Expr -> Maybe MultiValue
enumeratedDomain e = case [x | DiscreteValues x <- tags (getTypeInfo e)] of
  (d:_) -> Just d
  []    -> Nothing

-- | Emit the fused O(V) form for a recognised 'AgreementShape'. See the
-- commentary on 'AgreementShape' for the algebra this implements.
enumerateAgreement :: CompilerMetadata -> Bool -> AgreementShape -> IRExpr -> CompilerMonad PResult
enumerateAgreement meta cumulative ag sample = do
  let sr    = semiringOf meta
      v     = agVar ag
      dom   = agDomain ag
      rt    = agRType ag
      -- Both bound variables enter the type environment exactly as the nested
      -- enumeration would have bound them, so the arms and the operands are
      -- compiled in the scope they were written in.
      metaV = meta { typeEnv = (agVar ag,   (rType (getTypeInfo (agOpA ag)), False))
                            : (agInner ag, (rType (getTypeInfo (agOpB ag)), False))
                            : typeEnv meta }
      -- One compiled body, as a function of the shared loop variable.
      -- Bindings the sub-compilation floated are bound INSIDE the body, since
      -- it becomes a 'BMap' lambda and a loop-variable read must not escape
      -- its binder -- except for those that do not mention the loop variable
      -- at all, which are lifted out by 'hoistInvariantBindings' exactly as
      -- 'enumerateAppliedLambda' lifts them. That split is not cosmetic: the
      -- raw network call (@camNN(img)@) is loop-invariant, and leaving it
      -- inside would run the network once per class instead of once, turning
      -- an O(V) probability computation back into O(V) *network invocations*
      -- -- which at vocabulary scale is the whole cost.
      closeOver m = do
        o <- m
        let (invariant, inner) = hoistInvariantBindings v (closeExpr o id)
        setVariables invariant
        return inner
  paBody <- closeOver (scoped ((unP . rProb) <$> toIRInference metaV False (agOpA ag) (IRVar v)))
  pbBody <- closeOver (scoped ((unP . rProb) <$> toIRInference metaV False (agOpB ag) (IRVar v)))
  -- The arms are generated forward and compared against the query, exactly as
  -- 'toIREnumerate's 'IfThenElse' equation does -- including its premise
  -- check, since the fused form generates the same operands it does.
  let armMass e = do
        eIR <- toIRGenerate metaV e
        requireDeterministicUnderEnum metaV "agreement arm" e eIR
        return (eIR, if cumulative then compareValueExpr sr rt eIR sample
                                   else maskSR sr (leafEqIR rt sample eIR))
      -- 'closeOver' for an arm, also handing back the arm's generated value so
      -- 'armSum' can recognise a constructor of the loop variable.
      closeOverArm m = do
        o <- m
        let (invariant, inner) = hoistInvariantBindings v (closeExpr o snd)
        setVariables invariant
        return (fst (openValue o), inner)
  (thenIR, thenBody) <- closeOverArm (scoped (armMass (agThen ag)))
  (elseIR, elseBody) <- closeOverArm (scoped (armMass (agElse ag)))
  let mkMap b = IRBuiltin BMap [IRLambda v b, tensorDomainSR dom]
      zipSR a b  = IRBuiltin (BZip (srTimesOp sr)) [a, b]
      reduceSR t = IRBuiltin (BReduce (srReduceOp sr) 0) [t]
      -- @sum_j w(j) * M(j)@ for a weight vector @w@ and an arm's mass @M@
      -- against the query (task agreement-enumeration-point-collapse). Three
      -- forms, cheapest first; each is exactly the generic scan's value.
      --
      --   * __the arm is a constructor of the loop variable__ (@right a@) over a
      --     contiguous Int domain, for a point query: @M(j)@ is the indicator
      --     @[sample == Tag j]@, which is nonzero for at most one @j@ -- the
      --     sample's payload. So the sum is a tag test on the sample and one
      --     'BIndex' at the payload's position, O(1) after the vectors exist,
      --     where the scan built a second @[V]@ indicator vector against the
      --     query. A payload of ANY matches every @j@ (it is the plain sum of
      --     @w@), as does a top-level ANY sample; a payload outside the domain
      --     matches none. Contiguity is what makes the position arithmetic
      --     (@k - lo@) rather than a lookup; a non-contiguous domain keeps the
      --     scan, since finding the position there is itself the O(V) search.
      --   * __the arm does not read the loop variable__ (@left ()@): @M@ is a
      --     constant of the loop, so it factors out of the sum as one
      --     indicator times @sum_j w(j)@.
      --   * otherwise, the scan.
      armSum w eIR armBody
        | not cumulative
        , Just (isTag, fromTag) <- constructorOfLoopVar eIR
        , Just (lo, n) <- contiguousIntDomain dom = do
            wV <- mkVariable "agree_arm_weights"
            kV <- mkVariable "agree_key"
            setVariables [(wV, w)]
            let k = IRVar kV
                inDomain = IROp OpAnd (notIR (IROp OpLessThan k (IRConst (VInt lo))))
                                      (IROp OpLessThan k (IRConst (VInt (lo + n))))
                position = IRBuiltin (BIndex 0) [IRVar wV, IROp OpSub k (IRConst (VInt lo))]
            return $
              IRIf (IRUnaryOp OpIsAny sample) (reduceSR (IRVar wV)) $
              IRIf (IRDestruct isTag sample)
                (IRLetIn kV (IRDestruct fromTag sample)
                  (IRIf (IRUnaryOp OpIsAny k) (reduceSR (IRVar wV))
                    (IRIf inDomain position (srZero sr))))
                (srZero sr)
        | not (v `freeInIR` armBody) = return (srTimes sr armBody (reduceSR w))
        | otherwise = return (reduceSR (zipSR w (mkMap armBody)))
      -- @Tag v@, seen through the let-aliases the arm's generate compilation
      -- wraps a variable read in (@let a' = v in Right a'@).
      constructorOfLoopVar = conOf [v]
      conOf vs (IRLetIn x (IRVar y) b) | y `elem` vs = conOf (x : vs) b
      conOf vs (IRConstruct TgRight [IRVar x]) | x `elem` vs = Just (AcIsRight, AcFromRight)
      conOf vs (IRConstruct TgLeft  [IRVar x]) | x `elem` vs = Just (AcIsLeft,  AcFromLeft)
      conOf _ _ = Nothing
  -- The two marginal vectors are each read twice (the diagonal and the
  -- off-diagonal line), so they are bound once rather than rebuilt.
  paV <- mkVariable "agree_pa"
  pbV <- mkVariable "agree_pb"
  sbV <- mkVariable "agree_pb_total"
  cV  <- mkVariable "agree_complement"
  setVariables [ (paV, mkMap paBody)
               , (pbV, mkMap pbBody)
               , (sbV, reduceSR (IRVar pbV)) ]
  let -- the elementwise product of the two [V] marginals: the whole point
      product' = zipSR (IRVar paV) (IRVar pbV)
      -- (Sb - pb(j)) per element. A BMap rather than a second BZip because
      -- 'srMinus' is 'logSubExpIR' under log space, which is not an Operand.
      complement = IRBuiltin BMap [IRLambda cV (srMinus sr (IRVar sbV) (IRVar cV)), IRVar pbV]
  diagonal    <- armSum product' thenIR thenBody
  offDiagonal <- armSum (zipSR (IRVar paV) complement) elseIR elseBody
  opaqueMass sr (srPlus sr diagonal offDiagonal) const0

-- | A domain whose enumeration order ('multiValueToValueList', the order
-- 'tensorDomainSR' lays a @[V]@ vector out in) is @lo, lo+1, .., lo+n-1@, as
-- @(lo, n)@ -- so a value's position in the vector is plain subtraction.
contiguousIntDomain :: MultiValue -> Maybe (Int, Int)
contiguousIntDomain mv = case multiValueToValueList mv of
  vals@(VInt lo : _)
    | vals == map VInt [lo .. lo + length vals - 1] -> Just (lo, length vals)
  _ -> Nothing

-- | Refuse a generate-backed probability. 'toIREnumerate' compiles its operands
-- /forward/ on the premise stated at its fallback equation: with the enclosing
-- discrete latents pinned to concrete enumerated values, the operand is
-- deterministic, so generating it and comparing the result against the sample is
-- an exact indicator. When that premise does not hold the same code emits a
-- fresh random draw compared against the query value -- which is not a
-- probability at all, but a number that differs on every call with the same
-- argument, with no crash and no diagnostic on the Python and Julia backends
-- (task @self-recursive-prob-nondeterministic-fallback@).
--
-- The shape that reaches it is an unbounded self-recursive branch with no
-- decreasing argument (@main = ... if a == b then a else main@): @main@'s own
-- @_gen@ call is spliced into @main_prob@. NeST does exact inference, so this is
-- refused at compile time rather than emitted -- matching the sibling
-- witness-construction failures, which fail loudly. Solving the resulting
-- fixed-point equation algebraically was considered and declined: it would make
-- \"does my program infer?\" unpredictable from the source.
--
-- This is the local guard for the enumeration path only; the central \"no
-- generate call in any probability-mode body\" invariant is investigation
-- @generate-backed-inference-sweep@.
requireDeterministicUnderEnum :: CompilerMetadata -> String -> Expr -> IRExpr -> CompilerMonad ()
requireDeterministicUnderEnum meta what src ir =
  case nub (recursiveDrawCalls (cyclicGenNames meta Set.\\ detGenNames meta) (enclosingFunction meta src) ir) of
    [] -> return ()
    gens -> refuse cn $ init $ unlines
      [ "probability-mode compilation reached a generate-backed fallback."
      , "The " ++ what ++ " of an enumerated conditional (chain name " ++ cn ++ ") draws fresh"
      , "randomness by calling " ++ intercalate ", " gens ++ ", which is on a recursive call cycle."
      , "Measuring that call means re-entering the same enumeration with an unchanged argument,"
      , "which does not terminate, and generating it forward instead would produce a probability"
      , "function that returns a different number on every call with the same query value."
      , "NeST does exact inference, so this is refused. This is the shape of an unbounded"
      , "self-recursive branch (`... else main`), or of a call through another function on the"
      , "cycle, where no argument of a direct self-call changes. Rewrite the recursion so that"
      , "it calls itself directly with a changed argument (a counter, `tail xs`), or use the"
      , "program in generate mode only."
      , "(task self-recursive-prob-nondeterministic-fallback)" ]
  where cn = chainName (getTypeInfo src)

-- | The function whose body contains the node, with its parameter names; the
-- context 'recursiveDrawCalls' needs to tell a self-call that changes an
-- argument from one that does not. 'Nothing' when no declaration contains it.
enclosingFunction :: CompilerMetadata -> Expr -> Maybe (Varname, [Varname])
enclosingFunction meta src =
  listToMaybe [ (n ++ "_gen", params b)
              | (n, b) <- functions (compilingProgram meta), contains b ]
  where
    cn = chainName (getTypeInfo src)
    contains e = chainName (getTypeInfo e) == cn || any contains (getSubExprs e)
    params (Expr _ (Lambda x rest)) = x : params rest
    params _ = []

-- | The random calls in a generate-mode IR expression that go to a function on
-- a call cycle -- the subset of 'randomDrawSites' 'requireDeterministicUnderEnum'
-- still refuses.
--
-- A direct self-call that changes an argument is not one of them (task
-- decreasing-recursion-refused-as-generate-fallback): the call is made with a
-- different argument than the enclosing invocation received (@loop (r - 1)@,
-- @walk (tail xs)@), so its probability function is a different invocation,
-- not the same enumeration re-entered, and the callee's own probability
-- function measures it. What stays refused is a call whose every argument is
-- the enclosing function's own parameter in its own position (@... else main@),
-- any call to a different function on the cycle (mutual recursion: the
-- argument comparison says nothing there), and a bare or partial reference.
recursiveDrawCalls :: Set.Set Varname -> Maybe (Varname, [Varname]) -> IRExpr -> [String]
recursiveDrawCalls cyc encl = go
  where
    go ir = case collectApplyChain ir of
      (IRVar n, args)
        | Set.member n cyc, not (null args) ->
            [ n | not (changesArgument n args) ] ++ concatMap go args
      (IRVar n, _) | Set.member n cyc -> [n]
      _ -> concatMap go (getIRSubExprs ir)
    changesArgument n args = case encl of
      Just (self, ps) | self == n, length args == length ps ->
        or (zipWith (\p a -> a /= IRVar p) ps args)
      _ -> False

-- | The randomness sources in a generate-mode IR expression, named for a
-- diagnostic; empty exactly when 'isPureGiven' would call the expression pure.
-- The two are the optimizer's own notions of effect: an 'IRSample', and a
-- reference to a generate function not proven deterministic.
randomDrawSites :: Set.Set Varname -> IRExpr -> [String]
randomDrawSites det ir = case ir of
  IRSample d -> ["from " ++ show d]
  IRVar n | isEffectfulVar n && not (Set.member n det) -> ["by calling " ++ n]
  _ -> concatMap (randomDrawSites det) (getIRSubExprs ir)

toIREnumerate :: CompilerMetadata -> Bool -> Expr -> IRExpr -> CompilerMonad PResult
-- Nested enumerable application (e.g. an inner `let` binding a fresh discrete draw):
-- recurse with enumeration + weighting rather than generating the draw forward.
--
-- Gated on the same materialization budget as 'toIRInference''s enumerable
-- 'Apply' equation (task enumeration-budget-gate-misses-nested-application):
-- without it a small outer enumeration passes that gate and then materializes
-- an over-budget inner one densely, one level down. Over budget, the inner
-- application is handed to 'toIRInference' rather than falling through here --
-- the remaining 'toIREnumerate' equations have no plan path, and the catch-all
-- compiles the node forward and refuses it as a generate-backed fallback. In
-- 'toIRInference' the same gate declines again and dispatch reaches the
-- plan-guided arm. That is sound for the same reason 'enumerateAppliedLambda'
-- calls 'toIRInference' on its own argument: the enclosing bound variables are
-- already in 'typeEnv' as locals, so P(application = sample) there is exactly
-- the conditional this equation would otherwise have enumerated.
--
-- Not for an argument that is itself a variable this enumeration already
-- fixed (@hit x@ inside the loop over @x@): its measure is the indicator
-- @o == x@, so enumerating it again walks the whole domain for the one value
-- it keeps -- a 97-fold loop per cell on a CLEVR object slot (task
-- product-scene-discrete-count-enumerates-slot-patterns). The application is
-- deterministic given the loop, and the forward equations below compile it.
toIREnumerate meta cumulative e@(Expr _ (Apply l v)) sample
  | isEnumerableApplication meta l v
  , not (isRecoveredVar v) =
  if not (enumerationWithinMaterializationBudget meta (tags (getTypeInfo v)))
    then toIRInference meta cumulative (reinferRecovered meta (recoveredVars meta) e) sample
    else case agreementShape meta l v of
      Just ag -> enumerateAgreement meta cumulative ag sample
      Nothing
        | not cumulative, Just net <- constraintNet meta e -> compileConstraintNet meta net sample
        | Just ds <- drawStack meta e -> factoredDrawStack meta cumulative ds sample
        | otherwise -> enumerateAppliedLambda meta cumulative l v sample
  where
    isRecoveredVar (Expr _ (Var x)) = x `elem` recoveredVars meta
    isRecoveredVar _ = False
toIREnumerate meta cumulative (Expr TypeInfo{chainName=cn} (Var _)) sample = do
  let equivCN = equivalentChainName "toIREnumerate/Var" (fcData meta) cn
  let fs = map snd (functions (compilingProgram meta))
  let equivExpr = findExprWithCN fs equivCN
  toIREnumerate meta cumulative equivExpr sample
toIREnumerate meta cumulative whole@(Expr TypeInfo{rType=rt} (IfThenElse c t e)) sample = do
  let sr = semiringOf meta
  cIR <- toIRGenerate meta c
  tIR <- toIRGenerate meta t
  eIR <- toIRGenerate meta e
  forwardOrInfer meta cumulative whole sample
    [("condition", c, cIR), ("then branch", t, tIR), ("else branch", e, eIR)] $ do
    --(pBranch, _, _) <- toIRInference meta False distr elem
    -- Due to eager evaluation, we must make sure, that the wrong branch is not executed
    let condSelector resultExpr = IRIf cIR resultExpr (srZero sr)
    let notCondSelector resultExpr = IRIf (IRUnaryOp OpNot cIR) resultExpr (srZero sr)
    let thenSelector = if cumulative then compareValueExpr sr rt tIR sample else maskSR sr (leafEqIR rt sample tIR)
    let elseSelector = if cumulative then compareValueExpr sr rt eIR sample else maskSR sr (leafEqIR rt sample eIR)
    let thenRes = condSelector thenSelector
    let elseRes = notCondSelector elseSelector
    -- The two selectors are mutually exclusive (exactly one is ever "live", the
    -- other is the semiring zero), so this is a mixture-sum, not a plain add:
    -- in log space 'srZero' is negative infinity, and OpPlus-ing that against a
    -- finite log-probability would wrongly zero the whole result out.
    let returnExpr = srPlus sr thenRes elseRes
    return (mass returnExpr)
-- Fallback: under enumeration the bound variable carries a concrete enumerated value,
-- so the body is deterministic and can be generated forward and compared to the sample.
-- This covers shapes whose root is not an if, e.g. an InjF sum of conditional terms.
toIREnumerate meta cumulative e sample = do
  eIR <- toIRGenerate meta e
  forwardOrInfer meta cumulative e sample [("expression", e, eIR)] $ do
    let rt = rType (getTypeInfo e)
    if cumulative
      then return (mass (compareValueExpr (semiringOf meta) rt eIR sample))
      else return (indicatorP (semiringOf meta) (leafEqIR rt sample eIR))

-- | The premise check of 'toIREnumerate's forward-and-compare equations, with
-- the way out it used to lack (task enum-let-latent-gates-fresh-draw).
--
-- When every forward-compiled operand is deterministic given the enumerated
-- latents, the forward-and-compare body (the last argument) is exact and is
-- used. When one of them draws fresh randomness, the node is not refused but
-- handed to 'toIRInference' -- with every enclosing enumerated variable retyped
-- 'Deterministic' ('reinferRecovered' over 'recoveredVars'), since inside the
-- enumeration loop each holds one fixed domain value. That is the same step the
-- over-budget nested application in this function already takes, and it is
-- sound for the same reason: the enumerated variables are 'typeEnv' locals, so
-- P(node = sample) under the ordinary rules is exactly the conditional the
-- enumeration needs. A fresh draw then meets its usual machinery -- an @if@
-- over a fixed latent selects an arm and measures it, an @if@ over a fresh
-- Bernoulli is the ordinary mixture, a tuple factorizes -- instead of being
-- generated and compared against the query. The canonical shape is the noisy
-- observation of a shared latent,
-- @draw b = Uniform < 0.5 in (b, if b then Uniform < 0.9 else Uniform < 0.1)@,
-- which used to be refused although hoisting the noise into its own enumerable
-- binding compiled.
--
-- The refusal stays for a draw through a function on a call cycle: handing
-- that to 'toIRInference' turns @... else main@ into a @main_prob@ call with an
-- unchanged argument, which re-enters this same enumeration and never returns.
-- That is the shape 'requireDeterministicUnderEnum' was written for (task
-- self-recursive-prob-nondeterministic-fallback). A call to any recursive
-- function is refused, not only one reaching back into the function being
-- compiled: 'CompilerMetadata' does not know which one that is, and refusing
-- more keeps the old verdict rather than risking a non-terminating body.
forwardOrInfer :: CompilerMetadata -> Bool -> Expr -> IRExpr
               -> [(String, Expr, IRExpr)] -> CompilerMonad PResult -> CompilerMonad PResult
forwardOrInfer meta cumulative whole sample operands forward
  | all (null . randomDrawSites (detGenNames meta) . thd3) operands = forward
  | otherwise = do
      mapM_ (\(what, src, ir) -> requireDeterministicUnderEnum meta what src ir) operands
      res <- toIRInference meta cumulative (reinferRecovered meta (recoveredVars meta) whole) sample
      -- A delegated body can be a density (@if b then Normal else Normal +
      -- 3.0@), and whether it is one is in general a RUNTIME fact: @(x,
      -- Uniform)@ is a mass exactly when the query marginalises the second
      -- slot with @ANY@ (the fuzz-found @enumDeadLetFreshDrawTuple@ reaches
      -- this through @fst@), and topK pruning makes the dim a runtime choice
      -- even where it would otherwise fold. The enclosing enumerated sums
      -- keep their terms' dims ('enumTerm', 'enumMinDimP'; task
      -- enumerated-sum-over-density-body), so the result is returned as it
      -- is -- unless one of them sums its terms as masses ('dimAwareEnum'
      -- off: its body's type has no static dim bound, a list of reals). Then
      -- the probability is guarded at run time: a possible result with a
      -- non-zero dim raises instead of being summed as a mass. The guard is
      -- also skipped where it is statically true -- a cumulative result (a
      -- CDF value is a mass by construction), or a type with no 'TFloat'
      -- leaf, which no density ever measures -- and the optimizer folds it
      -- away where the dim is a literal 0.
      if cumulative || floatFree (adtDecls meta) (rType (getTypeInfo whole)) || dimAwareEnum meta
        then return res
        else do
          let isMass = orIR (rImposs res) (IROp OpEq (rDim res) dim0)
              refusal = IRError $ "probability-mode inference of an enumerated conditional (chain name "
                          ++ chainName (getTypeInfo whole) ++ ") met a continuous density: given the"
                          ++ " enumerated latents the query measures a fresh continuous draw, and an"
                          ++ " enumerated sum over density-valued terms of a type with no static dim bound"
                          ++ " (a list of reals) is not implemented (tasks enum-let-latent-gates-fresh-draw,"
                          ++ " enumerated-sum-over-density-body)"
          return (onProb (\p -> IRIf isMass p refusal) res)
  where thd3 (_, _, x) = x

-- | A static upper bound on the dim of a point probability of a value of the
-- type: its number of real leaves, the larger alternative for a sum type.
-- 'Nothing' when there is none (a list or tensor of reals, a recursive ADT
-- with a real field) or the type is not recognised. Used by the enumerated
-- sums ('enumSumTerms') to find the lowest dim among their terms
-- ('enumMinDimP'), which needs the bound to build its ladder.
floatLeafBound :: [ADTDecl] -> RType -> Maybe Int
floatLeafBound decls = go Set.empty
  where
    go seen t
      | floatFree decls t = Just 0
      | otherwise = case t of
          TFloat -> Just 1
          Tuple a b -> (+) <$> go seen a <*> go seen b
          TEither a b -> max <$> go seen a <*> go seen b
          TADT n
            | Set.member n seen -> Nothing
            | otherwise -> case find ((== n) . dataName) decls of
                Just d -> fmap (maximum . (0 :)) $ sequence
                            [ sum <$> mapM (go (Set.insert n seen) . snd) fs | (_, fs) <- constructors d ]
                Nothing -> Nothing
          _ -> Nothing

-- | True when no value of the type contains a 'TFloat' leaf, so a point
-- probability of it is always a mass (dim 0). Conservative: anything it does
-- not recognise (arrows, type variables, an unknown ADT) answers 'False'.
floatFree :: [ADTDecl] -> RType -> Bool
floatFree decls = go Set.empty
  where
    go seen t = case t of
      TBool -> True
      TInt -> True
      TSymbol -> True
      TUnit -> True
      ListOf a -> go seen a
      TTensor _ a -> go seen a
      Tuple a b -> go seen a && go seen b
      TEither a b -> go seen a && go seen b
      TADT n
        | Set.member n seen -> True
        | otherwise -> case find ((== n) . dataName) decls of
            Just d -> and [ go (Set.insert n seen) ft | (_, fs) <- constructors d, (_, ft) <- fs ]
            Nothing -> False
      _ -> False

-- | Strip the branch-count field from all probability-mode functions in the environment.
-- Applied after compilation and before optimisation when countBranches = False.
-- Two-step: (1) rewrite bc extractions throughout the body to a constant 0 and shift
-- the following field's extraction up one level; (2) peel through wrappers to collapse
-- the outermost (prob, (dim, (bc, imposs))) result to (prob, (dim, imposs)).
-- The impossibility flag is NOT stripped: it is the last field either way, and a
-- called function's callers read it (see 'unpackResult').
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

    inferenceNames = Set.fromList (concat [ [groupName fg ++ "_prob" | isJust (probFun fg)]
                                           ++ [groupName fg ++ "_integ" | isJust (integFun fg)]
                                         | fg <- funcs ])
    generateNames = Set.fromList [ groupName fg ++ "_gen" | fg <- funcs, isJust (genFun fg) ]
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
      IRDestruct AcFst (IRDestruct AcSnd (IRDestruct AcSnd (IRVar x))) | x `Set.member` callResults -> IRConst (VFloat 0)
      IRDestruct AcSnd (IRDestruct AcSnd (IRDestruct AcSnd (IRVar x))) | x `Set.member` callResults -> IRDestruct AcSnd (IRDestruct AcSnd (IRVar x))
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
    holdsCalleeResult isCall outer env v = case v of
      IRApply (IRLambda _ irBody) _
        | tails <- returnedTuples irBody, not (null tails) ->
            outer && any isPackedTriple tails
      IRApply _ _      -> isCall v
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
    isPackedTriple (IRConstruct TgTuple [_, IRConstruct TgTuple [_, IRConstruct TgTuple [_, _]]]) = True
    isPackedTriple _ = False

    -- Collapse (prob, (dim, _)) → (prob, dim) peeling through IRLambda/IRLetIn wrappers,
    -- and through the query-type guard's IRIf (whose then-branch carries the real triple;
    -- the else-branch is an IRError, left untouched by the catch-all).
    --
    -- One literal shape is matched for the triple: 'IRConstruct TgTuple' chains, built by
    -- both this module's own 'packResult' (migrated in design ir-reengineering, slice S1e)
    -- and 'SPLL.AutoNeural.makeProb' (slice S1b). Before S1e landed, the two producers
    -- disagreed (packResult still built 'IRTCons'), so this had two clauses for the same
    -- triple; they collapsed into one once packResult moved onto the shared encoding.
    stripOuterTriple (IRLambda n irBody)         = IRLambda n (stripOuterTriple irBody)
    stripOuterTriple (IRLetIn n v irBody)        = IRLetIn n v (stripOuterTriple irBody)
    stripOuterTriple (IRIf c t e)              = IRIf c (stripOuterTriple t) (stripOuterTriple e)
    stripOuterTriple (IRConstruct TgTuple [a, IRConstruct TgTuple [b, IRConstruct TgTuple [_, imp]]]) =
      IRConstruct TgTuple [a, IRConstruct TgTuple [b, imp]]
    stripOuterTriple e                         = e

    -- 'stripOuterTriple' through the arms of a bound value only: a lambda in
    -- a bound value is a closure, not that value's result.
    stripLocalArms (IRLetIn n v irBody) = IRLetIn n v (stripLocalArms irBody)
    stripLocalArms (IRIf c t e) = IRIf c (stripLocalArms t) (stripLocalArms e)
    stripLocalArms e@(IRConstruct TgTuple _) = stripOuterTriple e
    stripLocalArms e = e

-- ===== Set-valued witnesses (design set-valued-witnesses) =====
--
-- When the bound variable of a probabilistic let cannot be point-recovered from
-- the observation ('toInvExprMaybe' = Nothing), the observation may still carve
-- out a measurable SET of its values: a comparison observed True confines it to
-- an interval, an if-then-else case-splits on its condition, and multiple
-- occurrences intersect their constraints. A "world" is a guarded constraint
-- set; p(sample) = sum over worlds of (product of guards) * mu_v(set), where a
-- point set is measured by v's density (with change-of-variables factor) and an
-- interval by a CDF difference (mass needs no change-of-variables correction).

data WBound = WNegInf | WPosInf | WFinite IRExpr

-- | A constraint set over the bound variable's (scalar) domain.
data WSet = WPoint IRExpr IRExpr     -- witness value, |d inverse / d observation|
          | WInterval WBound WBound
          | WFull
          | WEmpty
          -- | Runtime choice of constraint set: the Bool-valued IR condition
          -- picks the first set, else the second. Needed because whether a
          -- constraint is a point or an interval can depend on the query
          -- SAMPLE rather than on the program -- a marginal wildcard sitting
          -- in a constructor slot (@p(Right ANY)@) leaves the tag pinned but
          -- the payload unconstrained, which is an interval where a concrete
          -- payload would have been a point. Unlike the ANY that N6's
          -- 'irRuntimeContainsAny' handles (injected at compile time by a
          -- lossy inverse, hence syntactically visible in the witness
          -- template), this one has no static trace at all, so it cannot be
          -- resolved into a single 'WSet' at compile time.
          | WChoice IRExpr WSet WSet
          -- | A set with one point removed: every value of the first set
          -- other than the given one. What the False polarity of an @==@ (or
          -- of an ADT constructor test) says about its operand. It used to
          -- travel as a 'WPoint' holding the 'VAnyExcept' sentinel -- a point
          -- that was really a set -- and every consumer that treats a point's
          -- value as a value (a second comparison's membership guards, a
          -- point-point intersection's 'OpEq') applied raw arithmetic to the
          -- sentinel and crashed (task
          -- sampling-matches-pdf-continuous-equality-density). The excepted
          -- point may itself carry nested 'VAny' fields (a constructor test's
          -- @Foo ANY@): it then removes that whole constructor's values.
          --
          -- Measured as the set's measure minus the point's in the semiring's
          -- sense ('mixSubP'): a continuous point is a density and a mass
          -- minus a density is the mass, so removing one point from a
          -- continuous set leaves its measure unchanged; a discrete point's
          -- mass is subtracted. See 'measureSet'.
          | WExcept WSet IRExpr

-- | Mirrors an inverse-witness expression's structure to build a runtime Bool
-- expression that evaluates to True iff the value that expression produces
-- (under the SAME runtime branching) contains a placeholder VAny introduced by
-- a lossy inverse reconstruction -- e.g. isLeft's inverse (always: @if tag then
-- Left VAny else Right VAny@), the Nothing arm of fromLeft's total inverse
-- (@if isRight m then Left (fromRight m) else Right VAny@, only ANY-tainted on
-- one branch), or a tuple projection's inverse (fst's: @IRConstruct TgTuple [b, VAny]@, tainted
-- only in the second slot). A single static "is this any-tainted" flag can't
-- capture either of the latter two -- one depends on which branch is taken,
-- the other differs per field of a composite value -- so this produces a
-- same-shaped runtime expression instead of a compile-time Bool, queried fresh
-- per (sub)value by 'mergeWitnessValue' rather than computed once for a whole
-- witness. Recognises the specific shapes this module's inverse FDecls build
-- (IRConst/IRIf/IRConstruct TgLeft or TgRight/IRLetIn); anything else falls back to a
-- shallow runtime OpIsAny check on the whole subexpression (safe: OpIsAny only
-- misses ANY nested below the top level, under-approximating "any-tainted",
-- which only affects which side 'mergeWitnessValue' prefers -- its OpEq guard
-- independently catches a genuine structural mismatch either way).
irRuntimeContainsAny :: IRExpr -> IRExpr
irRuntimeContainsAny (IRConst v) = if valueContainsAny v then constTrueIR else IRConst (VBool False)
irRuntimeContainsAny (IRIf c t e) = IRIf c (irRuntimeContainsAny t) (irRuntimeContainsAny e)
irRuntimeContainsAny (IRConstruct TgLeft [a]) = irRuntimeContainsAny a
irRuntimeContainsAny (IRConstruct TgRight [a]) = irRuntimeContainsAny a
irRuntimeContainsAny (IRLetIn n v b) = IRLetIn n v (irRuntimeContainsAny b)
irRuntimeContainsAny e = IRUnaryOp OpIsAny e

-- | Substitutes every occurrence of the IR variable @n@ with @val@. Not
-- capture-avoiding -- fine here, where it is only ever used to eliminate the
-- single free variable of a small inverse-witness template built from a
-- globally-unique "astN" chain name, never shadowed by a nested binder.
substIRVar :: String -> IRExpr -> IRExpr -> IRExpr
substIRVar n val = irMap (\e -> case e of { IRVar n' | n' == n -> val; _ -> e })

-- | Guards are Bool-valued IR over the sample and deterministic scope; a world
-- contributes only when all guards hold. The factors are independent
-- probability results multiplied into the world's measure ('prodP': dims
-- and branch counts add) -- each one the residue of a subtree that
-- 'transportDirect' inverted through a field constructor, compiled with the
-- bound variable fixed at its witness (see 'residueFactor'), or an x-free
-- subtree drawing fresh randomness (see 'worldFactorFree'). They are
-- evaluated under the world's guards, never before them.
data WWorld = WWorld [IRExpr] WSet [WFactor]

-- | A world factor: a result, plus bindings its fields read. A residue
-- factor's block and an x-free factor's are each a whole sub-inference (the
-- latter often itself a set-witness world sum), so each is bound ONCE and its
-- fields project that variable ('unpackResult'): folding it into each of the
-- four fields copied it four times per nesting level, which made a nested
-- fresh draw's unoptimized IR grow 4^depth (23MB for a two-level fuzz program)
-- and its optimized compile 6x slower. 'measureWorld' and
-- 'measurePlanWorlds' emit the bindings under the world's guards.
--
-- A factor carried by several worlds ('intersectW', 'intersectPlanW',
-- 'planAddFactor') is still emitted once per world: binding it once above the
-- worlds would evaluate it outside their guards, and is part of the
-- world-grouping design in task budget-zero-exponential-in-nested-enum-ifs.
--
-- 'WMass' is the other kind of factor: a pre-measured dim-0 mass, already in
-- the ambient semiring, multiplied into the world's constraint mass with no
-- bookkeeping of its own (no dimension, no branch count, never impossible by
-- itself). It is what the plan engine's value grouping collapses a group of
-- same-value worlds into (see 'planGroupValues'); the set-witness engine
-- builds none.
data WFactor = WFactor (Open PResult)
             | WMass IRExpr

addGuard :: IRExpr -> WWorld -> WWorld
addGuard g (WWorld gs s fs) = WWorld (g:gs) s fs

intersectW :: WWorld -> WWorld -> WWorld
intersectW (WWorld g1 s1 f1) (WWorld g2 s2 f2) =
  let (g3, s3) = intersectSet s1 s2 in WWorld (g1 ++ g2 ++ g3) s3 (f1 ++ f2)

-- Two constraints on the SAME draw. Point-point must agree: the compatibility
-- guard is a single 'OpEq' on the whole, undecomposed values -- deliberately
-- NOT computed field-by-field. 'OpEq' is already deep, VAny-wildcard-aware in
-- the interpreter, but only where VAny is *nested inside* a container
-- comparison (IRInterpreter.hs's cmp: 'VTuple'/'VEither' cases treat a nested
-- VAny as a wildcard); a *bare* top-level VAny compares False against
-- anything (the `(VAny, _) -> False` / `(_, VAny) -> False` fallback). Calling
-- OpEq on a decomposed leaf (e.g. comparing a recovered field directly against
-- a bare `IRConst VAny` placeholder) would hit that fallback and wrongly
-- reject an otherwise-valid world -- so the guard stays a single check at this
-- level, and only the VALUE selection ('mergeWitnessValue') recurses.
intersectSet :: WSet -> WSet -> ([IRExpr], WSet)
intersectSet WFull s = ([], s)
intersectSet s WFull = ([], s)
intersectSet WEmpty _ = ([], WEmpty)
intersectSet _ WEmpty = ([], WEmpty)
intersectSet (WChoice c a b) s = distributeChoice c (intersectSet a s) (intersectSet b s)
intersectSet s (WChoice c a b) = distributeChoice c (intersectSet s a) (intersectSet s b)
-- (s minus p) meet t is (s meet t) minus p: intersect first, then remove the
-- point from whatever came out ('exceptPoint').
intersectSet (WExcept s p) t = let (g1, st) = intersectSet s t
                                   (g2, r)  = exceptPoint p st
                               in (g1 ++ g2, r)
intersectSet t (WExcept s p) = let (g1, ts) = intersectSet t s
                                   (g2, r)  = exceptPoint p ts
                               in (g1 ++ g2, r)
-- A point that is the bare marginal wildcard at runtime (the witness recovered
-- from an ANY slot: @fromRight@ of @Right ANY@) constrains nothing, so the
-- other point alone survives ('mergeWitnessValue' already picks it); the bare
-- 'OpEq' answered False there and dropped the world, so
-- @draw x = .. in if x == 1 then right x else left ()@ at @Right ANY@ was
-- impossible (task materialization-budget-zero-observe-any-wrong).
intersectSet (WPoint p1 c1) (WPoint p2 c2) =
  ([tolerateAny p1 (tolerateAny p2 (IROp OpEq p1 p2))], WPoint (mergeWitnessValue p1 p2) (IROp OpMult c1 c2))
intersectSet (WPoint p c) (WInterval lo hi) = pointInInterval p c lo hi
intersectSet (WInterval lo hi) (WPoint p c) = pointInInterval p c lo hi
intersectSet (WInterval lo1 hi1) (WInterval lo2 hi2) =
  ([], WInterval (maxWBound lo1 lo2) (minWBound hi1 hi2))

-- | Remove the point @p@ from a set, simplifying where the result is again a
-- plain set. Removing a point from a point is a disequality guard on the
-- remaining one -- the same undecomposed 'OpEq' 'intersectSet' uses for two
-- points, and wildcard-aware for the same reason: a nested 'VAny' in @p@ (a
-- constructor test's @Foo ANY@) matches every value of that constructor, which
-- is exactly the set being removed. A marginal-wildcard remaining point
-- constrains nothing, so there the result is the point's full set minus @p@,
-- decided at runtime as in 'pointInInterval'. Everything else keeps the
-- 'WExcept' and leaves the subtraction to 'measureSet'.
exceptPoint :: IRExpr -> WSet -> ([IRExpr], WSet)
exceptPoint _ WEmpty = ([], WEmpty)
-- A remaining point that is itself only partly known -- a constructor test's
-- @C ANY@ -- is a set, not a point, and removing a point from it leaves the
-- rest of it: @C ANY@ minus @C 7@ is every @C@ but @C 7@. The disequality
-- guard read the two as equal and dropped the whole world (@if isC x then (if
-- d x == 7 then 1 else 0) else 0@ lost P(C 1) from p(0); found with
-- fuzz-admission-oracle-bugs item 9). That shape keeps the subtraction, of the
-- two points' meet, for 'measureSet' (whose membership guard checks they
-- meet at all).
exceptPoint p (WPoint q c)
  | staticallyPartial q = ([], WExcept (WPoint q c) (mergeWitnessValue q p))
exceptPoint p (WPoint q c) =
  ( [tolerateAny q (notIR (IROp OpEq q p))]
  , WChoice (IRUnaryOp OpIsAny q) (WExcept (WPoint q c) p) (WPoint q c) )
exceptPoint p (WChoice c a b) = distributeChoice c (exceptPoint p a) (exceptPoint p b)
exceptPoint p s = ([], WExcept s p)

-- | A point constraint meeting an interval one. The point normally wins (it is
-- the strictly smaller set), guarded by membership -- but when the point is the
-- marginal wildcard at runtime it constrains nothing, and the intersection is
-- the interval alone: @p(Right ANY)@ on a truncated Normal must answer the
-- CDF mass of the truncation interval (dim 0), not a density at an unknown
-- point. Which of the two it is cannot be decided at compile time, hence the
-- 'WChoice'; the membership guards are made wildcard-tolerant to match, so the
-- comparison that would crash on a 'VAny' operand is never reached.
pointInInterval :: IRExpr -> IRExpr -> WBound -> WBound -> ([IRExpr], WSet)
pointInInterval p c lo hi =
  ( [tolerateAny p g | g <- boundGuards p lo hi]
  , WChoice (IRUnaryOp OpIsAny p) (WInterval lo hi) (WPoint p c) )

-- | @g@, but automatically satisfied when @p@ is the marginal wildcard.
-- Spelled as a nested 'IRIf', never 'orIR': both operands of an IR boolean op
-- are evaluated, and @g@ is exactly the comparison that errors on a 'VAny'
-- operand (the same rule 'equalityGuard' and 'impossibleWhen' follow).
tolerateAny :: IRExpr -> IRExpr -> IRExpr
tolerateAny p g = IRIf (IRUnaryOp OpIsAny p) constTrueIR g

-- | Lifts an intersection performed separately on each side of a 'WChoice'
-- back into one. The two sides' guard lists are conjoined branch-locally --
-- again as nested 'IRIf', so a guard still protects the ones after it, the
-- property 'guardP' relies on at the world level.
distributeChoice :: IRExpr -> ([IRExpr], WSet) -> ([IRExpr], WSet) -> ([IRExpr], WSet)
distributeChoice c (ga, sa) (gb, sb) = ([IRIf c (conjIR ga) (conjIR gb)], WChoice c sa sb)
  where conjIR = foldr (\g acc -> IRIf g acc constFalseIR) constTrueIR

-- | Picks, field-by-field, whichever side of two witnesses for the same
-- variable is not ANY-tainted (checked fresh via 'irRuntimeContainsAny' at
-- each position, since informativeness can differ per field of a composite
-- witness -- e.g. one side recovers only a tuple's first field via fst's
-- inverse, the other only its second via snd's). Recurses through
-- @IRConstruct TgTuple@ so such complementary partial witnesses combine into
-- a single fully concrete value instead of one silently overriding the other
-- -- mirrors the equivalent merge already used on the ordinary, non-set-witness
-- point-inversion path, ForwardChaining.hs's 'mergeExpr2' @IRConstruct
-- TgTuple@/VAny cases.
-- Compatibility is 'intersectSet's job (a single guard on the whole value,
-- not per field -- see there for why); this function never rejects, only
-- chooses.
mergeWitnessValue :: IRExpr -> IRExpr -> IRExpr
mergeWitnessValue p1 p2 = mergeWitnessFields (exposeConstructIR p1) (exposeConstructIR p2)

-- | 'mergeWitnessValue' on witnesses whose tuples are syntactic. A witness
-- read through a structural wrapper (@fst (e, 0.0)@) is a projection of a
-- let-bound tuple instead, which the runtime pick below took whole over the
-- sibling's complementary field (task
-- fst-of-pair-wrapper-loses-structured-draw-constraint), hence
-- 'exposeConstructIR' first.
mergeWitnessFields :: IRExpr -> IRExpr -> IRExpr
mergeWitnessFields (IRConstruct TgTuple [a1, b1]) (IRConstruct TgTuple [a2, b2]) =
  IRConstruct TgTuple [mergeWitnessFields a1 a2, mergeWitnessFields b1 b2]
-- A user-ADT constructor, field by field, as a tuple: @isDCons ds@ witnesses
-- @DCons ANY ANY@, @dig ds * 3 == 21@ witnesses @DCons 7 ANY@, and taking the
-- first whole (it is no wildcard at its root) answered P(DCons) with the digit
-- never constrained (fuzz-admission-oracle-bugs item 9). A witness built
-- under let-bindings (an inverse's own temporaries) is merged under them;
-- chain-named binders are unique, so nothing is captured.
mergeWitnessFields (IRLetIn n v b) p2 = IRLetIn n v (mergeWitnessFields b p2)
mergeWitnessFields p1 (IRLetIn n v b) = IRLetIn n v (mergeWitnessFields p1 b)
mergeWitnessFields p1 p2
  | Just (c1, fs1) <- ctorSpineIR p1, Just (c2, fs2) <- ctorSpineIR p2
  , c1 == c2, length fs1 == length fs2 =
  foldl IRApply (IRVar c1) (zipWith mergeWitnessFields fs1 fs2)
-- A bare wildcard on the second side is the least informative witness of all,
-- so the first wins even when it is only partly known: @isRight m@ witnesses
-- @Right ANY@, @right m@ at @Right ANY@ witnesses a bare @ANY@, and taking the
-- latter measured the draw at a sentinel (a type error in its @isLeft@).
mergeWitnessFields p1 p2 = IRIf (IRUnaryOp OpIsAny p2) p1 (IRIf (irRuntimeContainsAny p1) p2 p1)

-- | A witness built with a wildcard inside a constructor (not at its root):
-- statically a set of values rather than one.
staticallyPartial :: IRExpr -> Bool
staticallyPartial (IRLetIn _ _ b) = staticallyPartial b
staticallyPartial (IRConstruct TgTuple fs) = any anyOrPartial fs
staticallyPartial e | Just (_, fs) <- ctorSpineIR e = any anyOrPartial fs
staticallyPartial _ = False

anyOrPartial :: IRExpr -> Bool
anyOrPartial (IRConst VAny) = True
anyOrPartial e = staticallyPartial e

-- | A saturated user-ADT constructor application in the IR: the constructor's
-- (capitalised) name applied to its fields.
ctorSpineIR :: IRExpr -> Maybe (String, [IRExpr])
ctorSpineIR e = go e []
  where go (IRApply f x) acc = go f (x : acc)
        go (IRVar c@(h:_)) acc@(_:_) | isUpper h = Just (c, acc)
        go _ _ = Nothing

-- Membership guards of a point against interval bounds. Every interval is
-- closed, @[lo, hi]@: for a continuous variable strictness has measure zero,
-- and the closed form gives boundary queries like p(0) for |Normal| the
-- density instead of an arbitrary 0; a strict comparison on an Int is closed
-- by moving its bound one step inward ('comparisonWorlds'), and 'measureSet'
-- counts the atom at a closed lower end.
boundGuards :: IRExpr -> WBound -> WBound -> [IRExpr]
boundGuards p lo hi =
     [IRUnaryOp OpNot (IROp OpLessThan p e) | WFinite e <- [lo]]
  ++ [IRUnaryOp OpNot (IROp OpGreaterThan p e) | WFinite e <- [hi]]
  ++ [IRConst (VBool False) | WPosInf <- [lo]]
  ++ [IRConst (VBool False) | WNegInf <- [hi]]

maxWBound :: WBound -> WBound -> WBound
maxWBound WNegInf b = b
maxWBound b WNegInf = b
maxWBound WPosInf _ = WPosInf
maxWBound _ WPosInf = WPosInf
maxWBound (WFinite a) (WFinite b) = WFinite (IRIf (IROp OpGreaterThan a b) a b)

minWBound :: WBound -> WBound -> WBound
minWBound WPosInf b = b
minWBound b WPosInf = b
minWBound WNegInf _ = WNegInf
minWBound _ WNegInf = WNegInf
minWBound (WFinite a) (WFinite b) = WFinite (IRIf (IROp OpLessThan a b) a b)

-- | Bool-valued IR: is @val@ (a deterministic value) inside the target set?
-- The point case is the wildcard-aware 'equalityGuard', not the static one:
-- the point of a target set is a projection of the query sample, so a
-- marginal wildcard can sit in it at any depth (@p((ANY, 0.3))@ against an
-- x-free arm @(0.0, 0.0)@), where a static float comparison errors and a
-- static discrete one silently answers False; a wildcard slot constrains
-- nothing, so the membership holds there, as it does for the interval case
-- through 'tolerateAny'.
memberGuard :: RType -> IRExpr -> WSet -> IRExpr
memberGuard rt val (WPoint p _) = equalityGuard rt p val
memberGuard _ val (WInterval lo hi) = case boundGuards val lo hi of
  [] -> constTrueIR
  gs -> foldr1 (IROp OpAnd) gs
memberGuard _ _ WFull  = constTrueIR
memberGuard _ _ WEmpty = IRConst (VBool False)
memberGuard rt val (WChoice c a b) = IRIf c (memberGuard rt val a) (memberGuard rt val b)
-- Nested 'IRIf', not 'OpAnd', so the disequality is only reached once
-- membership of the underlying set has held; a wildcard @val@ constrains
-- nothing and is a member, as in the other cases.
memberGuard rt val (WExcept s p) =
  IRIf (memberGuard rt val s)
       (tolerateAny val (notIR (equalityGuard rt p val)))
       (IRConst (VBool False))

subtreeCNs :: Expr -> [ChainName]
subtreeCNs e = chainName (getTypeInfo e) : concatMap subtreeCNs (getSubExprs e)

subtreeHasOcc :: [ChainName] -> Expr -> Bool
subtreeHasOcc occs e = let cns = subtreeCNs e in any (`elem` cns) occs

-- | Entry point of the fallback, called from the probabilistic Apply arm after
-- 'toInvExprMaybe' failed. Builds the constraint worlds for the observation and
-- measures them against the bound distribution @v@.
setWitnessApply :: CompilerMetadata -> Bool -> RType -> Binding -> Maybe String -> IRExpr -> CompilerMonad PResult
setWitnessApply meta0 cumulative rt binding planDiag sample = do
  let sr = semiringOf meta0
  let Binding{bindHead = l, bindArg = v, bindLambda = lResolvedCN} = binding
  let userVar = case l of Expr _ (Lambda n _) -> n; _ -> bindVar binding
  let refuseSW why = refuse lResolvedCN $ init $ unlines $
        [ "set-valued witness construction failed for the binding of '" ++ userVar ++ "' (lambda at " ++ lResolvedCN ++ "):"
        , why
        , "No occurrence of the bound variable is point-invertible either (forward"
        , "chaining found no inversion path). See design set-valued-witnesses." ]
        ++ maybe [] (\d ->
             [ "Plan-guided lazy enumeration was applicable but could not compile the body:"
             , d
             , "(design plan-guided-lazy-enumeration)" ]) planDiag
  case rt of
    TArrow _ _ -> refuseSW "the body returns a function."
    _ -> return ()
  -- The worlds are built over the resolved lambda's own body, so it has to
  -- mean in this scope what it means in the callee ('bindScope').
  entered <- enterBindingScope meta0 binding
  (meta, bodyExpr) <- case entered of
    Just e -> return e
    Nothing -> refuseSW ("the lambda's body reads a variable this call site does not bind"
      ++ " (a leading parameter of the callee whose argument is random, or a variable of"
      ++ " a scope the lambda closes over).")
  let occs = bindOccs binding
  let target = if cumulative
        then WInterval WNegInf (WFinite sample)
        else WPoint sample const1
  -- Attempted in its own scope: a failed inversion's bindings are
  -- dropped, and a successful one's are re-emitted unchanged, in order.
  -- A sub-compile inside the inversion that refuses is a refusal of the
  -- inversion as a whole.
  -- An interval is a set of SCALARS: a cumulative query of a structured value
  -- (a list, an Either, an ADT) has no interval to transport, and the
  -- membership guards compared structured values with @<@ -- @head (draw v0 =
  -- Normal in if v0 < -0.575 then [-2] else [4]) < -5@ reached here through
  -- @head@'s inverse as the interval @(-inf, -5 : ANY]@ on the list, and the
  -- constant folder crashed on @[-2] > -5 : ANY@ (task
  -- optimizer-folds-comparison-on-lists). Such a query takes the
  -- no-inverse path below: the cumulative refusal.
  let intervalTarget = case rt of
        TFloat -> True
        TInt   -> True
        TBool  -> True
        _      -> False
  worldsM <- if cumulative && not intervalTarget then return Nothing else
    scoped (invertToWorlds meta occs bodyExpr target) >>= inlineIfJust
  case worldsM of
    -- A cumulative query the engine cannot invert (e.g. the multivariate CDF of
    -- a correlated tuple) is refused like any other shape: only the integrate
    -- variant goes, so the probability variant of the same program is
    -- unaffected (it used to be a runtime IRError for exactly that reason,
    -- before a static refusal was an absent variant rather than a crash).
    Nothing | cumulative -> refuseSW ("the observation has no set-valued inverse in cumulative mode"
          ++ " (e.g. the multivariate CDF of a correlated tuple).")
    Nothing -> refuseSW ("the observation cannot be propagated onto the bound variable: the body"
      ++ " contains a node that is neither point-invertible, a comparison against a"
      ++ " deterministic bound, an if-then-else case split, a tuple of such parts, nor"
      ++ " deterministic given scope (e.g. it draws fresh randomness).")
    Just worlds -> do
      measured <- mapM (measureWorld meta v) worlds
      -- The worlds partition the observation, so they mix; here (unlike the
      -- IfThenElse mixture) each world really was traversed, so counts sum.
      summed <- case measured of
        -- no worlds can only mean an impossible observation
        []     -> return (impossibleP sr)
        (m:ms) -> foldM (\a b -> mixP sr (IROp OpPlus (rBranches a) (rBranches b)) a b) m ms
      -- Full-ANY marginal short-circuit: guards and transported bounds are not
      -- ANY-aware, but the marginal of the whole observation is simply 1.
      if cumulative
        then return summed
        else return (zipResult (\anyVal e -> IRIf (IRUnaryOp OpIsAny sample) anyVal e)
                       (mass (srOne sr)) summed)

-- | Measure one world against the bound distribution. The measure is compiled
-- in its own scope and kept under the world's guards, so bindings whose
-- evaluation is only valid when the guards hold are not hoisted past them.
measureWorld :: CompilerMetadata -> Expr -> WWorld -> CompilerMonad PResult
measureWorld meta v (WWorld guards set factors) = do
  let sr = semiringOf meta
  setO <- scoped (measureSet meta v set)
  -- The set's measure and the residue factors are independent: the product
  -- rule, exactly as the point-witness path's body-factor fold applies it.
  let factorOs = [o | WFactor o <- factors]
  let world = foldl (prodP sr) <$> setO <*> sequenceA factorOs
  -- A world whose guards fail is not part of the observation at all.
  if all openIsEmpty factorOs
    -- The set measure's own bindings, under the guards: inline in the one
    -- field that reads them, else bound once ('guardedResult'). Re-wrapped
    -- around every field, they were copied up to four times per world.
    then guardedResult sr "world" guards world
    -- Factor bindings are read by several fields, so the world's result is
    -- packed and bound once, under the guards ('closeResult'), rather than
    -- copying the bindings into each field. The set measure's own bindings
    -- join them in that one block instead of being wrapped per field.
    else closeResult sr "world" guards world

measureSet :: CompilerMetadata -> Expr -> WSet -> CompilerMonad PResult
measureSet meta v (WPoint p cov) = do
  -- change-of-variables correction only for continuous results, mirroring the
  -- point-witness path
  scaleCoV (semiringOf meta) False cov <$> toIRInference meta False v p
-- The interval is closed, @[lo, hi]@, as 'boundGuards' tests membership. For a
-- continuous variable that is @CDF(hi) - CDF(lo)@, below. An Int variable has
-- an atom at @lo@ that belongs to the set: 'measureIntInterval'.
measureSet meta v (WInterval lo hi)
  | rType (getTypeInfo v) == TInt = measureIntInterval meta v lo hi
measureSet meta v (WInterval lo hi) = do
  let sr = semiringOf meta
  (cdfHi, bcHi) <- cdfAtBound meta v hi
  (cdfLo, bcLo) <- cdfAtBound meta v lo
  -- The CDF difference, let-bound because both the measure and its
  -- impossibility flag read it, and it is two full inference compiles. An
  -- empty runtime intersection shows up as a non-positive linear difference.
  -- In log space the difference ('measureDiffSR') is only defined for a
  -- non-empty interval -- the log of a negative number is not a probability,
  -- and Python's math.log raises on it -- so there the emptiness test reads
  -- the two (let-bound) CDF values instead, and the difference is taken only
  -- under it.
  diffVar <- mkVariable "ivl_mass"
  nonEmpty <- if srLogSpace sr
    then do
      hiVar <- mkVariable "cdf_hi"
      loVar <- mkVariable "cdf_lo"
      let nonEmpty = IROp OpGreaterThan (IRVar hiVar) (IRVar loVar)
      setVariables [ (hiVar, cdfHi), (loVar, cdfLo)
                   , (diffVar, IRIf nonEmpty (measureDiffSR sr (IRVar hiVar) (IRVar loVar)) (srZero sr)) ]
      return nonEmpty
    else do
      setVariables [(diffVar, measureDiffSR sr cdfHi cdfLo)]
      return (IROp OpGreaterThan (IRVar diffVar) (srZero sr))
  let diff = IRVar diffVar
  let clamped = IRIf nonEmpty diff (srZero sr)
  let bc = case (hi, lo) of
        (WFinite _, _) -> bcHi
        (_, WFinite _) -> bcLo
        _              -> const1
  -- An interval that came out empty at runtime carries no possibility.
  return (impossibleWhen (notIR nonEmpty)
            (mkPResult (sealP clamped) dim0 bc constFalseIR))
measureSet meta _ WFull  = return (mass (srOne (semiringOf meta)))
measureSet meta _ WEmpty = return (impossibleP (semiringOf meta))
-- The set's measure minus the removed point's, where the point lies in the
-- set at all (otherwise nothing was removed: the subtrahend is impossible and
-- 'mixWith' drops it). The subtraction is 'mixSubP''s, so dimensions decide
-- it: a continuous set is a mass and the point a density, and the mass wins
-- untouched -- a single point of a continuous variable has measure zero; a
-- discrete point is a mass at the same dim and is subtracted. This is the one
-- rule the InjF 'hasAnyExcept' combinator and the 'IfThenElse' complement also
-- follow, so the letfree and let-bound spellings of a program agree. The
-- point is measured with no change-of-variables factor: when it matters (a
-- density), 'mixWith' discards it anyway. Both operands are compiled in their
-- own scope, the point's under its membership guard, which is what
-- keeps a density at a point outside an interval from being evaluated.
--
-- Both operands of the subtraction are compiled 'unpruned' (see there: a
-- pruned subtrahend inflates the difference). The complement of a point in the
-- whole domain -- the only shape the 'VAnyExcept' sentinel used to express --
-- is measured exactly as that sentinel was ('toIRInference''s
-- marginal-minus-point split). A proper subset minus a point subtracts the
-- point's measure from the set's, both in the ambient semiring like every
-- other world measure.
measureSet meta v (WExcept WFull p) = do
  let metaSub = unpruned meta
  anyRes    <- anyMarginal metaSub False v
  exceptRes <- toIRInferenceSave metaSub False v p
  mixSubP (semiringOf meta) (rBranches exceptRes) anyRes exceptRes
measureSet meta v (WExcept s p) = do
  let metaSub = unpruned meta
  sRes <- scopedMeasureSet metaSub v s
  let rt = rType (getTypeInfo v)
  ptO <- scoped (measureSet metaSub v (WPoint p const1))
  ptRes <- guardedResult (semiringOf meta) "except_pt" [memberGuard rt p s] ptO
  mixSubP (semiringOf meta) (rBranches sRes) sRes ptRes
-- Each side is measured in its own scope and keeps its own bindings, so
-- the untaken side's work sits under the selecting 'IRIf' rather than being
-- hoisted in front of it -- the same reason 'measureWorld' scopes a world's
-- measure under its guards. It matters here: the point side evaluates a
-- density at the witness value, which is precisely the 'VAny' this choice
-- exists to avoid touching.
--
-- Where a side's bindings are read by more than one field, the choice is bound
-- once as a packed result instead of folding them into every field: a side
-- that is itself a set-witness compile (the x-free factor of
-- @draw x = Normal in if x < 0.0 then (draw y = ...) else 2.0@ measures the
-- inner draw on its point side) was copied four times per nesting level, and
-- the -O0 IR grew ~9x per level (task slow-fuzz-seed-findings-2026-10-06,
-- SharedDrawInvariants seed 825059). The binding still selects with the same
-- 'IRIf', so only the taken side is evaluated; it lands in the caller's
-- scope, which every caller keeps under its own guards.
-- The bound closure ('closeNullExcept') decides only whether a point query at
-- the bound is a member; the set's measure is the interval minus the point's,
-- which is the interval's own for a continuous point. Measuring it once, from
-- the excepted side, keeps one CDF difference rather than two.
measureSet meta v s@(WChoice _ _ b) | isBoundClosure s = measureSet meta v b
measureSet meta v (WChoice c a b) = do
  oa <- scoped (measureSet meta v a)
  ob <- scoped (measureSet meta v b)
  let readers o = length (filter (openReads o) (resultFields (openValue o)))
  -- At most one reading field per side: each side's block goes inline into
  -- the one field that reads it, which copies nothing.
  if readers oa <= 1 && readers ob <= 1
    -- unsafeDistributeBlock: each side's block has at most one reader, so it
    -- is placed once, not copied.
    then return (zipResult (IRIf c) (unsafeDistributeBlock oa) (unsafeDistributeBlock ob))
    else do
      w <- mkVariable "choice"
      setVariables [(w, IRIf c (closeExpr oa packResult) (closeExpr ob packResult))]
      return (unpackResult w)
  where resultFields r = [unP (rProb r), rDim r, rBranches r, rImposs r]

-- | 'measureSet' in its own scope, its bindings re-attached to the
-- result: inline in the one field that reads them, else bound once
-- ('guardedResult' with no guards) rather than copied into every field.
scopedMeasureSet :: CompilerMetadata -> Expr -> WSet -> CompilerMonad PResult
scopedMeasureSet meta v s = do
  o <- scoped (measureSet meta v s)
  guardedResult (semiringOf meta) "scoped_set" [] o

cdfAtBound :: CompilerMetadata -> Expr -> WBound -> CompilerMonad (IRExpr, IRExpr)
cdfAtBound meta _ WNegInf = return (srZero (semiringOf meta), const1)
cdfAtBound meta _ WPosInf = return (srOne (semiringOf meta), const1)
cdfAtBound meta v (WFinite e) = do
  -- An interval's mass is a CDF difference, so both bounds are 'unpruned'.
  res <- toIRInference (unpruned meta) True v e
  return (unP (rProb res), rBranches res)

-- | The measure of the closed interval @[lo, hi]@ of an Int variable: @P(v <=
-- hi)@ minus @P(v <= lo - 1)@, the endpoints being integers
-- ('comparisonWorlds'). Measuring @CDF(hi) - CDF(lo)@ as the continuous case
-- does is @(lo, hi]@ and drops the atom at @lo@ (task
-- set-witness-int-comparison-boundary-non-strict).
--
-- The two CDFs are whole results, subtracted by 'mixSubP', not raw numbers.
-- An Int variable can hold an atom whose weight is a density: @if x == 0.0
-- then 0 else 2@ with @x@ a Normal, where @x == 0.0@ answers the density at
-- 0 at dim 1. Its CDF at 1 is that density, at dim 1, and @[2, inf]@ is
-- the mass 1 minus a density, which is the mass. The raw difference read the
-- density as a mass and answered 0.601 there. An unbounded end contributes
-- the certain mass (above) or nothing (below; 'mixWith' drops an impossible
-- subtrahend).
--
-- As in the continuous case, an empty interval is impossible: statically for
-- an infinite end on the wrong side, by a bounds test when both ends are
-- finite (the CDFs are evaluated only under it, so log space never takes the
-- log of a negative difference), and when the measure comes out a zero mass.
measureIntInterval :: CompilerMetadata -> Expr -> WBound -> WBound -> CompilerMonad PResult
measureIntInterval meta _ WPosInf _ = return (impossibleP (semiringOf meta))
measureIntInterval meta _ _ WNegInf = return (impossibleP (semiringOf meta))
measureIntInterval meta v lo hi = do
  let sr = semiringOf meta
  let cdfAt e = toIRInference (unpruned meta) True v e
  o <- scoped $ do
    hiRes <- case hi of
      WFinite e -> cdfAt e
      _         -> return (mass (srOne sr))
    loRes <- case lo of
      WFinite e -> cdfAt (IROp OpSub e (IRConst (VInt 1)))
      _         -> return (impossibleP sr)
    let bc = case (hi, lo) of
          (WFinite _, _) -> rBranches hiRes
          (_, WFinite _) -> rBranches loRes
          _              -> const1
    diff <- mixSubP sr bc hiRes loRes
    pVar <- mkVariable "ivl_mass"
    dVar <- mkVariable "ivl_dim"
    setVariables [(pVar, unP (rProb diff)), (dVar, rDim diff)]
    let zeroMass = IRIf (IROp OpEq (IRVar dVar) dim0)
                        (notIR (IROp OpGreaterThan (IRVar pVar) (srZero sr)))
                        constFalseIR
    return (impossibleWhen zeroMass diff { rProb = sealP (IRVar pVar), rDim = IRVar dVar })
  let nonEmpty = [notIR (IROp OpGreaterThan l h) | WFinite l <- [lo], WFinite h <- [hi]]
  closeResult sr "int_ivl" nonEmpty o

-- | Invert the observation @body ∈ target@ into constraint worlds on the bound
-- variable (occurrences @occs@). Nothing when some node on the way is not
-- supported — the caller refuses with a diagnostic.
--
-- Every world it returns is closed under the null-set convention of a
-- continuous variable ('closeNullExcept').
invertToWorlds :: CompilerMetadata -> [ChainName] -> Expr -> WSet -> CompilerMonad (Maybe [WWorld])
invertToWorlds meta occs exprBody target = do
  ws <- invertToWorldsStep meta occs exprBody target
  return (case occurrenceType occs exprBody of
    Just TFloat -> map closeWorld <$> ws
    _           -> ws)
  where closeWorld (WWorld gs s fs) = WWorld gs (closeNullExcept s) fs

-- | The type of the bound variable, read off one of its occurrences.
occurrenceType :: [ChainName] -> Expr -> Maybe RType
occurrenceType occs e = case e of
  Expr ti (Var _) | chainName ti `elem` occs -> Just (rType ti)
  _ -> listToMaybe (mapMaybe (occurrenceType occs) (getSubExprs e))

-- | The null-set convention of a continuous (Float) variable, applied to a
-- constraint set: an interval with one of its own bounds taken out is the
-- interval. Every interval is closed at its bounds ('boundGuards') so that a
-- boundary query answers the density, and removing the bound point is only
-- another spelling of the strict side of the same comparison: @v > 1.0@ is
-- @[1, inf]@ and answers the density at 1, but its negated spelling
-- @not ((v < 1.0) || (v == 1.0))@ came out as @[1, inf]@ minus the point 1
-- and answered impossible there (task
-- null-set-conventions-not-preserved-under-negation). The convention only
-- decides a point query's membership: 'measureSet' measures the closed shape
-- from its excepted side, which for a continuous point is the interval's
-- mass ('mixSubP'). Whether the point is a bound is decided at run time, as a
-- 'WChoice': a bound may be a transported or intersected expression. Like
-- 'boundGuards' it does not ask whether the bound is an atom of a mixed
-- Float variable (@if flip then 1.0 else Normal@), where a closed bound is
-- not a null set (task set-witness-null-set-boundary-conventions).
--
-- A point removed from the inside of an interval, or from the whole domain,
-- stays removed: there it is an event of its own, and @x == 0.0@ meeting the
-- complement of @x == 0.0@ is empty (set-witness/setWitnessContinuousEqualsTwice).
-- Float only: a removed point of a discrete variable is an atom, and a
-- removed point of a composite one may be a whole constructor
-- ('exceptPoint').
--
-- Idempotent: 'invertToWorlds' applies it at every level, so an already
-- closed set is recognised and left alone.
closeNullExcept :: WSet -> WSet
closeNullExcept s | isBoundClosure s = s
closeNullExcept (WExcept s p) = case closeNullExcept s of
  WChoice c a b -> WChoice c (closeNullExcept (WExcept a p)) (closeNullExcept (WExcept b p))
  ivl@(WInterval lo hi) | Just c <- boundTest p lo hi -> WChoice c ivl (WExcept ivl p)
  s' -> WExcept s' p
closeNullExcept (WChoice c a b) = WChoice c (closeNullExcept a) (closeNullExcept b)
closeNullExcept s = s

-- | The shape 'closeNullExcept' builds: an interval, or that interval minus
-- the point @p@ unless @p@ is one of its bounds.
isBoundClosure :: WSet -> Bool
isBoundClosure (WChoice c ivl@(WInterval lo hi) (WExcept ivl' p)) =
  ivl `sameIntervalAs` ivl' && Just c == boundTest p lo hi
isBoundClosure _ = False

-- | Is @p@ one of the interval's finite bounds? Nothing when it has none.
boundTest :: IRExpr -> WBound -> WBound -> Maybe IRExpr
boundTest p lo hi = case [IROp OpEq p e | WFinite e <- [lo, hi]] of
  [] -> Nothing
  ts -> Just (foldr1 (IROp OpOr) ts)

sameIntervalAs :: WSet -> WSet -> Bool
sameIntervalAs (WInterval lo1 hi1) (WInterval lo2 hi2) = sameBound lo1 lo2 && sameBound hi1 hi2
  where sameBound WNegInf WNegInf = True
        sameBound WPosInf WPosInf = True
        sameBound (WFinite a) (WFinite b) = a == b
        sameBound _ _ = False
sameIntervalAs _ _ = False

invertToWorldsStep :: CompilerMetadata -> [ChainName] -> Expr -> WSet -> CompilerMonad (Maybe [WWorld])
invertToWorldsStep meta occs exprBody target
  -- x-free subtree: deterministic given scope reduces to a membership test of
  -- its value against the target; anything else draws fresh randomness, which
  -- is independent of the bound draw and so becomes a factor of the world
  -- ('worldFactorFree', task world-residual-factor-delegation).
  | not (subtreeHasOcc occs exprBody) =
      if pType (getTypeInfo exprBody) == Deterministic
        then do
          bIR <- toIRGenerate meta exprBody
          return (Just [WWorld [memberGuard (rType (getTypeInfo exprBody)) bIR target] WFull []])
        else worldFactorFree meta exprBody target
-- A continuous or discrete @==@ whose bound-variable operand is not the bare
-- occurrence itself (@exp x == 1.0@, @x + 1.0 == 1.0@) is split here, before
-- 'transportDirect' can see it. The point transport would seed forward
-- chaining at the @==@ node, whose inverse on the False polarity is the
-- 'VAnyExcept' sentinel ("any value other than c") -- and every further
-- inverse step on the way down to the bound variable then applies its own
-- arithmetic and applicability guard to that sentinel (@log@, @b > 0@,
-- @b - 1.0@), which is undefined on a set and crashed both the optimizer and
-- the interpreter (task set-witness-exp-equality-guard-vanyexcept-crash).
-- The bare @x == c@ shape needs no inverse step below the sentinel, so it is
-- left on the path it already answers correctly.
invertToWorldsStep meta occs (Expr _ (InjF (Named "eq") [lop, rop])) target@(WPoint _ _)
  | Just (side, other) <- eqOperands
  , not (isBareOcc side) = equalityWorlds meta occs side other target
  where
    eqOperands
      | subtreeHasOcc occs lop && not (subtreeHasOcc occs rop) && pType (getTypeInfo rop) == Deterministic = Just (lop, rop)
      | subtreeHasOcc occs rop && not (subtreeHasOcc occs lop) && pType (getTypeInfo lop) == Deterministic = Just (rop, lop)
      | otherwise = Nothing
    isBareOcc (Expr ti (Var _)) = chainName ti `elem` occs
    isBareOcc _ = False
invertToWorldsStep meta occs exprBody target = do
  direct <- transportDirect meta occs exprBody target
  case direct of
    Just ws -> return (Just ws)
    Nothing -> case exprBody of
      Expr _ (IfThenElse c t e)
        | not (subtreeHasOcc occs c) && pType (getTypeInfo c) == Deterministic -> do
            g <- toIRGenerate meta c
            wsT <- invertToWorlds meta occs t target
            wsE <- invertToWorlds meta occs e target
            case (wsT, wsE) of
              (Just ts, Just es) -> return (Just (map (addGuard g) ts ++ map (addGuard (IRUnaryOp OpNot g)) es))
              _ -> return Nothing
        | otherwise -> do
            -- the condition constrains the same draw: case split and intersect.
            -- An x-free condition that draws fresh randomness takes the same
            -- split: each polarity inverts through the x-free clause into one
            -- unconstrained world carrying P(c = polarity) as its factor
            -- ('worldFactorFree'), so the arms are weighted by the condition's
            -- two masses -- the set-witness twin of 'planFactorBool'.
            cT <- invertToWorlds meta occs c (WPoint constTrueIR const1)
            cF <- invertToWorlds meta occs c (WPoint (IRConst (VBool False)) const1)
            wsT <- invertToWorlds meta occs t target
            wsE <- invertToWorlds meta occs e target
            case (cT, cF, wsT, wsE) of
              (Just cts, Just cfs, Just ts, Just es) ->
                return (Just ([intersectW cw tw | cw <- cts, tw <- ts]
                           ++ [intersectW cw ew | cw <- cfs, ew <- es]))
              _ -> return Nothing
      Expr _ (InjF (Named "lt") [lop, rop]) -> comparisonWorlds meta occs False lop rop target
      Expr _ (InjF (Named "gt") [lop, rop]) -> comparisonWorlds meta occs True lop rop target
      -- Boolean connectives: invert each leaf at both canonical polarities
      -- (via 'invertBoolToWorlds', which is exactly the device the
      -- IfThenElse condition case above already uses on itself), then
      -- recombine. 'and'/'or' observed at their "natural" polarity (and+True,
      -- or+False) are a plain intersection; the other polarity needs the
      -- disjoint decomposition from the task sketch --
      -- not(a&&b) = not(a) or (a&&not(b)), a||b = a or (not(a)&&b) -- so the
      -- two (generally overlapping) sets of worlds are never both measured.
      -- 'not' just swaps which list is which. Mirrors 'planInvert's
      -- "not"/"and"/"or" cases, the plan-guided engine's analogous fold over
      -- (True-worlds, False-worlds) pairs.
      Expr _ (InjF (Named "not") [a]) -> do
        ab <- invertBoolToWorlds meta occs a
        return (case ab of
          Just (at, af) -> Just (boolWorlds target af at)
          Nothing       -> Nothing)
      Expr _ (InjF (Named "and") [a, b]) -> do
        ab <- invertBoolToWorlds meta occs a
        bb <- invertBoolToWorlds meta occs b
        case (ab, bb) of
          (Just (at, af), Just (bt, bf)) ->
            let tw = [intersectW aw bw | aw <- at, bw <- bt]
                fw = af ++ [intersectW aw bw | aw <- at, bw <- bf]
            in return (Just (boolWorlds target tw fw))
          _ -> return Nothing
      Expr _ (InjF (Named "or") [a, b]) -> do
        ab <- invertBoolToWorlds meta occs a
        bb <- invertBoolToWorlds meta occs b
        case (ab, bb) of
          (Just (at, af), Just (bt, bf)) ->
            let tw = at ++ [intersectW aw bw | aw <- af, bw <- bt]
                fw = [intersectW aw bw | aw <- af, bw <- bf]
            in return (Just (boolWorlds target tw fw))
          _ -> return Nothing
      Expr _ (InjF (Named "TCons") [pa, pb]) -> case target of
        WPoint s _ -> do
          wsA <- invertToWorlds meta occs pa (WPoint (IRDestruct AcFst s) const1)
          wsB <- invertToWorlds meta occs pb (WPoint (IRDestruct AcSnd s) const1)
          case (wsA, wsB) of
            (Just as, Just bs) -> return (Just [intersectW a b | a <- as, b <- bs])
            _ -> return Nothing
        -- a multivariate CDF over correlated components is not defined here
        _ -> return Nothing
      -- Nested let (`let y = e in b`, which the parser desugars to this Apply
      -- of a literal lambda): invert in two stages (task
      -- set-witness-nested-let-classifier). Every structural case above only
      -- fires when it sits DIRECTLY under the bound let, so an intermediate
      -- named binding between the random source and the comparison that
      -- constrains it -- `let x = Normal in let y = x + 1.0 in if y > 0.0 ...`,
      -- even the trivial rename `let y = x in ...` -- used to fall to the
      -- catch-all. The occurrence of x sits in `e`, so `e` is never x-free and
      -- the deterministic-given-scope admission cannot apply; the fix is to
      -- invert THROUGH the binding rather than to look past it.
      -- An inner binding the body reads once, with no binder on the way
      -- ('readOnceInPlace'), where x is in the body (with or without `e`):
      -- the read has the value's own law, so the body is inverted with the
      -- value in place, as 'worldsShape' walks it (task
      -- dispatch-on-law-certificates). The two-stage inversion below keeps
      -- the case of x in `e` alone.
      Expr _ (Apply (Expr _ (Lambda y b)) _)
        | subtreeHasOcc occs b, readOnceInPlace y b ->
            invertToWorlds meta occs (enterInPlace exprBody) target
      Expr _ (Apply (Expr lamTI (Lambda y b)) e)
        -- x in `e` only. With x in `b` as well, x-sets from `e` and y-sets
        -- from `b` would have to be mixed in one intersection, and with x in
        -- `b` alone the worlds on `b` would reference the inner binding's
        -- value, which is not in scope where the worlds are measured; both
        -- keep today's refusal.
        | subtreeHasOcc occs e && not (subtreeHasOcc occs b) -> do
            -- The lambda is literal, so its own chain name is the key (no
            -- 'equivalentLambda' resolution of a Var to a top-level function
            -- is involved).
            let occsY = fromMaybe [] (Map.lookup (chainName lamTI) (lambdaVarOccurrences (fcData meta)))
            twoStage <- invertThroughBinding meta occs occsY b e target
            -- Where the two stages do not invert (a body projecting the
            -- bound pair, @draw v = (x, 0.0) in fst v@), a binding read in
            -- place is entered in place, as 'worldsShape' falls back to.
            case twoStage of
              Nothing | readOnceInPlace y b -> invertToWorlds meta occs (enterInPlace exprBody) target
              _ -> return twoStage
      -- A call -- of a named function, a function parameter, a let-bound
      -- lambda -- is the same binding as a @let@ (task
      -- binding-resolver-one-application-rule): the observation is inverted
      -- through the callee's body onto its parameter, then through the
      -- argument onto x. 'callBindingAt' resolves which parameter x reaches
      -- and binds the others.
      Expr _ (Apply _ _) -> do
        cb <- callBindingAt meta occs exprBody
        case cb of
          Nothing -> return Nothing
          Just (meta', occsY, b, e) -> invertThroughBinding meta' occs occsY b e target
      -- A projection of a literal pair is that field, in distribution: the
      -- other field's value is discarded, so its randomness marginalises to
      -- one and its reads of x constrain nothing. Reached only where the
      -- whole subtree did not transport ('transportDirect' has no interval
      -- step through @fst@, and none for several occurrences). An inner
      -- binding read in place that holds the pair is entered first
      -- ('enterInPlace'), as 'worldsShape' does.
      Expr _ (InjF (Named "fst") [p])
        | Expr _ (InjF (Named "TCons") [a, _]) <- enterInPlace p -> invertToWorlds meta occs a target
      Expr _ (InjF (Named "snd") [p])
        | Expr _ (InjF (Named "TCons") [_, b]) <- enterInPlace p -> invertToWorlds meta occs b target
      Expr _ (InjF (Named op) args)
        | op `notElem` structuralInjFs, not (isFieldConstructor (adtDecls meta) op)
        , [a] <- filter (subtreeHasOcc occs) args
        , all (\o -> subtreeHasOcc occs o || pType (getTypeInfo o) == Deterministic) args
        -> invertThroughStep meta occs exprBody a target
      _ -> return Nothing

-- | The InjFs 'invertToWorldsStep' and 'worldsShape' invert structurally
-- rather than as one step of a transport.
structuralInjFs :: [String]
structuralInjFs = ["eq", "lt", "gt", "not", "and", "or", "TCons"]

-- | One InjF step @f (.., a, ..)@ whose operand @a@ alone reads x (@occs@)
-- but does not transport as a whole -- an @if@-mixture, several occurrences
-- -- wrapped in an invertible step: @(if x < 0.0 then 0.0 - x else x) +
-- 0.0@. The step is the binding @let y = a in f (.., y, ..)@ without the
-- @let@: the observation is transported through the step alone, seeded at
-- the node and stopping at @a@ ('transportDirect' with @a@ in the variable's
-- role, so a point picks up the step's change of variables and an interval
-- the step's direction), and each resulting set is the target for inverting
-- @a@ onto x ('invertOntoValue'). Field constructors are not steps here: their
-- inverse consults no sibling field, which a residue factor at a bare
-- occurrence makes up for ('residueFactor'), not at an operand.
invertThroughStep :: CompilerMetadata -> [ChainName] -> Expr -> Expr -> WSet -> CompilerMonad (Maybe [WWorld])
invertThroughStep meta occs stepNode a target = do
  ws <- transportDirect meta [chainName (getTypeInfo a)] stepNode target
  maybe (return Nothing) (invertOntoValue meta occs a) ws

-- | The two-stage inversion through one binding of @y@ to @e@ over body @b@,
-- with x (@occs@) in @e@ only (task set-witness-nested-let-classifier): the
-- observation is inverted onto y's occurrences @occsY@ in @b@, and each
-- resulting y-set is the target for inverting @e@ onto x.
invertThroughBinding :: CompilerMetadata -> [ChainName] -> [ChainName] -> Expr -> Expr -> WSet -> CompilerMonad (Maybe [WWorld])
invertThroughBinding meta occs occsY b e target = do
            -- Stage 1: invert the body onto y, using y's own occurrence list
            -- exactly as 'setWitnessApply' does for the outer variable. Every
            -- structural case -- if-splits, comparisons,
            -- connectives, tuples, multiple occurrences of y -- works here
            -- unchanged; a dead y makes `b` y-free and reduces to the
            -- membership test of a deterministic body.
            wsY <- invertToWorlds meta occsY b target
            maybe (return Nothing) (invertOntoValue meta occs e) wsY

-- | Stage 2 of 'invertThroughBinding': each world's set on the value of @e@
-- (the bound value of an inner binding, or the operand of an 'InjF' step,
-- 'invertThroughStep') becomes the target for inverting @e@ onto x
-- (@occs@).
invertOntoValue :: CompilerMetadata -> [ChainName] -> Expr -> [WWorld] -> CompilerMonad (Maybe [WWorld])
invertOntoValue meta occs e ys = do
                -- Stage 2: each y-set is the target for inverting `e` onto x.
                -- 'invertToWorlds' takes an arbitrary target set, so an
                -- interval on y becomes an interval on x through
                -- 'transportDirect''s existing monotone transport (decreasing
                -- case included) and a point on y through its point transport,
                -- whose change-of-variables factor composes with the one the
                -- y-world already carries (chain rule). Stage-1 guards only
                -- arise from y-free deterministic subtrees or the target, so
                -- they never mention y's value and need no rebinding.
                -- A 'WFull'/'WEmpty' y-set says nothing about y's value, hence
                -- nothing about x's, and `e` is not consulted at all
                -- ('transportDirect' has no case for those targets). A
                -- fresh-randomness `e` is refused where a single let refuses
                -- it: 'transportDirect' finds no seeded inverse through the
                -- extra draw.
                let through gY fY setY = case setY of
                      WFull  -> return (Just [WWorld gY WFull fY])
                      WEmpty -> return (Just [WWorld gY WEmpty fY])
                      -- A runtime choice of y-set -- what every point
                      -- constraint meeting an interval constraint produces
                      -- ('pointInInterval'), i.e. the `if y > 0.0 then right
                      -- y else left ()` shape -- transports side by side.
                      -- Since a LIST of worlds is returned here, the choice
                      -- becomes two mutually exclusive guard groups rather
                      -- than a 'WChoice' on x: a side may transport to
                      -- several worlds, and there is no single 'WSet' to put
                      -- those into. 'guardP' nests a world's guards in list
                      -- order, so this measures the same as 'measureSet''s
                      -- 'IRIf c' over the two sides -- provided the choice
                      -- condition sits AFTER the y-guards (it reads the
                      -- witness value, e.g. @isAny (fromRight s)@, which is
                      -- only safe to evaluate once the applicability guard
                      -- @isRight s@ among them has held) and BEFORE the
                      -- x-guards (whose transport of that same value is only
                      -- meaningful on the chosen side).
                      WChoice c sa sb -> do
                        wa <- through (gY ++ [c]) fY sa
                        wb <- through (gY ++ [notIR c]) fY sb
                        return ((++) <$> wa <*> wb)
                      -- An alias, @y = x@: the y-set is the x-set, whatever
                      -- its shape (a point transport has no case for an
                      -- exclusion set, which an @==@ observed False makes).
                      _ | Expr eTI (Var _) <- e, chainName eTI `elem` occs ->
                            return (Just [WWorld gY setY fY])
                      _ -> do
                        wsX <- invertToWorlds meta occs e setY
                        -- A y-world's residue factors read y at its observed
                        -- value, a function of the sample alone, so they
                        -- carry over to the x-worlds unchanged.
                        return (map (\(WWorld gX setX fX) -> WWorld (gY ++ gX) setX (fY ++ fX)) <$> wsX)
                xs <- forM ys $ \(WWorld gY setY fY) -> through gY fY setY
                -- The y-worlds partition the observation and each one's
                -- x-worlds partition that y-set's preimage, so the result is
                -- their union with guards concatenated -- the same rule the
                -- 'TCons' and if-condition cases use.
                return (concat <$> sequence xs)

-- | The binding a set-witness traversal enters at a call node @node@ whose
-- value x (@occs@) reaches through exactly one argument: the metadata with
-- every other parameter bound (each renamed to a fresh variable let-bound to
-- its argument, which must be deterministic given scope), the bound
-- parameter's occurrences, the callee body, and the argument x flows through.
--
-- A saturated call of a top-level function binds whichever parameter x
-- reaches, in any position. A recursive callee is declined: entering its body
-- would meet the call again, and the traversal would not terminate. Any other
-- callee is resolved as one application ('resolveBinding') and taken when its
-- body is meaningful in this scope and x is in the argument only.
callBindingAt :: CompilerMetadata -> [ChainName] -> Expr -> CompilerMonad (Maybe (CompilerMetadata, [ChainName], Expr, Expr))
callBindingAt meta occs callNode
  | (Expr _ (Var f), args@(_:_)) <- flattenApplySpine callNode
  , Just decl <- lookup f fs
  , let lams = lambdaSpine decl
  , length lams == length args
  , not (isRecursiveFunction (compilingProgram meta) f)
  , [k] <- [ i | (i, a) <- zip [0 :: Int ..] args, subtreeHasOcc occs a ]
  , and [ pType (getTypeInfo a) == Deterministic | (i, a) <- zip [0..] args, i /= k ]
  = do
      let calleeBody = finalBody decl
          (lamK, pK) = lams !! k
          others = [ (p, a) | (i, (_, p), a) <- zip3 [0..] lams args, i /= k ]
      renames <- forM others $ \(p, a) -> do
        fresh <- mkVariable p
        aIR <- toIRGenerate meta a
        setVariables [(fresh, aIR)]
        return (p, fresh, rType (getTypeInfo a))
      let meta' = bindRenamed meta [ (fresh, rty, a) | ((_, a), (_, fresh, rty)) <- zip others renames ]
          freshNames = [ fresh | (_, fresh, _) <- renames ]
          calleeBody' = reinferRecovered meta' freshNames
                    (foldr (\(p, fresh, _) -> renameFreeVar p fresh) calleeBody renames)
          occsK = fromMaybe [] (Map.lookup lamK (lambdaVarOccurrences (fcData meta)))
      -- A later parameter of the same name shadows this one in the body.
      if pK `elem` [ p | (_, p) <- drop (k + 1) lams ] then return Nothing
        else return (Just (meta', occsK, calleeBody', args !! k))
  -- A function parameter bound to a lambda this compile can see.
  | Expr _ (Apply (Expr _ (Var g)) e) <- callNode
  , Just (Expr lamTI (Lambda y lamBody)) <- lookup g (boundLambdas meta)
  , readsOnlyScope meta [y] lamBody
  = return (Just (meta, fromMaybe [] (Map.lookup (chainName lamTI) (lambdaVarOccurrences (fcData meta))), lamBody, e))
  | Expr _ (Apply l e) <- callNode
  , isJust (Map.lookup (chainName (getTypeInfo l)) (chainNameInfo (fcData meta)))
  , Just (_, LambdaInfo{}, _) <- findEquivalentExpression (fcData meta) (chainName (getTypeInfo l))
  , not (subtreeHasOcc occs l)
  , let b = resolveBinding meta l e
  , bindInline b
  = return (Just (meta, bindOccs b, bindBody b, e))
  | otherwise = return Nothing
  where
    fs = functions (compilingProgram meta)
    lambdaSpine (Expr ti (Lambda p b)) = (chainName ti, p) : lambdaSpine b
    lambdaSpine _ = []
    finalBody (Expr _ (Lambda _ b)) = finalBody b
    finalBody e = e

-- | Point/interval transport of a whole subtree onto its single occurrence of
-- the bound variable, via forward chaining seeded at the subtree root. Only
-- fires for exactly one occurrence: with several, a point inversion through
-- one of them would silently drop the others' constraints — the structural
-- cases above split those instead.
--
-- One occurrence is not enough for the transport to carry the whole
-- observation, though. Every step of the inverse path consumes its sibling
-- operands as premises (`x + c` is inverted as `s - c`), EXCEPT a field
-- constructor's: the deconstructing inverse of `(x, e)` is `fst s`, and `e`
-- is never looked at -- so `(x, 1.0)` observed at `(0.7, 0.0)` transported
-- to `x = 0.7` with full density, and `(s, Normal)` lost the sibling's
-- density altogether (task set-witness-transport-drops-sibling-field-
-- constraint). A spine that crosses a field constructor therefore also
-- carries the subtree's residue as a world factor: the subtree compiled
-- against the same target with the bound variable fixed at its witness
-- ('residueFactor'), which is the point-witness path's body-factor fold
-- applied per world. For a residue that is deterministic given the witness
-- that factor is the missing consistency indicator (dim 0); for one that
-- draws fresh randomness it is the sibling's own density (dims add). The
-- factor is omitted where no field constructor (or call, 'isNamedCallNode')
-- is crossed, because there
-- the inverse path already consumed every sibling and the indicator would
-- be an always-true tautology on every transported subtree in the corpus.
transportDirect :: CompilerMetadata -> [ChainName] -> Expr -> WSet -> CompilerMonad (Maybe [WWorld])
transportDirect meta occs exprBody target = case filter (`elem` subtreeCNs exprBody) occs of
  [occ] -> case target of
    WPoint s c0 -> case toSeededInvExpr (fcData meta) (adtDecls meta) bodyCN occ of
      Nothing -> return Nothing
      Just InvChain{invValue = g0, invCoV = cov0, invGuard = guard0, invReadsAny = ra0} -> do
        g     <- pruneDeadLetIns <$> materializeAnchors meta g0
        cov   <- pruneDeadLetIns <$> materializeAnchors meta cov0
        guard <- pruneDeadLetIns <$> materializeAnchors meta guard0
        ra    <- pruneDeadLetIns <$> materializeAnchors meta ra0
        let applyTo e arg = IRApply (IRLambda bodyCN e) arg
        -- A step of the chain reading a marginal wildcard ('invReadsAny'):
        -- @x + 0.0@ observed at ANY. The step has no value to compute -- its
        -- arithmetic on the wildcard was a raw type error (@Minus (VAny, 0.0)@,
        -- or the comparison of a condition evaluated at the witness) -- and
        -- the observation says nothing about the bound variable through this
        -- occurrence: the set is 'WFull', as the bare @x@ in the same slot
        -- recovers the wildcard itself, and no guard, value or change of
        -- variables of the chain is evaluated on that side. The world's
        -- domain guard holds there, as the point-witness fold's does
        -- ('pointInvert'). Task any-slot-through-injf-inverse-reaches-condition.
        -- Decided statically where the target is a literal (an if's
        -- canonical True/False target): no wildcard there, and the set keeps
        -- the shape its consumers match on.
        let readsAny = case foldWildcardTest (substIRVar bodyCN s ra) of
              IRConst (VBool False) -> Nothing
              r -> Just r
            unlessAny e = maybe e (\r -> IRIf r constTrueIR e) readsAny
            wildcardSide set = maybe set (\r -> WChoice r WFull set) readsAny
            wildValue rt v = maybe v (\r -> IRIf r (IRConst (anyOfType rt)) v) readsAny
        -- The inversion may pass through a deconstructing InjF (e.g.
        -- fromLeft/fromRight) only applicable on one arm; fold that as an
        -- extra world guard so measureWorld zeroes this world instead of
        -- evaluating the (crashing on the wrong arm) point value -- see
        -- observe-partials-umbrella N1b.
        -- Substitute eagerly (rather than leaving an IRApply/IRLambda shell
        -- for the interpreter to beta-reduce at runtime) so the witness value
        -- is a genuinely literal expression -- e.g. @IRConstruct TgTuple
        -- [IRDestruct AcFst sample, IRConst VAny]@ rather than that same tree hidden behind an
        -- application -- for 'mergeWitnessValue' (see 'intersectSet') to
        -- pattern-match on directly when this witness is later intersected
        -- with another occurrence's.
        let value = substIRVar bodyCN s g
        factors <- case pathToCN occ exprBody of
          Just spine@(_:_)
            | any (\n -> isFieldCtorNode meta n || isNamedCallNode n || letHidesField meta n) (init spine)
            , Expr occTI (Var boundName) <- last spine -> do
                f <- residueFactor meta exprBody boundName (rType occTI) (wildValue (rType occTI) value) s
                return [f]
          _ -> return []
        -- A path through an '==' (or constructor test) observed False
        -- recovers "any value but this one" as a 'VAnyExcept' sentinel.
        -- 'witnessSet' turns the shapes it recognises into an exclusion set;
        -- one it does not stays a point world, which measured the sentinel as
        -- a point (@w@ through @draw v = w in v == 1@ at False answered 0).
        -- That transport is declined: the structural cases invert through
        -- the binding instead.
        --
        -- The residue factor is the subtree compiled with the bound variable
        -- fixed at 'value', so it, too, is only defined where the witness is
        -- a point. With an exclusion set on the other side, it bound the
        -- variable to the sentinel itself, which no backend can render
        -- (@draw v = Normal in if True then (0.0, v == 1.0) else (0.0, True)@;
        -- task slow-fuzz-seed-findings-2026-10-06, BackendsAgree seed 801831).
        -- Measuring the set against a residue would take the complement of a
        -- product, which 'equalityWorlds' declines for the same reason.
        case witnessSet value (IROp OpMult c0 (applyTo cov s)) of
          WPoint v _ | hasAnyExceptExpr v -> return Nothing
          _ | not (null factors), hasAnyExceptExpr value -> return Nothing
          set -> return (Just [WWorld [unlessAny (applyTo guard s)] (wildcardSide set) factors])
    WInterval lo hi -> case toSeededMonotoneInvExpr (fcData meta) (adtDecls meta) bodyCN occ of
      Nothing -> return Nothing
      Just (g0, dir) -> do
        g <- pruneDeadLetIns <$> materializeAnchors meta g0
        let tr (WFinite e) = WFinite (IRApply (IRLambda bodyCN g) e)
            tr b = b
        -- a decreasing inverse swaps the endpoints, infinities included
        let flipInf WNegInf = WPosInf
            flipInf WPosInf = WNegInf
            flipInf b = b
        let (lo', hi') = case dir of
              MonInc -> (tr lo, tr hi)
              MonDec -> (flipInf (tr hi), flipInf (tr lo))
        -- No residue factor: the monotone table has no field-constructor
        -- step, so an interval never transports through one.
        return (Just [WWorld [] (WInterval lo' hi') []])
    _ -> return Nothing
  _ -> return Nothing
  where bodyCN = chainName (getTypeInfo exprBody)

-- | Folds a wildcard test ('invReadsAny' applied to a target) as far as its
-- literals decide it: 'OpIsAny' of a constant, a projection of a constant
-- tuple, an 'IRIf' on a constant, a let of a constant.
foldWildcardTest :: IRExpr -> IRExpr
foldWildcardTest = pruneDeadLetIns . irMap step
  where
    step e = case e of
      IRUnaryOp OpIsAny (IRConst v) -> IRConst (VBool (isHole v))
      IRDestruct AcFst (IRConst (VTuple a _)) -> IRConst a
      IRDestruct AcSnd (IRConst (VTuple _ b)) -> IRConst b
      IRIf (IRConst (VBool b)) t f -> if b then t else f
      IRLetIn n _ b@(IRConst _) | not (freeInIR n b) -> b
      -- A constant side operand (@==@'s compared value) is let-bound.
      IRLetIn n c@(IRConst _) b -> foldWildcardTest (substIRVar n c b)
      _ -> e
    isHole VAny = True
    isHole (VList AnyList) = True
    isHole _ = False

-- | The nodes from @e@'s root down to (and including) the node carrying chain
-- name @cn@, root first; Nothing when no node in @e@ carries it.
pathToCN :: ChainName -> Expr -> Maybe [Expr]
pathToCN cn e
  | chainName (getTypeInfo e) == cn = Just [e]
  | otherwise = listToMaybe (mapMaybe (fmap (e :) . pathToCN cn) (getSubExprs e))

-- | Is this node a multi-field constructor application (tuple, cons, user
-- ADT constructor)? These are the InjFs whose inverse for one field is
-- deconstructing -- it reads the sample's projection and consults no sibling
-- field -- so they are exactly the steps a point transport can pass through
-- while dropping constraints ('transportDirect').
isFieldCtorNode :: CompilerMetadata -> Expr -> Bool
isFieldCtorNode meta (Expr _ (InjF (Named n) _)) = isFieldConstructor (adtDecls meta) n
isFieldCtorNode _ _ = False

-- | A @let@ (an application of a lambda in place) whose bound variable reaches a
-- field constructor in its body. A spine down to an occurrence in the bound
-- value is inverted through that body by forward chaining, which crosses its
-- field constructors just as a syntactic one would: @draw y = x in (y, y +
-- 1.0)@ is inverted onto @x@ as @fst s@, and the second field was dropped
-- (found once a named helper with such a body reached this engine, task
-- binding-resolver-one-application-rule).
letHidesField :: CompilerMetadata -> Expr -> Bool
letHidesField meta (Expr _ (Apply (Expr _ (Lambda y b)) _)) =
  occursUnderFieldCtor (adtDecls meta) y b || any isNamedCallNode (universeExpr b)
  where universeExpr e = e : concatMap universeExpr (getSubExprs e)
letHidesField _ _ = False

-- | An application whose callee is not a literal lambda: a call of a named (or
-- otherwise resolved) function. Forward chaining inverts through such a call
-- by a per-invocation tagged copy of the callee's body, which crosses that
-- body's field constructors just as a syntactic one would -- `h x` with
-- `h x = (x, 1.0)` is inverted as `fst s` -- so a spine through one carries
-- the same residue factor (task named-function-list-head-witness-not-recovered).
isNamedCallNode :: Expr -> Bool
isNamedCallNode (Expr _ (Apply (Expr _ (Lambda {})) _)) = False
isNamedCallNode (Expr _ (Apply _ _)) = True
isNamedCallNode _ = False

-- | The residue factor of a transported subtree: @subtree@ compiled as an
-- ordinary point observation against @target@, with the bound variable
-- @boundName@ fixed at its transported witness @value@. The variable is
-- re-typed 'Deterministic' for dispatch ('reinferRecovered', as the
-- point-witness fold does for the recovered variable) and bound by an
-- 'IRLetIn' around the compiled block, so the block is self-contained: its
-- floated bindings stay under that binding (they may read it, and evaluation
-- is strict), and the result can be multiplied into a world's measure
-- anywhere under the world's guards. The block is the factor's one binding
-- and its fields project that variable, like 'worldFactorFree''s factor:
-- 'measureWorld' emits it once, under the world's guards. Unpacked inline, each
-- of the four fields carried its own copy of the block, which compounds through
-- a residue whose subtree holds another field constructor of a witnessed let
-- (task presult-unbound-block-copied-per-field).
residueFactor :: CompilerMetadata -> Expr -> String -> RType -> IRExpr -> IRExpr -> CompilerMonad WFactor
residueFactor meta subtree boundName boundRT value target = do
  let recovered = boundName : recoveredVars meta
  let retyped = reinferRecovered meta recovered subtree
  let fMeta = recoverVars [boundName] meta { typeEnv = (boundName, (boundRT, False)) : typeEnv meta }
  block <- scoped (toIRInference fMeta False retyped target) <&> generateLetInBlock fMeta
  fv <- mkVariable "residue_factor"
  return (WFactor (openWith [(fv, IRLetIn boundName value block)] (unpackResult fv)))

-- | An x-free subtree that draws fresh randomness, measured as a factor of an
-- otherwise unconstrained world (task world-residual-factor-delegation). It
-- mentions no occurrence of the bound variable, and every random draw in SPLL
-- is a syntactic leaf, so it is independent of the bound draw: inside a world
-- it contributes an independent factor, the product rule the point-witness
-- body-factor fold and 'residueFactor' already apply ('measureWorld' folds it
-- in with 'prodP'; dims and branch counts add).
--
-- "Measure the subtree against the target set" is exactly what 'measureSet'
-- does for the bound distribution, so it is reused with the subtree in that
-- role: a point is the subtree's density or mass there (with the target's
-- change-of-variables factor, which is not 1 when the target is a nested
-- let's transported y-point), an interval its CDF difference (both bounds
-- unpruned), 'WFull' certainty and a 'WChoice' either side at runtime. It
-- runs in its own scope folded into a self-contained block, so the
-- factor is evaluated under the world's guards and never hoisted past them.
--
-- Two refusals, both answering Nothing (the caller's refusal, or the runtime
-- 'IRError' of a cumulative query):
--
-- * An interval target on a non-scalar subtree: its CDF would be a
--   multivariate one, which nothing provides.
-- * A subtree reading a random local of the ambient scope -- an enclosing
--   eager @draw@ is ONE draw shared by every use, so the subtree would not be
--   independent of the bound draw's other readers. The same local,
--   conservative check the plan engine's factors make ('planFactorExternals').
worldFactorFree :: CompilerMetadata -> Expr -> WSet -> CompilerMonad (Maybe [WWorld])
worldFactorFree meta sub target
  | not (null (planFactorExternals (typeEnv meta) (recoveredVars meta) sub)) = return Nothing
  | hasInterval target && not (isScalar (rType (getTypeInfo sub))) = return Nothing
  | otherwise = do
      block <- scoped (measureSet meta sub (wildcardTolerant target)) <&> generateLetInBlock meta
      fv <- mkVariable "xfree_factor"
      return (Just [WWorld [] WFull [WFactor (openWith [(fv, block)] (unpackResult fv))]])
  where
    hasInterval (WInterval _ _) = True
    hasInterval (WChoice _ a b) = hasInterval a || hasInterval b
    hasInterval (WExcept s _) = hasInterval s
    hasInterval _ = False
    -- A point target is a projection of the query sample, so it can be the
    -- marginal wildcard at runtime (the @ANY@ of @p((-2.0, ANY))@ reaching the
    -- x-free @exp Uniform@ of @(h1, exp Uniform)@). The subtree is measured by
    -- 'toIRInference', whose inverse steps apply arithmetic to their sample
    -- and are not wildcard-safe below the top level ('toIRInferenceSave'
    -- guards only there), so a wildcard point would reach @log ANY@. A
    -- wildcard constrains nothing: the factor is the subtree's marginal, a
    -- certain world ('WFull'). The runtime choice keeps the density side under
    -- its own 'IRIf' ('measureSet''s 'WChoice' scopes each side), which is
    -- also what keeps batched mode, whose world guards are eager selects,
    -- from evaluating it on an @ANY@ bucket.
    wildcardTolerant (WPoint p c) = WChoice (IRUnaryOp OpIsAny p) WFull (WPoint p c)
    wildcardTolerant s = s
    isScalar TFloat = True
    isScalar TInt = True
    isScalar _ = False

-- | Combine the canonical (outcome-True, outcome-False) worlds of a
-- Bool-valued node against the actual target: True-worlds apply when the
-- target requires True, False-worlds when it requires False -- exactly
-- 'comparisonWorlds's original inline construction, now shared with the
-- boolean-connective cases of 'invertToWorlds'.
--
-- A literal polarity target -- the canonical targets 'invertBoolToWorlds'
-- inverts an @if@'s condition at -- selects its side statically. The other
-- side's worlds used to be kept behind a guard that is always False, and
-- they were still compiled: every arm factor of an @if@ nested under a draw
-- was built twice per level (task slow-fuzz-seed-findings-2026-10-06).
boolWorlds :: WSet -> [WWorld] -> [WWorld] -> [WWorld]
boolWorlds (WPoint (IRConst (VBool b)) _) ts fs = if b then ts else fs
boolWorlds target ts fs =
     map (addGuard (memberGuard TBool constTrueIR target)) ts
  ++ map (addGuard (memberGuard TBool (IRConst (VBool False)) target)) fs

-- | (worlds where @e@ observes True, worlds where it observes False), for a
-- Bool-valued node reached while inverting a boolean connective. Reuses
-- 'invertToWorlds' itself at each canonical polarity target -- the same
-- device the 'IfThenElse' case above already uses to invert its own
-- condition.
invertBoolToWorlds :: CompilerMetadata -> [ChainName] -> Expr -> CompilerMonad (Maybe ([WWorld], [WWorld]))
invertBoolToWorlds meta occs e = do
  wsT <- invertToWorlds meta occs e (WPoint constTrueIR const1)
  wsF <- invertToWorlds meta occs e (WPoint (IRConst (VBool False)) const1)
  return ((,) <$> wsT <*> wsF)

-- | Worlds of a comparison node: the side carrying the bound variable is
-- confined to a half-line whose direction depends on the observed boolean;
-- the other side must be deterministic.
comparisonWorlds :: CompilerMetadata -> [ChainName] -> Bool -> Expr -> Expr -> WSet -> CompilerMonad (Maybe [WWorld])
comparisonWorlds meta occs isGT lop rop target
  | subtreeHasOcc occs lop && not (subtreeHasOcc occs rop) && pType (getTypeInfo rop) == Deterministic = do
      b <- toIRGenerate meta rop
      splitOn lop b False
  | subtreeHasOcc occs rop && not (subtreeHasOcc occs lop) && pType (getTypeInfo lop) == Deterministic = do
      b <- toIRGenerate meta lop
      splitOn rop b True
  | otherwise = return Nothing
  where
    -- With the bound-variable side on the LEFT of `<`, True means side < bound;
    -- each of `>` and the side being on the right flips the direction.
    --
    -- Every interval is closed, @[lo, hi]@ (see 'boundGuards' and
    -- 'measureSet'), so a strict comparison on an Int side moves its bound one
    -- step inward: @side < b@ True is @[-inf, b - 1]@ and False @[b, inf]@,
    -- @side > b@ True is @[b + 1, inf]@ and False @[-inf, b]@. The bound has
    -- the side's type (@lt@/@gt@ are @a -> a -> Bool@), and the monotone
    -- transport onto the bound variable keeps an Int side Int with integer
    -- endpoints (its Int steps are @plusI@/@negI@ only). A continuous side
    -- keeps @b@ on both halves: the boundary point has measure zero, and the
    -- non-strict guards answer a boundary query with the density (task
    -- set-witness-int-comparison-boundary-non-strict).
    splitOn side b flipped = do
      let discrete = rType (getTypeInfo side) == TInt
          step op = if discrete then IROp op b (IRConst (VInt 1)) else b
          -- (side below b, side at or above b) and (side at or below b, side above b)
          ltT = WInterval WNegInf (WFinite (step OpSub))
          ltF = WInterval (WFinite b) WPosInf
          gtT = WInterval (WFinite (step OpPlus)) WPosInf
          gtF = WInterval WNegInf (WFinite b)
      let (setT, setF) = if isGT /= flipped then (gtT, gtF) else (ltT, ltF)
      wsT <- invertToWorlds meta occs side setT
      wsF <- invertToWorlds meta occs side setF
      return (boolWorlds target <$> wsT <*> wsF)

-- | The constraint set a transported witness value stands for. Normally the
-- point itself; but a seeded @==@ or constructor-test inverse observed on its
-- False polarity yields the 'VAnyExcept' sentinel -- bare, or still inside the
-- 'IRIf' on the observed Bool that selects it ('anyExceptSampleShape') -- and
-- that is the complement of a point, not a point, so it becomes a 'WExcept'
-- (a runtime 'WChoice' where the polarity is still an 'IRIf'). Its peeled
-- bindings are re-wrapped around every piece that may read them.
witnessSet :: IRExpr -> IRExpr -> WSet
witnessSet value cov = case anyExceptSampleShape value of
  Nothing -> WPoint value cov
  Just (binds, shape) ->
    let wrap = generateLetInExpr binds
    in case shape of
      Left ex -> WExcept WFull (wrap ex)
      Right (IRConst (VBool b), isPosAny, non, ex)
        | b == isPosAny -> WExcept WFull (wrap ex)
        | otherwise     -> WPoint (wrap non) cov
      -- The polarity is the observed Bool, which a marginal query can leave
      -- as the wildcard: it then constrains nothing, and branching on it was
      -- the interpreter's "Condition is not a boolean: VAny" (@draw v =
      -- Normal in if Uniform < 0.5 then (0.0, v == 1.0) else (1.0, True)@ at
      -- @(0.0, ANY)@; task slow-fuzz-seed-findings-2026-10-06).
      Right (cond, isPosAny, non, ex) ->
        let exceptSide = WExcept WFull (wrap ex)
            pointSide  = WPoint (wrap non) cov
            byPolarity = if isPosAny then WChoice (wrap cond) exceptSide pointSide
                                     else WChoice (wrap cond) pointSide exceptSide
        in WChoice (IRUnaryOp OpIsAny (wrap cond)) WFull byPolarity

-- | Worlds of an @==@ node against a deterministic operand @other@ (value
-- @b@), the bound variable reaching @side@ through at least one inverse step.
-- The True outcome is @side@ observed at the point @b@, inverted onto the
-- bound variable like any point target -- the witness @x_b@, its
-- applicability guard @g@ (is @b@ in @side@'s image at all?) and its
-- change-of-variables factor. The False outcome is the complement of that
-- point, transported as a complement rather than as a point: where @g@ holds
-- it is "any value but @x_b@" -- @'WExcept' 'WFull' x_b@ on the bound variable
-- itself, measured as the marginal minus the excepted point (so a continuous
-- variable answers mass 1, a discrete one @1 - p(x_b)@) -- and where @g@
-- fails no value of the bound variable produces @b@, so the False outcome is
-- certain ('WFull'). The complement therefore never meets a forward
-- function's inverse. Mirrors the
-- plan engine's 'contEqWorlds', whose False outcome is likewise the full
-- world minus the point.
--
-- The complement is only taken of a single plain point world: a residue
-- factor or a split into several worlds would need the complement of a
-- product or a union, which this does not attempt (answering Nothing, the
-- engine's refusal, rather than a wrong number).
equalityWorlds :: CompilerMetadata -> [ChainName] -> Expr -> Expr -> WSet -> CompilerMonad (Maybe [WWorld])
equalityWorlds meta occs side other target = do
  b <- toIRGenerate meta other
  wsT <- invertToWorlds meta occs side (WPoint b const1)
  return $ case wsT of
    -- A transport that may read a wildcard target ('transportDirect') wraps
    -- its point in that runtime choice; @b@ is a deterministic value, not a
    -- query's wildcard, so the point is what it constrains.
    Just ts@[WWorld gs set []] | Just xb <- plainPoint set ->
      -- nested 'IRIf', not 'OpAnd': a guard protects the ones after it
      let g = foldr (\gd acc -> IRIf gd acc constFalseIR) constTrueIR gs
          fs = [ WWorld [g] (WExcept WFull xb) []
               , WWorld [notIR g] WFull [] ]
      in Just (boolWorlds target ts fs)
    _ -> Nothing
  where
    plainPoint (WPoint xb _) = Just xb
    plainPoint (WChoice _ WFull (WPoint xb _)) = Just xb
    plainPoint _ = Nothing

-- ===== Plan-guided lazy enumeration (design plan-guided-lazy-enumeration, M1) =====
--
-- When the bound variable of a probabilistic let is the structured output of a
-- neural network (an argument that is a ReadNN whose declaration yields a
-- PartitionPlan), the NN's distribution over that value is fully factorized
-- per plan slot -- softmax regions for enums and constructor flags, (mu,
-- sigma) pairs for continuous leaves -- and the plan is depth-unrolled, hence
-- finite. So instead of materializing the argument's (possibly astronomically
-- large) discrete support into an enumerated sum, the observation is inverted into
-- worlds whose constraints live on individual plan LEAVES: each world maps
-- constrained leaf regions to their still-allowed logit slots (with optional
-- per-slot runtime guards) and is measured as the product of the constrained
-- regions' masses, read directly from the raw logit vector. Leaves untouched
-- by a world contribute their full marginal of 1 (the same principle as the
-- witnessed-inference ANY guard), which is also what makes plans with
-- continuous leaves safe here as long as the body never constrains them.
--
-- Milestone 1 scope: constraints on discrete leaves only -- bodies are inline
-- predicate expressions built from field accessors (fst/snd/ADT fields),
-- is<Ctor> tests, ==/</> against deterministic values, boolean connectives,
-- and if splits. Milestone 2 adds user-function application: a call whose
-- arguments are plan slices (accessor chains) or deterministic values is
-- specialized -- its body is traversed under a fresh parameter frame --
-- with specializations memoized by (body, plan offsets, det args) and a
-- strict-plan-descent stack guard for termination; recursion bottoms out
-- where the depth-unrolled plan prunes the recursive constructors (their
-- branch worlds become unsatisfiable and the branch is never traversed).
-- Value-valued plan-dependent expressions (counting folds compared against
-- deterministic bounds) enumerate as (value, world) pairs via
-- 'planEnumValues'. Anything the traversal cannot handle makes this dispatch
-- decline (Left), and the caller falls through to the set-witness fallback,
-- whose refusal diagnostic then names the unsupported node.

-- | A reference into the neural argument's PartitionPlan: the sub-plan
-- denoting an expression's value plus that sub-plan's flat logit offset.
data PlanRef = PlanRef PartitionPlan Int

-- | Constraint on one leaf REGION of the plan, identified by the flat offset
-- of its first logit (regions are always constrained as a whole, so the base
-- offset is a unique key). 'PLeafCon' constrains a discrete region (a
-- Discretes region or an ADT constructor-flag region): allowed slots are
-- (relative index, guard) pairs; a slot contributes its logit's mass only
-- when its Bool-valued guard holds, and an empty slot list is an
-- unsatisfiable constraint (the world measures 0). Milestone 3 adds
-- constraints on Continuous leaves (mu = vec[base], sigma = vec[base+1]):
-- 'PLeafIvl' confines the leaf to an interval, measured as a Gaussian CDF
-- difference (mass, dim 0); 'PLeafPt' pins it to a point, measured as the
-- leaf's density times the |change-of-variables| factor (dim 1), under
-- membership guards accumulated from intersected intervals.
--
-- 'PLeafEq' (task per-value-neural-equality-unrolled-sum) is a 'PLeafCon' in
-- disguise: a discrete region over the contiguous Int domain @[lo .. hi]@
-- (slot @i@ holding value @lo + i@) constrained to equal (@True@) or differ
-- from (@False@) the run-time value @x@, a variable or an accessor chain over
-- one. Its last field is that same constraint spelled as per-slot guards,
-- which is what it becomes the moment it meets another constraint on its
-- region ('expandLeafEq'). Left alone it is measured as one indexed read
-- @raw[x - lo]@ under a range guard (or that read's complement) instead of a
-- V-term guarded sum: the difference between O(1) and O(V) per evaluation,
-- and O(V) against O(V^2) for a per-value query over the domain.
data PLeafCon = PLeafCon Int [(Int, IRExpr)]
              | PLeafIvl Int WBound WBound
              | PLeafPt  Int IRExpr IRExpr [IRExpr]
              | PLeafEq  Int Int Int IRExpr Bool [(Int, IRExpr)]

plcBase :: PLeafCon -> Int
plcBase (PLeafCon b _)    = b
plcBase (PLeafIvl b _ _)  = b
plcBase (PLeafPt b _ _ _) = b
plcBase (PLeafEq b _ _ _ _ _) = b

-- | A 'PLeafEq' as the per-slot 'PLeafCon' it stands for; anything else
-- unchanged.
expandLeafEq :: PLeafCon -> PLeafCon
expandLeafEq (PLeafEq b _ _ _ _ slots) = PLeafCon b slots
expandLeafEq c = c

-- | The constraint "the discrete leaf at @off@, over @vals@, equals (or, with
-- @pol@ False, differs from) @x@", given as its per-slot guards @slots@: a
-- 'PLeafEq' where the domain is a contiguous Int range and @x@ is cheap to
-- read three times, else the 'PLeafCon' of those guards.
discreteEqCon :: Int -> [Value] -> IRExpr -> Bool -> [(Int, IRExpr)] -> PLeafCon
discreteEqCon off vals x pol slots
  | simpleRead x
  , (lo : _) <- ints
  , length ints == length vals
  , ints == [lo .. lo + length ints - 1] = PLeafEq off lo (lo + length ints - 1) x pol slots
  | otherwise = PLeafCon off slots
  where
    ints = [ k | VInt k <- vals ]
    simpleRead (IRVar _)        = True
    simpleRead (IRDestruct _ e) = simpleRead e
    simpleRead _                = False

-- | A guarded conjunction of per-leaf constraints; the plan-leaf analogue of
-- 'WWorld'. Contributes (product of constrained leaf masses) when all guards
-- hold, else 0. 'pwPairs' (milestone 3) are pairwise couplings between two
-- continuous leaves: (a, b) constrains leaf@a > leaf@b, measured in closed
-- form via the difference Gaussian. A world may couple each continuous leaf
-- at most once, and a coupled leaf may carry no other constraint -- anything
-- beyond that is an orthant probability, which the language excludes
-- (checked in 'pwOverCoupled'; design plan-guided-lazy-enumeration M3).
-- 'pwFactors' holds the world's factors, of the same 'WFactor' type as
-- 'WWorld''s and of two kinds. A 'WMass' (milestone 4) is a pre-measured
-- multiplicative mass contribution: the summed mass of a collapsed value
-- group for the DP path-counting worlds (see 'planGroupValues') -- a group of
-- same-value worlds is merged into one world with empty constraints and this
-- factor, so counting folds stay O(depth) instead of 2^depth. A 'WFactor'
-- (task plan-free-stochastic-subtree-not-factorized) carries a whole
-- independent sub-inference, the plan analogue of 'WWorld''s residue factors:
-- a subtree of the body that mentions no plan-bound variable is independent
-- of everything the plan constrains, so the joint factorizes and the subtree
-- can be measured by the ordinary probability compiler and multiplied in
-- ('prodP': dims and branch counts add) -- a full 'PResult', so it may carry
-- its own dimension.
-- 'pwBaked' (task plan-flat-sum-over-product-exponential) lists the leaf
-- regions (by base offset) whose mass a value group has folded into a
-- 'WMass': they are no longer visible as constraints, so the world must
-- never meet another constraint on them -- that would count their mass twice.
-- 'pwClash' records that it did ('intersectPlanW', 'addSpecCons'); a clashing
-- world's mass is wrong, and 'planWitnessApply' then redoes the traversal
-- without grouping.
data PlanWorld = PlanWorld { pwGuards :: [IRExpr], pwCons :: [PLeafCon], pwPairs :: [(Int, Int)], pwFactors :: [WFactor], pwBaked :: [Int], pwClash :: Bool }

-- | An unguarded world from leaf constraints alone.
pw1 :: [PLeafCon] -> PlanWorld
pw1 cs = PlanWorld [] cs [] [] [] False

-- | The unconstrained world @pw1 []@: no guards, constraints or factors.
planWorldTrivial :: PlanWorld -> Bool
planWorldTrivial (PlanWorld g c p rs b _) = null g && null c && null p && null rs && null b

-- | A world's independent sub-inference factors, each with the block it
-- reads, bound once ('planFactorFree', 'planFactorBool').
pwSubFactors :: PlanWorld -> [Open PResult]
pwSubFactors w = [ o | WFactor o <- pwFactors w ]

-- | The observation target: the plan-leaf analogue of the point/interval
-- split in 'WSet'. PTUpTo is the cumulative target (body <= sample).
data PTarget = PTPoint IRExpr | PTUpTo IRExpr

-- | Traversal-scope binding of one lambda parameter (milestone 2): the
-- parameter denotes either a slice of the neural argument's plan or a
-- deterministic call-site value. Parameters are identified by the occurrence
-- chain names of their binding lambda (shadowing-aware, via
-- 'lambdaVarOccurrences').
data PlanBinding = PBPlan PlanRef
                 | PBDet String IRExpr  -- ^ parameter name, call-site value

-- | The traversal environment: one entry per parameter in scope. Since callee
-- bodies can only reference their own parameters and top-level names, each
-- specialization replaces the environment with the callee's own frame rather
-- than nesting.
type PlanEnv = [([ChainName], PlanBinding)]

-- | Occurrence chain names bound to plan slices: the "random occurrences" of
-- the traversal. Deterministic parameter occurrences deliberately do not
-- count -- a subtree mentioning only those is deterministic given scope.
planEnvOccs :: PlanEnv -> [ChainName]
planEnvOccs env = concat [cns | (cns, PBPlan _) <- env]

-- | Occurrence chain names bound to call-site deterministic values. These are
-- deliberately NOT plan occurrences, but a subtree mentioning one is not
-- self-contained either: 'planGenDet' compiles it and then rewrites the bare
-- parameter variable to its call-site value. The factorization of a plan-free
-- *stochastic* subtree ('planFactorFree') has no such rewrite available (the
-- parameter can appear anywhere inside a full inference compile, including
-- inside bindings the sub-compile hoists), so it declines such subtrees.
planEnvDetOccs :: PlanEnv -> [ChainName]
planEnvDetOccs env = concat [cns | (cns, PBDet _ _) <- env]

planEnvLookup :: PlanEnv -> ChainName -> Maybe PlanBinding
planEnvLookup env cn = listToMaybe [b | (cns, b) <- env, cn `elem` cns]

-- | Static truth value of a guard built over constants (the canonical
-- polarity targets of 'planInvertBool' produce exactly such guards).
staticBool :: IRExpr -> Maybe Bool
staticBool (IRConst (VBool b)) = Just b
staticBool (IROp OpEq (IRConst a) (IRConst b)) = Just (a == b)
staticBool (IRUnaryOp OpNot e) = not <$> staticBool e
staticBool (IROp OpAnd a b) = (&&) <$> staticBool a <*> staticBool b
staticBool (IROp OpOr  a b) = (||) <$> staticBool a <*> staticBool b
staticBool _ = Nothing

-- | A world is statically unsatisfiable when some constrained leaf region has
-- no allowed slots left, or a guard is statically false. Used to prune
-- zero-mass worlds and, crucially, to gate traversal of if-branches
-- unreachable under the plan's depth unrolling: at the plan's deepest level
-- the recursive constructors are pruned, the branch worlds guarded by them
-- die, and the branch body -- containing the recursive call -- is never
-- traversed. This is the recursion base of the milestone-2 specialization.
pwUnsat :: PlanWorld -> Bool
pwUnsat (PlanWorld gs cons pairs _ _ _) = any conUnsat cons
                                 || any ((== Just False) . staticBool) gs
                                 || any (\(a, b) -> (b, a) `elem` pairs || a == b) pairs
  where
    conUnsat (PLeafCon _ slots)  = null slots
    conUnsat (PLeafIvl _ (WFinite (IRConst (VFloat lo))) (WFinite (IRConst (VFloat hi)))) = lo >= hi
    conUnsat (PLeafPt _ _ _ gs') = any ((== Just False) . staticBool) gs'
    conUnsat _ = False

-- | Milestone-3 refusal rule, kept precise: a world may couple each
-- continuous leaf to at most one other leaf, and a coupled leaf may carry no
-- interval or point constraint of its own. Anything beyond that is a
-- correlated-Gaussian orthant probability, i.e. quadrature the language
-- excludes by design (see "Hard residual" in the design doc). Returns a
-- diagnostic for the first offending world.
pwOverCoupled :: PlanWorld -> Maybe String
pwOverCoupled (PlanWorld _ cons pairs _ _ _)
  | (base:_) <- overCoupled = Just
      ("a world couples the continuous leaf at logit offset " ++ show base
       ++ " to other random leaves more than once (or couples it and also"
       ++ " bounds it); measuring this exactly is an orthant probability,"
       ++ " which is out of scope by design (plan-guided-lazy-enumeration,"
       ++ " milestone 3 refusal rule)")
  | otherwise = Nothing
  where
    coupled = concat [[a, b] | (a, b) <- pairs]
    contCon = [plcBase c | c <- cons, isCont c]
    isCont PLeafCon{} = False
    isCont PLeafEq{}  = False
    isCont _          = True
    overCoupled = [ b | b <- coupled
                      , length (filter (== b) coupled) > 1 || b `elem` contCon ]

-- | Memo key of a user-function specialization: callee body chain name +
-- plan-argument offsets + deterministic arguments. Det args are keyed
-- syntactically on their generated IR (no normalization/constant folding is
-- attempted, so semantically equal but syntactically distinct arguments miss
-- the cache -- costs sharing, never correctness).
type PlanSpecKey = (ChainName, [Int], [String])

-- | Compile-time state of the milestone-2 specialization machinery: memoized
-- specializations (shared world lists; sound because worlds only reference
-- absolute plan offsets, top-level names, and once-bound argument variables),
-- and the active-specialization stack for the termination guard.
data PlanState = PlanState
  { psBoolMemo :: Map.Map PlanSpecKey ([PlanWorld], [PlanWorld])
  , psEnumMemo :: Map.Map PlanSpecKey [(IRExpr, PlanWorld)]
    -- | (callee body CN, sum of plan-argument offsets) per active
    -- specialization: re-entering a body already on the stack without
    -- strictly descending the plan cannot terminate and is declined.
  , psStack    :: [(ChainName, Int)]
    -- | Where the raw logit vectors live in the traversal's flat offset space
    -- ('PlanRaws'): the plan-bound read first, then one entry per nested
    -- neural read the traversal opened ('planOpenBinding'). The value grouping
    -- measures collapsed worlds against them in-flight (milestone 4), so each
    -- is bound before any world reading it is built.
  , psRaws     :: PlanRaws
    -- | The first offset not yet claimed by any read: where the next nested
    -- read's plan is placed.
  , psNextOff  :: Int
    -- | Whether the milestone-4 value grouping ('planGroupValues') may collapse
    -- same-value worlds into a single measured mass. Merging bakes a group's
    -- residual leaf constraints into one mass, so anything else constraining
    -- those leaves would double-count them. The traversal is first run with
    -- this on; merged worlds record what they baked ('pwBaked'), meeting a
    -- baked leaf again marks a clash ('pwClash'), and on a clash
    -- 'planWitnessApply' reruns with it off.
  , psMerge    :: Bool
    -- | Statically known values of the specialization argument variables
    -- ('planResolveApply' binds a non-trivial deterministic call-site argument
    -- to a fresh @spec_arg@ variable). A fold that threads a deterministic
    -- accumulator parameter -- @checksumSum (w+1) (rest ds)@ -- reads that
    -- variable in every per-level value, so without this environment the value
    -- (@spec_arg * d@) never folds to a constant and 'planGroupValues' merges
    -- nothing below the first level (task m4-grouping-for-value-reading-folds).
    -- Consulted only by the grouping's classification and when folding further
    -- argument bindings; the variables themselves are still emitted, so the
    -- generated IR is unchanged wherever grouping was already firing.
  , psDetConsts :: [(String, IRValue)]
    -- | The semiring the worlds are measured in ('semiringOf' the compile):
    -- the value grouping measures collapsed groups mid-traversal.
  , psSemiring :: Semiring
    -- | Whether a constructed value's fields may each be collapsed to one
    -- measured world before they are intersected ('planFieldProduct'), so an
    -- N-field construction costs a sum of the fields' world counts rather
    -- than their product. Like 'psMerge' it bakes leaves ('pwBaked'), and a
    -- clash reruns the traversal with it off (then with 'psMerge' off too).
    -- Off whenever 'psMerge' is.
  , psFactor   :: Bool
    -- | Set once 'planFieldProduct' has collapsed some field: a clashing run
    -- that never factored gains nothing from a rerun with factoring off.
  , psFactored :: Bool
  }

-- | The state a traversal starts from: one read, bound at @nnRaw@, whose plan
-- occupies the first @size@ offsets.
emptyPlanState :: Semiring -> String -> Int -> Bool -> Bool -> PlanState
emptyPlanState sr nnRaw size merge factor = PlanState Map.empty Map.empty [] [(0, nnRaw)] size merge [] sr (merge && factor) False

-- | The raw logit vectors a traversal reads, as (first flat offset, variable)
-- per neural read, ascending. Plan leaves are keyed by a flat offset
-- ('plcBase'), so several independent reads share one offset space by giving
-- each its own disjoint range; their joint is then the product of their
-- leaves' masses, which is exactly what a world's product already computes.
-- A single read is @[(0, nn_raw)]@, and reads exactly what it always did.
type PlanRaws = [(Int, String)]

-- | The logit at flat offset @k@: slot @k - start@ of the read whose range
-- holds it.
planRawRead :: PlanRaws -> Int -> IRExpr
planRawRead raws k = case [ r | r@(start, _) <- raws, start <= k ] of
  -- Invariant, not a refusal (task static-refusals-become-absent-variants): every plan offset lies in some opened read's range.
  [] -> error ("planRawRead: offset " ++ show k ++ " precedes every neural read's range " ++ show raws)
  rs -> let (start, v) = last rs in IRBuiltin BListIndex [IRVar v, IRConst (VInt (k - start))]

-- | The logit for the Int value @x@ of a region starting at flat offset
-- @base@ whose slot 0 holds the value @lo@: 'planRawRead' with a run-time
-- index, @raw[x - lo]@ within the region.
planRawReadAt :: PlanRaws -> Int -> Int -> IRExpr -> IRExpr
planRawReadAt raws base lo x = case [ r | r@(start, _) <- raws, start <= base ] of
  -- Invariant, as in 'planRawRead'.
  [] -> error ("planRawReadAt: offset " ++ show base ++ " precedes every neural read's range " ++ show raws)
  rs -> let (start, v) = last rs
            off = base - start - lo
        in IRBuiltin BListIndex [IRVar v, if off == 0 then x else IROp OpPlus x (IRConst (VInt off))]

-- | Bool IR: does the Int @x@ lie in @[lo .. hi]@?
intInRange :: Int -> Int -> IRExpr -> IRExpr
intInRange lo hi x = IROp OpAnd (IROp OpLessThan (IRConst (VInt (lo - 1))) x)
                              (IROp OpLessThan x (IRConst (VInt (hi + 1))))

-- ('CompilerM', the unapplied form: 'CompilerMonad' would be an unsaturated
-- synonym application here.)
type PlanM a = StateT PlanState CompilerM a

planAddGuard :: IRExpr -> PlanWorld -> PlanWorld
planAddGuard g w = w { pwGuards = g : pwGuards w }

andGuard :: IRExpr -> IRExpr -> IRExpr
andGuard a b | a == constTrueIR = b
             | b == constTrueIR = a
             | otherwise        = IROp OpAnd a b


-- | Intersect two constraints on the same region. Discrete regions keep the
-- slots allowed by both, conjoining their guards. Continuous leaves follow
-- the scalar 'intersectSet' conventions: interval-interval tightens the
-- bounds, a point absorbs an interval as membership guards, and point-point
-- keeps the first (both compute the same value from the same observation --
-- the mergeExpr convention). A region cannot be discrete in one constraint
-- and continuous in another (the plan fixes each region's kind).
intersectLeafCon :: PLeafCon -> PLeafCon -> PLeafCon
intersectLeafCon c@(PLeafEq _ _ _ x p _) (PLeafEq _ _ _ x' p' _)
  | x == x' && p == p' = c
intersectLeafCon c@PLeafEq{} c' = intersectLeafCon (expandLeafEq c) c'
intersectLeafCon c c'@PLeafEq{} = intersectLeafCon c (expandLeafEq c')
intersectLeafCon (PLeafCon b s1) (PLeafCon _ s2) =
  PLeafCon b [ (i, andGuard g1 g2) | (i, g1) <- s1, Just g2 <- [lookup i s2] ]
intersectLeafCon (PLeafIvl b lo1 hi1) (PLeafIvl _ lo2 hi2) =
  PLeafIvl b (maxWBound lo1 lo2) (minWBound hi1 hi2)
intersectLeafCon (PLeafPt b v cov gs) (PLeafIvl _ lo hi) =
  PLeafPt b v cov (gs ++ boundGuards v lo hi)
intersectLeafCon (PLeafIvl _ lo hi) (PLeafPt b v cov gs) =
  PLeafPt b v cov (gs ++ boundGuards v lo hi)
intersectLeafCon p@(PLeafPt {}) (PLeafPt {}) = p
-- Invariant, not a refusal (task static-refusals-become-absent-variants): a leaf region is either discrete or continuous.
intersectLeafCon c c' = error ("plan leaf region at offset " ++ show (plcBase c)
  ++ " is constrained as both discrete and continuous (plan invariant violation): "
  ++ show (isDisc c) ++ " vs " ++ show (isDisc c'))
  where isDisc PLeafCon{} = True
        isDisc PLeafEq{}  = True
        isDisc _          = False

insertLeafCon :: PLeafCon -> [PLeafCon] -> [PLeafCon]
insertLeafCon c [] = [c]
insertLeafCon c (c':cs) | plcBase c == plcBase c' = intersectLeafCon c' c : cs
                        | otherwise               = c' : insertLeafCon c cs

intersectPlanW :: PlanWorld -> PlanWorld -> PlanWorld
intersectPlanW w1@(PlanWorld g1 c1 p1 rs1 b1 x1) w2@(PlanWorld g2 c2 p2 rs2 b2 x2) =
  PlanWorld (g1 ++ g2) (foldl (flip insertLeafCon) c1 c2) (nub (p1 ++ p2)) (rs1 ++ rs2)
            (b1 ++ b2) (x1 || x2 || touchesBaked b1 w2 || touchesBaked b2 w1)

-- | The leaf regions a world reads: its constrained leaves, its pairwise
-- couplings, and the leaves already folded into its factor.
pwLeaves :: PlanWorld -> [Int]
pwLeaves w = map plcBase (pwCons w) ++ concat [[a, b] | (a, b) <- pwPairs w] ++ pwBaked w

-- | Does the world read any of these baked leaf regions? Meeting a baked leaf
-- again is a double count (see 'pwBaked').
touchesBaked :: [Int] -> PlanWorld -> Bool
touchesBaked [] _ = False
touchesBaked bs w = any (`elem` bs) (pwLeaves w)

-- | Cross-intersect two world sets, dropping statically unsatisfiable
-- results. This is what keeps the world count of an if-chain over several
-- recursive predicates in check: cross-terms pinning contradictory scene
-- shapes (e.g. different lengths, via the same constructor-flag region) die
-- here instead of surviving as zero-mass worlds in the generated IR.
liveIntersects :: [PlanWorld] -> [PlanWorld] -> [PlanWorld]
liveIntersects ws1 ws2 = filter (not . pwUnsat) [ intersectPlanW a b | a <- ws1, b <- ws2 ]

-- | Bool-valued IR: is the deterministic value @val@ inside the target?
-- Mirrors the memberGuard / compareValueExpr conventions (approximate
-- equality for floats; False < True for Bool cumulatives).
--
-- A cumulative target recurses structurally exactly as 'compareValueExpr'
-- does: only an ordered scalar is tested with @not (val > s)@; a tuple is the
-- conjunction of its components, an Either matches the arm and recurses into
-- the payload, and a list takes the equality indicator. An ordering op on a
-- composite value means something different in every runtime and @<=@ in
-- none of them (task
-- plan-det-guard-compares-composite-values-with-greater-than).
planDetGuard :: RType -> IRExpr -> PTarget -> IRExpr
planDetGuard rt val (PTPoint s) = equalityGuardStatic rt s val
planDetGuard rt val (PTUpTo s) = planUpToGuard rt val s

-- | 'planDetGuard' on a cumulative target: Bool IR for @val <= s@.
planUpToGuard :: RType -> IRExpr -> IRExpr -> IRExpr
planUpToGuard rt val s = case rt of
  TBool       -> IROp OpOr (IRUnaryOp OpNot val) s
  TFloat      -> scalar
  TInt        -> scalar
  TVarR _     -> scalar
  TUnit       -> constTrueIR
  Tuple ft st -> IROp OpAnd (planUpToGuard ft (IRDestruct AcFst val) (IRDestruct AcFst s))
                            (planUpToGuard st (IRDestruct AcSnd val) (IRDestruct AcSnd s))
  TEither lr rr ->
    IRIf (IRDestruct AcIsLeft val)
      (IRIf (IRDestruct AcIsLeft s) (planUpToGuard lr (IRDestruct AcFromLeft val) (IRDestruct AcFromLeft s)) (IRConst (VBool False)))
      (IRIf (IRDestruct AcIsLeft s) (IRConst (VBool False)) (planUpToGuard rr (IRDestruct AcFromRight val) (IRDestruct AcFromRight s)))
  ListOf _    -> equalityGuardStatic rt s val
  NullList    -> equalityGuardStatic rt s val
  TADT n      -> IRError (adtCdfMessage n)
  TSymbol     -> IRError symbolCdfMessage
  -- Invariant, mirroring 'compareValueExpr': a CDF comparison is only built
  -- for first-order result types.
  _           -> error $ "planDetGuard: cumulative comparison not implemented for type: " ++ show rt
  where scalar = IRUnaryOp OpNot (IROp OpGreaterThan val s)

-- | Combine the canonical (outcome-True, outcome-False) worlds of a
-- Bool-valued node against the actual target, mirroring 'comparisonWorlds'.
-- Statically decidable membership guards (the canonical polarity targets of
-- 'planInvertBool') are folded away here rather than left for the optimizer:
-- the milestone-2 dead-branch gating inspects worlds at compile time, so a
-- world excluded by its polarity must not survive with a False guard.
planBoolWorlds :: PTarget -> [PlanWorld] -> [PlanWorld] -> [PlanWorld]
planBoolWorlds tgt ts fs =
     attach (planDetGuard TBool constTrueIR tgt) ts
  ++ attach (planDetGuard TBool (IRConst (VBool False)) tgt) fs
  where
    attach g ws = case staticBool g of
      Just True  -> ws
      Just False -> []
      Nothing    -> map (planAddGuard g) ws

-- | Short node description for the fall-through diagnostic.
planNodeName :: Expr -> String
planNodeName (Expr _ (InjF (Named n) _)) = "InjF " ++ n
planNodeName (Expr _ (Var n))            = "Var " ++ n
planNodeName (Expr _ (Apply _ _))        = "Apply"
planNodeName (Expr _ (ReadNN n _))       = "ReadNN " ++ n
planNodeName e                    = head (words (show e))

-- | Field bases of an ADTPlan region at offset @off@: for each constructor
-- (in plan order), the flat offset where its field block starts. Mirrors the
-- constrIx arithmetic of AutoNeural.makeProbRec exactly.
adtCtorBases :: Int -> [(String, [PartitionPlan])] -> [Int]
adtCtorBases off ctorPlans = scanl (+) (off + adtFlagSlots ctorPlans) (map (sum . map getSize . snd) ctorPlans)

-- | Worlds constraining an ADT region's constructor flags to the allowed
-- (constructor index, guard) slots, on top of @cons@: the 'PLeafCon' of its
-- flag region. A lone constructor has no flag region ('adtFlagSlots'): its
-- flag is statically 1, so an allowed slot becomes a plain world guard, and
-- no allowed slot means no world (mass 0). Emitting a 'PLeafCon' at @off@
-- there would be wrong, not merely wasteful -- @off@ is then the first
-- field's region, and 'insertLeafCon' keys regions by their base offset.
adtFlagWorlds :: Int -> [(String, [PartitionPlan])] -> [(Int, IRExpr)] -> [PLeafCon] -> [PlanWorld]
adtFlagWorlds off ctorPlans slots cons
  | adtFlagSlots ctorPlans == 0 =
      [ if g == constTrueIR then pw1 cons else planAddGuard g (pw1 cons) | (0, g) <- slots ]
  | otherwise = [pw1 (insertLeafCon (PLeafCon off slots) cons)]

-- | Look up an ADT field accessor name across the declared ADTs: yields the
-- owning constructor's name and the field's index within it.
lookupADTAccessor :: [ADTDecl] -> String -> Maybe (String, Int)
lookupADTAccessor adtDecls' name = listToMaybe
  [ (cName, fj)
  | adt <- adtDecls', (cName, fields) <- constructors adt
  , Just fj <- [elemIndex name (map fst fields)] ]

-- | The fields (accessor name and type) of a declared ADT constructor, in field
-- order -- i.e. "is @name@ a constructor, and what does applying it take?".
-- Nullary constructors yield @Just []@.
lookupADTConstructor :: [ADTDecl] -> String -> Maybe [(String, RType)]
lookupADTConstructor adtDecls' name = listToMaybe
  [ fields | adt <- adtDecls', (cName, fields) <- constructors adt, cName == name ]

-- | Runtime test that @y@ carries constructor @nm@; False on a wildcard.
--
-- A world guard is no evaluation fence: the optimizer's CSE binds a guard's
-- subterms ahead of the conjunction that short-circuits them, so the
-- not-@ANY@ guard 'planAnySplit' puts first does not keep @is<Ctor>@ off a
-- wildcard sub-observation (task
-- writelogits-dropped-for-read-passthrough-continuous-leaf). The test is
-- total instead.
planIsCtor :: String -> IRExpr -> IRExpr
planIsCtor nm y = IRIf (IRUnaryOp OpIsAny y) (IRConst (VBool False)) (planIsCtorRaw nm y)

-- | @is<Ctor>@ itself, for a @y@ already known not to be a wildcard.
planIsCtorRaw :: String -> IRExpr -> IRExpr
planIsCtorRaw nm y = IRApply (IRVar ("is" ++ nm)) y

-- | Read field @f@ (of type @fty@) off an observation that only carries
-- constructor @nm@ on the branch the enclosing world guards.
--
-- The world guard cannot protect this read on its own: leaf constraints float
-- their deterministic sides out into let-bindings ('bindDetSide'), and
-- 'generateLetInBlock' emits those *outside* the guarded mass expression, where
-- they are evaluated unconditionally. An unguarded @tl y@ would then run against
-- an @Empty@ and crash the whole query rather than contributing zero. So the read
-- carries its own constructor test.
--
-- The else-branch is a canonical value of the field's type, NOT 'VAny': these
-- reads nest (@hd (tl y)@), so the fallback is itself fed to the next level's
-- @is<Ctor>@, and the convention everywhere else in the compiler is that
-- @is<Ctor>@ is only ever reached after an 'isAny' test (see the read-logits network's own
-- reader) -- 'isImpl' errors on a wildcard rather than answering it. A
-- well-formed dummy answers False cleanly and the chain stays total. Which
-- dummy is irrelevant: the enclosing guard discards the whole world.
--
-- A wildcard observation reads as a wildcard field (task
-- writelogits-dropped-for-read-passthrough-continuous-leaf): a partial-@ANY@
-- query puts @ANY@ where a field's sub-observation is read, and the read,
-- floated out of the world that 'planAnySplit' guards, must not reach
-- @is<Ctor>@ on it. Answering @ANY@ keeps the wildcard visible to the next
-- level's split.
planSafeField :: [ADTDecl] -> String -> String -> RType -> IRExpr -> Either String IRExpr
planSafeField adtDecls' nm f fty y = do
  dummy <- maybe (Left ("no canonical value for field type " ++ show fty ++ " of constructor " ++ nm)) Right
                 (planCanonicalValue adtDecls' [] fty)
  return (IRIf (IRUnaryOp OpIsAny y) (IRConst VAny)
                 (IRIf (planIsCtorRaw nm y) (IRApply (IRVar f) y) (IRConst dummy)))

-- | Some well-formed value of an RType, used only as a discarded placeholder
-- (see 'planSafeField'). For an ADT it prefers a nullary constructor, which is
-- what makes this terminate on recursive types; @seen@ breaks any remaining
-- cycle by refusing rather than looping.
planCanonicalValue :: [ADTDecl] -> [String] -> RType -> Maybe IRValue
planCanonicalValue adtDecls' seen ty = case ty of
  TFloat      -> Just (VFloat 0)
  TInt        -> Just (VInt 0)
  TBool       -> Just (VBool False)
  TUnit       -> Just VUnit
  TSymbol     -> Just (VSymbol "")
  ListOf _    -> Just (VList EmptyList)
  TTensor sh e -> VTensor sh . replicate (shapeNumel sh) <$> rec e
  Tuple a b   -> VTuple <$> rec a <*> rec b
  TEither l _ -> (VEither . Left) <$> rec l
  TADT n | n `notElem` seen -> do
    decl <- find ((== n) . dataName) adtDecls'
    let ctors = constructors decl
    (cn, fields) <- listToMaybe ([c | c@(_, []) <- ctors] ++ ctors)
    VADT cn <$> mapM (planCanonicalValue adtDecls' (n : seen) . snd) fields
  _ -> Nothing
  where rec = planCanonicalValue adtDecls' seen

-- | Generate-mode IR for a subtree that is deterministic given scope.
-- Inside a specialized callee body, occurrences of det-bound parameters
-- compile to @IRVar <param>@, which is unbound in the generated program --
-- rewrite them to their call-site values. (A blind name rewrite is safe:
-- callee bodies reference only their own parameters and top-level names, and
-- the substituted values are either constants or fresh compiler-generated
-- variables, which can collide with neither.)
planGenDet :: CompilerMetadata -> PlanEnv -> Expr -> PlanM IRExpr
planGenDet meta env e = do
  ir <- lift (toIRGenerate meta e)
  let substs = [(n, v) | (_, PBDet n v) <- env]
  if null substs
    then return ir
    else return (irMap (\x -> case x of IRVar n | Just v <- lookup n substs -> v; _ -> x) ir)

-- | Symbolically evaluate an accessor chain over an occurrence of a
-- plan-bound variable into a plan slice. Nothing: the expression is not such
-- a chain (the caller tries other rules). Just (Left why): it is, but the
-- plan shape does not support it. Descending an ADT field accessor
-- additionally emits the implied constructor-flag constraint (accessing a
-- field of C is only meaningful on the C branch of the distribution; the
-- accessor's mass is the flag's).
planEvalRef :: CompilerMetadata -> PlanEnv -> Expr -> Maybe (Either String (PlanRef, [PLeafCon]))
planEvalRef meta env = go
  where
    go e | Just b <- planEnvLookup env (chainName (getTypeInfo e)) = case b of
      PBPlan ref -> Just (Right (ref, []))
      PBDet _ _  -> Nothing
    go (Expr _ (InjF (Named "fst") [e])) = descend e $ \(PlanRef sub off) cons -> case sub of
      TuplePlan a _ -> Right (PlanRef a off, cons)
      _ -> Left "fst applied to a non-tuple plan slice"
    go (Expr _ (InjF (Named "snd") [e])) = descend e $ \(PlanRef sub off) cons -> case sub of
      TuplePlan a b -> Right (PlanRef b (off + getSize a), cons)
      _ -> Left "snd applied to a non-tuple plan slice"
    go (Expr _ (InjF (Named nm) [e]))
      | Just (cName, fj) <- lookupADTAccessor (adtDecls meta) nm =
          descend e $ \(PlanRef sub off) cons -> case sub of
            ADTPlan _ ctorPlans
              | Just ci <- elemIndex cName (map fst ctorPlans) ->
                  let fieldPlans = snd (ctorPlans !! ci)
                      fBase = (adtCtorBases off ctorPlans !! ci) + sum (map getSize (take fj fieldPlans))
                      -- a lone constructor has no flag region to pin ('adtFlagSlots')
                      cons' | adtFlagSlots ctorPlans == 0 = cons
                            | otherwise = insertLeafCon (PLeafCon off [(ci, constTrueIR)]) cons
                  in Right (PlanRef (fieldPlans !! fj) fBase, cons')
              | otherwise -> Left ("accessor " ++ nm ++ ": constructor " ++ cName ++ " is not present in the plan (depth-pruned)")
            _ -> Left ("accessor " ++ nm ++ " applied to a non-ADT plan slice")
    go _ = Nothing
    descend e k = fmap (>>= uncurry k) (go e)

-- | Worlds constraining a plan slice to lie in the target: Discretes leaves
-- (point and upto), component-wise tuple decomposition against a point, ADT
-- regions against a point, and Continuous leaves.
--
-- A nullary-constructor ADT region stays a single world, its flag slots each
-- guarded by is<Ctor> on the observed value. With *fields* that no longer
-- suffices -- each constructor carries different field constraints -- so the
-- region splits into one world per constructor, which is a partition (the
-- observation has exactly one constructor, and the guards are mutually
-- exclusive) and so sums correctly. Note the cost: c constructors per level of
-- a recursive ADT is c^depth worlds, the scaling rule recorded for plan leaves
-- in general. Marginalising the untaken constructors' field regions into one
-- world instead would remove the exponent; it is not attempted here.
--
-- A component's sub-observation (a tuple component, an ADT field) may be a
-- wildcard at run time: a partial-@ANY@ query such as @Scene Nil ANY@ against
-- a passed-through slice, which is what writeLogits asks for every
-- constructor flag. Each component is therefore split on it ('planAnySplit'),
-- as a constructed value's fields are. The components are crossed here, not
-- collapsed ('planFieldProduct'): collapsing bakes a field's leaves into one
-- mass, and an enclosing @if@ that tests one of them (@if isRed (color o) then
-- .. else o@) then clashes and reruns the whole traversal unfactored. A product
-- region's fields are kept factored one level up instead ('planRefConj').
-- The slice's own observation is never a wildcard: a whole @ANY@ is answered
-- before the traversal, and an enclosing component split guards it.
planRefWorlds :: [ADTDecl] -> PlanRef -> [PLeafCon] -> PTarget -> Either String [PlanWorld]
planRefWorlds _ (PlanRef (Discretes rty (MultiDiscretes vals)) off) cons tgt =
  Right [pw1 (insertLeafCon (con [ (i, planDetGuard rty (IRConst (valueToIR v)) tgt) | (i, v) <- zip [0..] vals ]) cons)]
  where con = case tgt of
          PTPoint s -> discreteEqCon off vals s True
          PTUpTo _  -> PLeafCon off
planRefWorlds adtDecls' (PlanRef (TuplePlan a b) off) cons (PTPoint s) = do
  wa <- component (PlanRef a off) (IRDestruct AcFst s)
  wb <- component (PlanRef b (off + getSize a)) (IRDestruct AcSnd s)
  return [ intersectPlanW x y | x <- [pw1 cons], y <- liveIntersects wa wb ]
  where
    component ref sub = planAnySplit sub <$> planRefWorlds adtDecls' ref [] (PTPoint sub)
planRefWorlds _ (PlanRef (ADTPlan _ ctorPlans) off) cons (PTPoint s)
  | all (null . snd) ctorPlans =
      Right (adtFlagWorlds off ctorPlans [ (i, planIsCtor cn s) | (i, (cn, _)) <- zip [0..] ctorPlans ] cons)
planRefWorlds adtDecls' (PlanRef (ADTPlan adtName ctorPlans) off) cons (PTPoint s) =
  concat <$> mapM ctorWorlds (zip3 [0 ..] ctorPlans (adtCtorBases off ctorPlans))
  where
    ctorWorlds (ci, (cn, fps), cbase) = do
      fields <- maybe (Left (missing cn)) Right (lookupADTConstructor adtDecls' cn)
      -- The flag slot carries the guard, so a world for the wrong constructor
      -- measures zero; the field reads below are individually safe anyway
      -- ('planSafeField'), since floated bindings escape the guard.
      let flagWorlds = adtFlagWorlds off ctorPlans [(ci, planIsCtor cn s)] cons
      fieldWorlds <- mapM (fieldW cn cbase fps) (zip3 [0 ..] fps fields)
      return (foldl liveIntersects flagWorlds fieldWorlds)
    fieldW cn cbase fps (j, fp, (fname, fty)) = do
      sub <- planSafeField adtDecls' cn fname fty s
      planAnySplit sub <$> planRefWorlds adtDecls' (PlanRef fp (cbase + sum (map getSize (take j fps)))) [] (PTPoint sub)
    missing cn = "constructor " ++ cn ++ " of ADT " ++ adtName ++ " is in the partition plan "
                 ++ "but not among the declared constructors"
planRefWorlds _ (PlanRef Continuous off) cons (PTPoint s) =
  Right [pw1 (insertLeafCon (PLeafPt off s const1 []) cons)]
planRefWorlds _ (PlanRef Continuous off) cons (PTUpTo s) =
  Right [pw1 (insertLeafCon (PLeafIvl off WNegInf (WFinite s)) cons)]
planRefWorlds _ (PlanRef sub _) _ _ =
  Left ("this plan slice cannot be matched against the observation directly: " ++ head (words (show sub)))

-- | One peeled step of a monotone chain over a continuous plan leaf, in the
-- direction the observation travels: observed value -> the step's operand.
data PeelStep = PeelStep
  { peelInv   :: IRExpr -> IRExpr  -- ^ the forward step's inverse
  , peelCov   :: IRExpr -> IRExpr  -- ^ |d operand / d observed| at the observed value
  , peelImage :: Image             -- ^ the forward step's image ('injFImage')
  }

-- | Peel invertible monotone float transforms off a plan-dependent operand
-- down to a Continuous plan slice (milestone 3). Supports the same static
-- envelope as ForwardChaining.stepMonotonicity: plus/neg/double/exp/log
-- unconditionally, mult only by a literal constant (any other deterministic
-- operand has no statically known direction). Yields the slice, its accessor
-- constraints, the chain's steps outermost first (compose them with
-- 'peelPoint' or 'peelBound'), and the chain's net monotonicity. Nothing:
-- not such a chain over a continuous slice -- the caller tries its other
-- rules (in particular, this deliberately declines chains bottoming out at
-- discrete slices, which the value-enumeration path already covers).
planPeelSlice :: CompilerMetadata -> PlanEnv -> Expr -> PlanM (Maybe (Either String (PlanRef, [PLeafCon], [PeelStep], Monotonicity)))
planPeelSlice meta env = go
  where
    go e | Just refE <- planEvalRef meta env e = return $ case refE of
      Right (ref@(PlanRef Continuous _), cons) ->
        Just (Right (ref, cons, [], MonInc))
      _ -> Nothing
    go (Expr _ (InjF (Named "neg") [a]))    = chain a "neg" (IRUnaryOp OpNeg) (const const1) MonDec
    go (Expr _ (InjF (Named "double") [a])) = chain a "double" (\b -> IROp OpDiv b (IRConst (VFloat 2))) (const (IRConst (VFloat 0.5))) MonInc
    go (Expr _ (InjF (Named "exp") [a]))    = chain a "exp" (IRUnaryOp OpLog) (\b -> IROp OpDiv const1 b) MonInc
    go (Expr _ (InjF (Named "log") [a]))    = chain a "log" (IRUnaryOp OpExp) (IRUnaryOp OpExp) MonInc
    go (Expr _ (InjF (Named "plus") [a, b]))
      | pdep a, pfree b = plusStep a b
      | pdep b, pfree a = plusStep b a
    go (Expr _ (InjF (Named "mult") [a, b]))
      | pdep a, pfree b = multStep a b
      | pdep b, pfree a = multStep b a
    go _ = return Nothing
    pdep = subtreeHasOcc (planEnvOccs env)
    pfree x = not (pdep x) && pType (getTypeInfo x) == Deterministic
    plusStep pe de = do
      d <- planGenDet meta env de
      chain pe "plus" (\b -> IROp OpSub b d) (const const1) MonInc
    multStep pe de = do
      d <- planGenDet meta env de
      case d of
        IRConst (VFloat f) | f /= 0 ->
          chain pe "mult" (\b -> IROp OpDiv b d) (const (IRConst (VFloat (1 / abs f))))
                   (if f > 0 then MonInc else MonDec)
        _ -> return (Just (Left "multiplication of a continuous plan leaf by a non-literal deterministic operand has no statically known monotonicity direction"))
    -- Prepend one peeled step (observed -> operand space) to the rest of
    -- the chain (operand space -> leaf space).
    chain pe name stepF covF stepDir = do
      innerM <- go pe
      return $ fmap (fmap (\(ref, cons, steps, dir) ->
        ( ref, cons
        , PeelStep stepF covF (injFImage name) : steps
        , if stepDir == MonDec then flipDir dir else dir ))) innerM
    flipDir MonInc = MonDec
    flipDir MonDec = MonInc

-- | Transport an observed POINT down a peeled chain: (leaf-space point,
-- |d leaf-space point / d observed point| change-of-variables factor, image
-- guards). A step whose forward image is not the whole line ('injFImage')
-- contributes 'imageGuards' on its own input -- a point the step can never
-- produce makes the world impossible rather than reaching the partial
-- inverse (@log@ of a negative observation is NaN, which used to become a
-- NaN probability; task set-witness-interval-partial-inverse). Such a step's
-- input is let-bound first so the guards, the inverse and the factor share
-- one evaluation; a full-image step binds nothing, keeping the emitted IR of
-- the pre-existing corpus unchanged.
peelPoint :: [PeelStep] -> IRExpr -> PlanM (IRExpr, IRExpr, [IRExpr])
peelPoint [] b = return (b, const1, [])
peelPoint (s : ss) b0 = do
  b <- bindPeelInput s b0
  (bi, covI, gs) <- peelPoint ss (peelInv s b)
  return (bi, mulCov (peelCov s b) covI, imageGuards (peelImage s) b ++ gs)
  where
    mulCov x y | x == const1 = y
               | y == const1 = x
               | otherwise   = IROp OpMult x y

-- | Transport an observed interval ENDPOINT down a peeled chain: the
-- leaf-space endpoint. Each step's input is clamped into the step's image
-- first ('clampToImage'), the same per-step discipline as
-- 'ForwardChaining.toSeededMonotoneInvExpr' -- a bound outside the image is
-- moved onto its boundary, which the inverse carries to the leaf's own
-- infinity, so an always-true comparison measures 1 and an always-false one
-- 0 instead of NaN. No change-of-variables factor: interval mass needs none.
peelBound :: [PeelStep] -> IRExpr -> PlanM IRExpr
peelBound [] b = return b
peelBound (s : ss) b0 = do
  b <- bindPeelInput s b0
  peelBound ss (peelInv s (clampToImage (peelImage s) b))

-- Let-bind a step's input when the step will read it more than once (only
-- a step with a proper sub-image does), unless it already is a variable.
bindPeelInput :: PeelStep -> IRExpr -> PlanM IRExpr
bindPeelInput s b
  | peelImage s == fullImage = return b
  | IRVar _ <- b = return b
  | otherwise = do
      v <- lift (mkVariable "peel_in")
      lift (setVariables [(v, b)])
      return (IRVar v)

-- | The free variables of a subtree that name an ENCLOSING random binding --
-- the one way the factorization's independence assumption can be violated,
-- and the reason this check exists rather than a comment asserting it cannot
-- happen.
--
-- 'subtreeHasOcc' establishes that a subtree does not mention the plan-bound
-- variable. That makes it independent of the PLAN, whose randomness is the
-- neural net's alone. It does not by itself make two such subtrees
-- independent of EACH OTHER, and the world measure multiplies their factors.
-- Fresh 'Normal'/'Uniform' leaves and calls to top-level stochastic functions
-- are per-occurrence draws, so two occurrences never share; the only shared
-- random source reachable from inside the traversal is a variable bound by an
-- enclosing @let@, which SPLL's @let@ makes a single draw shared by every
-- occurrence (design let-binding-semantics: the existing @let@ is the eager
-- form, @Apply (Lambda x body) expr@). The traversal cannot descend INTO such
-- a let itself -- 'planResolveApply's 'collectApply' declines a Lambda callee,
-- and 'classifyArg' declines a non-deterministic argument -- but a let
-- enclosing the whole plan-bound binding puts its variable in scope here.
--
-- A variable is flagged when it is a local binding of the ambient scope
-- (@typeEnv@ marks top-level functions with True; 'Normal'/'Uniform' are
-- absent from it entirely) and its occurrence is not 'Deterministic' given
-- scope. Variables bound INSIDE the subtree are not in the ambient scope and
-- so are not flagged -- correctly, since the sub-compile is one
-- 'toIRInference' call that models their sharing itself. A recovered witness
-- variable is deterministic by 'reinferRecovered' and excluded twice over.
--
-- The check is deliberately LOCAL and conservative: it refuses any factor
-- carrying such a variable, rather than tracking which factors end up
-- multiplied into the same world. A shared source between two factors is the
-- actual unsoundness, but that relation depends on how worlds combine, which
-- is exactly the thing a future change could alter silently. Refusing at the
-- factor keeps the guarantee local to this function. Nothing in the corpus is
-- refused by it (see 'planFreeStochastic*'), and the shape it protects is
-- independently unreachable today.
--
-- Takes the ambient scope and the recovered-witness list rather than a whole
-- 'CompilerMetadata' so that it is directly testable: the hazard it guards is
-- unreachable end-to-end today (every enclosing random binding of the shapes
-- tried is refused by the outer engine first), so a white-box test is the only
-- way to pin its behaviour. See 'planFactorExternalsTests' in TestInternals.
planFactorExternals :: TypeEnv -> [String] -> Expr -> [String]
planFactorExternals env recovered = nub . go
  where
    go e = self e ++ concatMap go (getSubExprs e)
    self (Expr ti (Var n))
      | Just (_, False) <- lookup n env
      , n `notElem` recovered
      , pType ti /= Deterministic = [n]
    self _ = []

-- | Diagnostic for a factor refused by 'planFactorExternals'.
planSharedSourceWhy :: String -> [String] -> Expr -> String
planSharedSourceWhy what vs sub = what
  ++ " is independent of the plan-bound variables but reads the enclosing random binding"
  ++ (if length vs > 1 then "s " else " ") ++ intercalate ", " (map show vs)
  ++ ": factorizing it would treat that shared draw as independent of its other uses ("
  ++ planNodeName sub ++ ")"

-- | Factorize a plan-free subtree that draws fresh randomness (task
-- plan-free-stochastic-subtree-not-factorized).
--
-- @subtreeHasOcc occs sub == False@ says the subtree mentions no plan-bound
-- variable. Every random draw in SPLL is a syntactic leaf, and the plan
-- traversal only ever descends into an inlined expression tree (a shared
-- @let@-bound draw would be an 'Apply' of a 'Lambda' and would be plan-free as
-- a WHOLE, reaching this case at that node instead), so a plan-free subtree
-- shares no draw with the plan leaves: it is genuinely independent, not merely
-- occurrence-free. Under independence the joint factorizes, so the subtree is
-- handed to the ordinary probability compiler against the same target and its
-- 'PResult' multiplied into the world ('prodP' in 'measurePlanWorlds': dims and
-- branch counts add, so a continuous factor's dimension is accounted for
-- rather than assumed zero).
--
-- The sub-inference is compiled into a self-contained block (its own writer
-- scope folded in via 'generateLetInBlock'), exactly as 'residueFactor' does
-- for the set-witness path, so it may be evaluated under the world's guards.
planFactorFree :: CompilerMetadata -> PlanEnv -> Expr -> PTarget -> PlanM (Either String [PlanWorld])
planFactorFree meta env sub target
  -- see 'planEnvDetOccs': no rewrite of a specialized callee's parameters is
  -- available through a full inference compile
  | subtreeHasOcc (planEnvDetOccs env) sub =
      return (Left ("a subtree independent of the plan-bound variables draws fresh randomness and also reads a specialized parameter: "
                    ++ planNodeName sub))
  -- see 'planFactorExternals': refuse rather than silently assume independence
  | (vs@(_:_)) <- planFactorExternals (typeEnv meta) (recoveredVars meta) sub =
      return (Left (planSharedSourceWhy "a subtree" vs sub))
  | otherwise = do
      let (cumulative, sample) = case target of
            PTPoint s -> (False, s)
            PTUpTo  s -> (True,  s)
      block <- lift (scoped (toIRInference meta cumulative sub sample))
                 <&> generateLetInBlock meta
      fv <- lift (mkVariable "plan_factor")
      return (Right [(pw1 []) { pwFactors = [WFactor (openWith [(fv, block)] (unpackResult fv))] }])

-- | The two polarity factors of a plan-free condition that draws fresh
-- randomness: @(P(c = True), P(c = False))@, each a self-contained compiled
-- block bound as the factor's one binding (as 'planFactorFree' binds its).
-- Same independence argument as 'planFactorFree' -- @c@ mentions no
-- plan-bound variable and shares no draw with the branches, so the if is a
-- mixture whose weights factor out of the plan measure.
planFactorBool :: CompilerMetadata -> PlanEnv -> Expr -> PlanM (Either String (WFactor, WFactor))
planFactorBool meta env c
  | subtreeHasOcc (planEnvDetOccs env) c =
      return (Left ("an if condition independent of the plan-bound variables draws fresh randomness and also reads a specialized parameter: "
                    ++ planNodeName c))
  | (vs@(_:_)) <- planFactorExternals (typeEnv meta) (recoveredVars meta) c =
      return (Left (planSharedSourceWhy "an if condition" vs c))
  | otherwise = do
      t <- polarity constTrueIR
      f <- polarity (IRConst (VBool False))
      return (Right (t, f))
  where
    polarity v = do
      block <- lift (scoped (toIRInference meta False c v))
                 <&> generateLetInBlock meta
      fv <- lift (mkVariable "plan_cond_factor")
      return (WFactor (openWith [(fv, block)] (unpackResult fv)))

-- | Attach an independent factor to a world.
planAddFactor :: WFactor -> PlanWorld -> PlanWorld
planAddFactor f w = w { pwFactors = f : pwFactors w }

-- | Invert the observation @body ∈ target@ into plan-leaf constraint worlds.
-- The plan-backed analogue of 'invertToWorlds'. Left carries a diagnostic
-- naming the unsupported node; the caller falls through to set-witnesses.
planInvert :: CompilerMetadata -> PlanEnv -> Expr -> PTarget -> PlanM (Either String [PlanWorld])
planInvert meta env planBody target
  -- Plan-free subtree: deterministic given scope reduces to a membership
  -- guard of its value against the target; anything else draws fresh
  -- randomness. (Det-bound parameter occurrences are deterministic here.)
  | not (subtreeHasOcc (planEnvOccs env) planBody) =
      if pType (getTypeInfo planBody) == Deterministic
        then do
          bIR <- planGenDet meta env planBody
          return (Right [planAddGuard (planDetGuard (rType (getTypeInfo planBody)) bIR target) (pw1 [])])
        else planFactorFree meta env planBody target
planInvert meta env planBody target
  | Just refE <- planEvalRef meta env planBody = case (refE, target) of
      (Left why, _) -> return (Left why)
      -- A point observation of a product region whose fields each split into
      -- several worlds: summed field by field, not crossed ('conjFlatten').
      (Right (ref, cons), PTPoint y) -> case planRefConj (adtDecls meta) ref cons y of
        Left why -> return (Left why)
        Right ks
          | conjMultiCount ks > 1 -> Right <$> conjFlatten ks
          | otherwise -> return (Right (foldl liveIntersects [pw1 []] ks))
      (Right (ref, cons), _) -> return (planRefWorlds (adtDecls meta) ref cons target)
-- A plan-dependent value shared by several children of this node is
-- enumerated once and the node traversed per value ('planShareSplit').
--
-- Only at a scalar node. After the split a case's body may be plan-free and is
-- then compared against the target whole ('planDetGuard'), which deliberately
-- has no wildcard checks below the top ('equalityGuardStatic'). A scalar
-- target is a value or a whole @ANY@ (short-circuited by 'planWitnessApply'),
-- but a structured one can be a partial wildcard, @(ANY, 1.0)@, that only the
-- field-by-field inversion ('planAnySplit') handles. A structured node is
-- therefore not a split point; a value shared inside one of its fields is
-- still split there, and value enumeration (no target) splits anywhere.
planInvert meta env planBody target = do
  shared <- if planScalarType (rType (getTypeInfo planBody))
    then planShareSplit meta env planBody (\m' env' b' -> fmap (map ((,) ())) <$> planInvert m' env' b' target)
    else return Nothing
  case shared of
    Just r  -> return (map snd <$> r)
    Nothing -> planInvertNode meta env planBody target

-- | 'planInvert' at a plan-dependent node that is neither a plan slice nor
-- split on a shared value: dispatch on the node.
planInvertNode :: CompilerMetadata -> PlanEnv -> Expr -> PTarget -> PlanM (Either String [PlanWorld])
planInvertNode meta env planBody target = case planBody of
  Expr _ (IfThenElse c t e)
    | not (subtreeHasOcc occs c) && pType (getTypeInfo c) == Deterministic -> do
        g <- planGenDet meta env c
        wsT <- planInvert meta env t target
        wsE <- planInvert meta env e target
        return ((\ts es -> map (planAddGuard g) ts ++ map (planAddGuard (IRUnaryOp OpNot g)) es) <$> wsT <*> wsE)
    -- A branch whose observation factors over the plan (a scene returned
    -- whole, or rebuilt field by field): see 'planInvertIfConj'.
    | subtreeHasOcc occs c, PTPoint _ <- target
    , planConjShape meta env t || planConjShape meta env e -> planInvertIfConj meta env c t e target
    | subtreeHasOcc occs c -> do
        cb <- planInvertBool meta env c
        case cb of
          Left why -> return (Left why)
          Right (cts0, cfs0) -> do
            -- Statically dead condition worlds gate their branch's traversal
            -- entirely; at the plan's depth boundary (where the recursive
            -- constructors are pruned) this is what terminates recursive
            -- predicate specialization.
            let cts = filter (not . pwUnsat) cts0
            let cfs = filter (not . pwUnsat) cfs0
            wsT <- if null cts then return (Right []) else planInvert meta env t target
            wsE <- if null cfs then return (Right []) else planInvert meta env e target
            return $ do
              ts <- wsT
              es <- wsE
              return (liveIntersects cts ts ++ liveIntersects cfs es)
    -- The condition is plan-free but stochastic: the if is an ordinary
    -- mixture whose two weights are independent of the plan, so each branch's
    -- worlds simply carry the corresponding polarity's mass as a factor.
    | otherwise -> do
        cf <- planFactorBool meta env c
        case cf of
          Left why -> return (Left why)
          Right (fT, fF) -> do
            wsT <- planInvert meta env t target
            wsE <- planInvert meta env e target
            return ((\ts es -> map (planAddFactor fT) ts ++ map (planAddFactor fF) es) <$> wsT <*> wsE)
  Expr _ (InjF (Named "not") [a]) -> do
    ab <- planInvertBool meta env a
    return ((\(t, f) -> planBoolWorlds target f t) <$> ab)
  Expr _ (InjF (Named "and") [a, b]) -> do
    ab <- planInvertBool meta env a
    bb <- planInvertBool meta env b
    return $ do
      (at, af) <- ab
      (bt, bf) <- bb
      let tw = liveIntersects at bt
      let fw = af ++ liveIntersects at bf
      return (planBoolWorlds target tw fw)
  Expr _ (InjF (Named "or") [a, b]) -> do
    ab <- planInvertBool meta env a
    bb <- planInvertBool meta env b
    return $ do
      (at, af) <- ab
      (bt, bf) <- bb
      let tw = at ++ liveIntersects af bt
      let fw = liveIntersects af bf
      return (planBoolWorlds target tw fw)
  Expr _ (InjF (Named nm) [a])
    | Just ctor <- ctorTestName nm -> case planEvalRef meta env a of
        Just (Right (PlanRef (ADTPlan _ ctorPlans) off, cons)) -> do
          let n = length ctorPlans
          let ci = elemIndex ctor (map fst ctorPlans)
          -- a constructor pruned from the plan (depth limit) simply has mass 0
          let inSet  = maybe [] (\i -> [(i, constTrueIR)]) ci
          let outSet = [ (i, constTrueIR) | i <- [0 .. n-1], Just i /= ci ]
          let tw = adtFlagWorlds off ctorPlans inSet  cons
          let fw = adtFlagWorlds off ctorPlans outSet cons
          return (Right (planBoolWorlds target tw fw))
        Just (Left why) -> return (Left why)
        _ -> return (Left (nm ++ " applied to something that is not a plan slice"))
  Expr _ (InjF (Named "eq") [a, b])
    | planDep a, isDetSide b -> planLeafEq a b
    | planDep b, isDetSide a -> planLeafEq b a
  Expr _ (InjF (Named "lt") [a, b]) -> planCmp False a b
  Expr _ (InjF (Named "gt") [a, b]) -> planCmp True  a b
  -- A directly applied literal lambda -- an inner @draw@, or a local function
  -- applied in place -- is beta-reduced away when its argument is
  -- deterministic given the plan ('planBetaReduce'); the reduced body is then
  -- traversed like any other.
  Expr _ (Apply lam@(Expr _ (Lambda x b)) a) -> do
    opened <- planOpenBinding meta env lam x b a
    case opened of
      Left why -> return (Left why)
      Right (env', b', cons) -> fmap (map (addSliceCons cons)) <$> planInvert meta env' b' target
  Expr _ (Apply {}) -> planApplyTarget meta env planBody target
  -- Arithmetic over plan-dependent operands at the observed position
  -- (@numRed scene + 1.0@): enumerate the node's values exactly as value
  -- enumeration already does under a comparison, and guard each against the
  -- target -- the same thing 'planApplyTarget' does for a value-returning call.
  --
  -- A monotone transform chain over a continuous leaf (@px (ob1 sc) - 1.0@,
  -- the moved object of a scene edit) has no values to enumerate; the
  -- observation is transported down the chain instead, as the comparison and
  -- equality cases already do ('planPeelSlice'): a point target pins the leaf
  -- at the inverse-transformed value with the chain's change-of-variables
  -- factor, an up-to target becomes the half-line the chain's direction
  -- selects (task scene-rebuild-with-float-leaf-loses-probability).
  Expr ti (InjF (Named nm) args)
    | nm `elem` ["plus", "mult", "neg", "double", "exp", "log"] || isJust (planArithOp nm (length args)) -> do
        peelM <- if nm `elem` ["plus", "mult", "neg", "double", "exp", "log"]
                   then planPeelSlice meta env planBody
                   else return Nothing
        case peelM of
          Just (Right (PlanRef _ off, cons, steps, dir)) -> case target of
            PTPoint s -> do
              (bnd, cov, imgGs) <- peelPoint steps s
              bv <- lift (mkVariable "obs_bnd")
              lift (setVariables [(bv, bnd)])
              return (Right [pw1 (insertLeafCon (PLeafPt off (IRVar bv) cov imgGs) cons)])
            PTUpTo s -> do
              bnd <- peelBound steps s
              bv <- lift (mkVariable "obs_bnd")
              lift (setVariables [(bv, bnd)])
              let ivl = if dir == MonInc then PLeafIvl off WNegInf (WFinite (IRVar bv))
                                         else PLeafIvl off (WFinite (IRVar bv)) WPosInf
              return (Right [pw1 (insertLeafCon ivl cons)])
          Just (Left why) -> return (Left why)
          Nothing
            | isJust (planArithOp nm (length args)) -> do
                vsE <- planEnumValues meta env planBody
                return ((\pairs -> [ planAddGuard (planDetGuard (rType ti) v target) w | (v, w) <- pairs ]) <$> vsE)
            | otherwise -> return (Left ("unsupported node in plan traversal: " ++ planNodeName planBody))
  -- Structural inversion of a built-in constructor: a tuple, a list cons, or an
  -- 'Either' injection. The user-ADT case below, spelled for the built-in
  -- accessors: the observation must have this shape, and each field's
  -- observation is pushed onto the corresponding argument.
  Expr _ (InjF (Named "TCons") [a, b]) ->
    planInvertFields "tuple" Nothing [(a, IRDestruct AcFst), (b, IRDestruct AcSnd)]
  Expr _ (InjF (Named "Cons") [h, t]) ->
    let nonEmpty y = notIR (IROp OpEq y (IRConst (VList EmptyList)))
    in case planCanonicalValue (adtDecls meta) [] (rType (getTypeInfo h)) of
         Nothing -> return (Left ("no canonical value for list element type " ++ show (rType (getTypeInfo h))))
         Just dummy -> planInvertFields "list cons" (Just nonEmpty)
           [ (h, \y -> IRIf (nonEmpty y) (IRDestruct AcHead y) (IRConst dummy))
           , (t, \y -> IRIf (nonEmpty y) (IRDestruct AcTail y) (IRConst (VList EmptyList))) ]
  Expr _ (InjF (Named inj) [a])
    | Just (test, proj) <- lookup inj [("left", (AcIsLeft, AcFromLeft)), ("right", (AcIsRight, AcFromRight))] ->
        case planCanonicalValue (adtDecls meta) [] (rType (getTypeInfo a)) of
          Nothing -> return (Left ("no canonical value for the payload type " ++ show (rType (getTypeInfo a)) ++ " of " ++ inj))
          Just dummy -> planInvertFields inj (Just (IRDestruct test))
            [ (a, \y -> IRIf (IRDestruct test y) (IRDestruct proj y) (IRConst dummy)) ]
  -- Structural inversion of a *constructed* ADT value. The observation must
  -- carry this constructor, and each field's observation is pushed onto the
  -- corresponding argument, the field worlds intersecting. This is what keeps a
  -- structure-returning body linear in the term: the alternative -- enumerating
  -- the constructed type -- is its whole (depth-unrolled) support.
  -- A wholly deterministic construction never reaches here; it is compared as a
  -- value by the plan-free case at the top of 'planInvert'.
  Expr _ (InjF (Named nm) args)
    | Just fields <- lookupADTConstructor (adtDecls meta) nm
    , length fields == length args -> case target of
        -- A cumulative target orders values; a constructed ADT has no such order
        -- to push through its fields.
        PTUpTo _ -> return (Left ("cumulative target on the constructed ADT value " ++ nm))
        PTPoint y -> case mapM (\(f, fty) -> planSafeField (adtDecls meta) nm f fty y) fields of
          Left why -> return (Left why)
          Right subTargets -> do
            fieldsE <- zipWithM (\a s -> fmap (planAnySplit s) <$> planInvert meta env a (PTPoint s)) args subTargets
            case sequence fieldsE of
              Left why -> return (Left why)
              Right wss -> Right . map (planAddGuard (planIsCtor nm y)) <$> planFieldProduct wss
  _ -> return (Left ("unsupported node in plan traversal: " ++ planNodeName planBody))
  where
    occs = planEnvOccs env
    -- Push a point observation through a built-in constructor: @guardY@ is
    -- the runtime shape test on the observation (none for a tuple), each
    -- component's sub-observation is read off it by a total projection (the
    -- guard only protects the world's mass, not the let-bindings leaf
    -- constraints float out -- see 'planSafeField'), and the component worlds
    -- intersect. A component whose sub-observation is a wildcard at run time
    -- is unconstrained: 'planAnySplit' partitions on that.
    planInvertFields what guardY comps = case target of
      PTUpTo _ -> return (Left ("cumulative target on the constructed " ++ what ++ " value"))
      PTPoint y -> do
        fieldsE <- mapM (\(e, sub) -> fmap (planAnySplit (sub y)) <$> planInvert meta env e (PTPoint (sub y))) comps
        case sequence fieldsE of
          Left why -> return (Left why)
          Right wss -> do
            ws <- planFieldProduct wss
            return (Right (maybe ws (\g -> map (planAddGuard (g y)) ws) guardY))
    planDep = subtreeHasOcc occs
    isDetSide  x = not (subtreeHasOcc occs x) && pType (getTypeInfo x) == Deterministic
    ctorTestName nm
      | "is" `isPrefixOf` nm
      , drop 2 nm `elem` concatMap (map fst . constructors) (adtDecls meta) = Just (drop 2 nm)
      | otherwise = Nothing
    bindDetSide suffix de = do
      d  <- planGenDet meta env de
      dv <- lift (mkVariable suffix)
      lift (setVariables [(dv, d)])
      return dv
    planLeafEq pe de = case planEvalRef meta env pe of
        Just (Right (PlanRef (Discretes rty (MultiDiscretes vals)) off, cons)) -> do
          dv <- bindDetSide "eq_rhs" de
          let eqG v = planDetGuard rty (IRConst (valueToIR v)) (PTPoint (IRVar dv))
          let eqCon pol = discreteEqCon off vals (IRVar dv) pol
          let tw = [pw1 (insertLeafCon (eqCon True  [ (i, eqG v)                    | (i, v) <- zip [0..] vals ]) cons)]
          let fw = [pw1 (insertLeafCon (eqCon False [ (i, IRUnaryOp OpNot (eqG v)) | (i, v) <- zip [0..] vals ]) cons)]
          return (Right (planBoolWorlds target tw fw))
        Just (Right (PlanRef (ADTPlan _ ctorPlans) off, cons)) | all (null . snd) ctorPlans -> do
          dv <- bindDetSide "eq_rhs" de
          let isG cn = IRApply (IRVar ("is" ++ cn)) (IRVar dv)
          let tw = adtFlagWorlds off ctorPlans [ (i, isG cn)                    | (i, (cn, _)) <- zip [0..] ctorPlans ] cons
          let fw = adtFlagWorlds off ctorPlans [ (i, IRUnaryOp OpNot (isG cn)) | (i, (cn, _)) <- zip [0..] ctorPlans ] cons
          return (Right (planBoolWorlds target tw fw))
        -- Continuous leaf pinned to a deterministic value (milestone 3): the
        -- True outcome is a point constraint (dim-1 density); the False
        -- outcome leaves the leaf free -- the complement of a point is a
        -- full-measure set (the point is a null set).
        Just (Right (PlanRef Continuous off, cons)) -> do
          dv <- bindDetSide "eq_rhs" de
          contEqWorlds off cons (IRVar dv) const1 []
        Just (Left why) -> return (Left why)
        _ -> do
          peelM <- planPeelSlice meta env pe
          case peelM of
            -- A monotone transform chain over a continuous leaf (milestone
            -- 3): pin the leaf at the inverse-transformed value, with the
            -- change-of-variables factor of the inverse chain.
            Just (Right (PlanRef _ off, cons, steps, _)) -> do
              dv <- bindDetSide "eq_rhs" de
              (bnd, cov, imgGs) <- peelPoint steps (IRVar dv)
              bv <- lift (mkVariable "eq_bnd")
              lift (setVariables [(bv, bnd)])
              contEqWorlds off cons (IRVar bv) cov imgGs
            Just (Left why) -> return (Left why)
            -- Not a continuous shape: enumerate the plan-dependent side's
            -- values (milestone 2) and guard each against the deterministic
            -- side.
            Nothing -> do
              vsE <- planEnumValues meta env pe
              case vsE of
                Left why -> return (Left why)
                Right pairs -> do
                  dv <- bindDetSide "eq_rhs" de
                  let rt = rType (getTypeInfo pe)
                  let eqG v = planDetGuard rt v (PTPoint (IRVar dv))
                  let tw = [ planAddGuard (eqG v) w                    | (v, w) <- pairs ]
                  let fw = [ planAddGuard (IRUnaryOp OpNot (eqG v)) w | (v, w) <- pairs ]
                  return (Right (planBoolWorlds target tw fw))
    -- @gs@: image guards from 'peelPoint' -- the True outcome is impossible
    -- (its world measures zero, the point never evaluated) when the observed
    -- value lies outside some peeled step's image; the False outcome is the
    -- complement of a null set either way.
    contEqWorlds off cons v cov gs = do
      let tw = [pw1 (insertLeafCon (PLeafPt off v cov gs) cons)]
      let fw = [pw1 cons]
      return (Right (planBoolWorlds target tw fw))
    -- Comparison of an enum leaf against a deterministic bound: each leaf
    -- value is statically known, so the outcome split is a per-slot guard.
    planCmp isGT a b
      | planDep a, isDetSide b = leafCmp a b isGT False
      | planDep b, isDetSide a = leafCmp b a isGT True
      | planDep a, planDep b   = coupleCmp a b isGT
      | otherwise = return (Left "comparison: some side is neither plan-dependent nor deterministic (it draws fresh randomness)")
    leafCmp pe de isGT flipped = case planEvalRef meta env pe of
      Just (Right (PlanRef (Discretes _ (MultiDiscretes vals)) off, cons)) -> do
        dv <- bindDetSide "cmp_rhs" de
        let op = if isGT /= flipped then OpGreaterThan else OpLessThan
        let cmpG v = IROp op (IRConst (valueToIR v)) (IRVar dv)
        let tw = [pw1 (insertLeafCon (PLeafCon off [ (i, cmpG v)                    | (i, v) <- zip [0..] vals ]) cons)]
        let fw = [pw1 (insertLeafCon (PLeafCon off [ (i, IRUnaryOp OpNot (cmpG v)) | (i, v) <- zip [0..] vals ]) cons)]
        return (Right (planBoolWorlds target tw fw))
      -- Continuous leaf against a deterministic bound (milestone 3): the
      -- outcomes are complementary half-lines on the leaf, measured as
      -- Gaussian CDF differences. Interval mass is dim 0, like set-witnesses.
      Just (Right (PlanRef Continuous off, cons)) -> do
        dv <- bindDetSide "cmp_rhs" de
        contCmpWorlds off cons (IRVar dv) (isGT /= flipped)
      Just (Left why) -> return (Left why)
      _ -> do
        peelM <- planPeelSlice meta env pe
        case peelM of
          -- A monotone transform chain over a continuous leaf (milestone 3):
          -- transport the bound through the inverse chain; a net-decreasing
          -- chain flips which half-line the True outcome selects.
          Just (Right (PlanRef _ off, cons, steps, dir)) -> do
            dv <- bindDetSide "cmp_rhs" de
            bnd <- peelBound steps (IRVar dv)
            bv <- lift (mkVariable "cmp_bnd")
            lift (setVariables [(bv, bnd)])
            contCmpWorlds off cons (IRVar bv) ((isGT /= flipped) == (dir == MonInc))
          Just (Left why) -> return (Left why)
          -- Not a continuous shape: enumerate the plan-dependent side's
          -- values (milestone 2 -- the counting-fold-vs-bound shape).
          Nothing -> do
            vsE <- planEnumValues meta env pe
            case vsE of
              Left why -> return (Left why)
              Right pairs -> do
                dv <- bindDetSide "cmp_rhs" de
                let op = if isGT /= flipped then OpGreaterThan else OpLessThan
                let cmpG v = IROp op v (IRVar dv)
                let tw = [ planAddGuard (cmpG v) w                    | (v, w) <- pairs ]
                let fw = [ planAddGuard (IRUnaryOp OpNot (cmpG v)) w | (v, w) <- pairs ]
                return (Right (planBoolWorlds target tw fw))
    -- Worlds of (continuous leaf@off > bound) when gtLeaf, else (leaf < bound).
    contCmpWorlds off cons bnd gtLeaf = do
      let upper = pw1 (insertLeafCon (PLeafIvl off (WFinite bnd) WPosInf) cons)
      let lower = pw1 (insertLeafCon (PLeafIvl off WNegInf (WFinite bnd)) cons)
      let (tw, fw) = if gtLeaf then ([upper], [lower]) else ([lower], [upper])
      return (Right (planBoolWorlds target tw fw))
    -- Comparison of two plan-dependent sides (milestone 3): a single
    -- pairwise coupling of two continuous leaves, measured in closed form
    -- via the difference Gaussian. Transform chains on a coupled side are
    -- out of scope (only bare slices couple); 'pwOverCoupled' refuses any
    -- world that constrains a coupled leaf twice.
    coupleCmp ae be isGT = case (planEvalRef meta env ae, planEvalRef meta env be) of
      (Just (Right (PlanRef Continuous offA, consA)), Just (Right (PlanRef Continuous offB, consB))) -> do
        let cons = foldr insertLeafCon consB consA
        if offA == offB
          -- the same leaf compared against itself: statically False
          then return (Right (planBoolWorlds target [] [pw1 cons]))
          else do
            let mkW pr = (pw1 cons) { pwPairs = [pr] }
            let tw = [mkW (if isGT then (offA, offB) else (offB, offA))]
            let fw = [mkW (if isGT then (offB, offA) else (offA, offB))]
            return (Right (planBoolWorlds target tw fw))
      (Just (Left why), _) -> return (Left why)
      (_, Just (Left why)) -> return (Left why)
      _ -> return (Left "a comparison with both sides plan-dependent is only supported between two continuous plan leaves (single pairwise coupling)")

-- | A conjunction of world disjunctions (task
-- scene-count-conditional-edit-exponential): the worlds of an observation that
-- factors over disjoint parts of the plan, kept factored instead of crossed.
-- Each conjunct is a world list in the usual sense (a partition of its event);
-- the conjunction's worlds are the cross intersection of the conjuncts. Built
-- only through 'conjAdd', which keeps the conjuncts' leaf footprints pairwise
-- disjoint, so the cross product is a product of independent masses.
--
-- Two things use the factored form. 'conjFlatten' sums each conjunct into one
-- world before crossing them -- the distributive law, @prod_i sum_j m_ij@
-- instead of @sum over all combinations@ -- which is what makes a point
-- observation of an N-slot product scene N worlds instead of c^N. And an @if@
-- whose condition counts over the slots absorbs each slot's conjunct into that
-- slot's summand before the count is value-grouped ('planEnumAbsorb'), the DP
-- over (slot, count so far) instead of one world per scene path.
type PlanConj = [[PlanWorld]]

-- | The leaf regions a disjunction reads.
conjLeaves :: [PlanWorld] -> [Int]
conjLeaves = nub . concatMap pwLeaves

-- | Conjoin a disjunction onto a factored conjunction, keeping the conjuncts
-- leaf-disjoint: every conjunct sharing a leaf with it is crossed into it.
conjAdd :: [PlanWorld] -> PlanConj -> PlanConj
conjAdd d ks =
  let ls = conjLeaves d
      overlaps k = any (`elem` ls) (conjLeaves k)
      (hit, miss) = (filter overlaps ks, filter (not . overlaps) ks)
  in miss ++ [foldl liveIntersects d hit]

-- | How many conjuncts split into several worlds: below two, crossing them
-- does not multiply.
conjMultiCount :: PlanConj -> Int
conjMultiCount = length . filter ((> 1) . length)

-- | Conjoin several conjunctions.
conjAll :: [PlanConj] -> PlanConj
conjAll = foldl (foldr conjAdd) []

-- | The flat world list of a factored conjunction: the conjuncts, being
-- leaf-disjoint, are exactly the independent "fields" 'planFieldProduct'
-- collapses one by one before crossing (when two or more split), under its
-- 'psFactor' gate and clash retry.
conjFlatten :: PlanConj -> PlanM [PlanWorld]
conjFlatten = planFieldProduct

-- | Does the observation of this node factor over the plan? A slice of a
-- single-constructor (product) ADT region with several fields, or a
-- user-constructor application with several arguments. Static, so the
-- factored @if@ path is chosen without traversing anything.
planConjShape :: CompilerMetadata -> PlanEnv -> Expr -> Bool
planConjShape meta env e = case planEvalRef meta env e of
  Just (Right (PlanRef (ADTPlan _ [(_, fps)]) _, _)) -> length fps > 1
  Just _ -> False
  Nothing -> case e of
    Expr _ (InjF (Named nm) args) | Just fields <- lookupADTConstructor (adtDecls meta) nm ->
      length fields == length args && length args > 1 && subtreeHasOcc (planEnvOccs env) e
    _ -> False

-- | 'planInvert' in factored form: a point observation of a product region or
-- of a constructed ADT value is one conjunct per field (plus the constructor
-- test), anything else is the single conjunct 'planInvert' returns.
planInvertConj :: CompilerMetadata -> PlanEnv -> Expr -> PTarget -> PlanM (Either String PlanConj)
planInvertConj meta env e target@(PTPoint y)
  | subtreeHasOcc (planEnvOccs env) e
  , Just (Right (ref, cons)) <- planEvalRef meta env e =
      return (planRefConj (adtDecls meta) ref cons y)
  | Expr _ (InjF (Named nm) args) <- e
  , subtreeHasOcc (planEnvOccs env) e
  , Nothing <- planEvalRef meta env e
  , Just fields <- lookupADTConstructor (adtDecls meta) nm
  , length fields == length args =
      case mapM (\(f, fty) -> planSafeField (adtDecls meta) nm f fty y) fields of
        Left why -> return (Left why)
        Right subTargets -> do
          fieldsE <- zipWithM (\a s -> fmap (conjAnySplit s) <$> planInvertConj meta env a (PTPoint s)) args subTargets
          return (conjAll . ([[planAddGuard (planIsCtor nm y) (pw1 [])]] :) <$> sequence fieldsE)
  | otherwise = fmap (: []) <$> planInvert meta env e target
planInvertConj meta env e target = fmap (: []) <$> planInvert meta env e target

-- | 'planRefWorlds' against a point, in factored form: a lone constructor's
-- fields are independent regions, so each is its own conjunct. A field's
-- sub-observation may be a wildcard, so each of its conjuncts is split on it
-- ('conjAnySplit').
planRefConj :: [ADTDecl] -> PlanRef -> [PLeafCon] -> IRExpr -> Either String PlanConj
planRefConj adtDecls' (PlanRef (ADTPlan adtName [(cn, fps)]) off) cons s
  | not (null fps) = do
      fields <- maybe (Left ("constructor " ++ cn ++ " of ADT " ++ adtName ++ " is in the partition plan but not among the declared constructors")) Right
                      (lookupADTConstructor adtDecls' cn)
      let flagWorlds = adtFlagWorlds off [(cn, fps)] [(0, planIsCtor cn s)] cons
          cbase = head (adtCtorBases off [(cn, fps)])
      fieldConjs <- forM (zip3 [0 ..] fps fields) $ \(j, fp, (fname, fty)) -> do
        sub <- planSafeField adtDecls' cn fname fty s
        conjAnySplit sub <$> planRefConj adtDecls' (PlanRef fp (cbase + sum (map getSize (take j fps)))) [] sub
      return (conjAll ([flagWorlds] : fieldConjs))
planRefConj adtDecls' ref cons s = (: []) <$> planRefWorlds adtDecls' ref cons (PTPoint s)

-- | 'planAnySplit' over a factored conjunction, one conjunct at a time. When
-- the sub-observation is a wildcard every conjunct takes its unconstrained
-- world (mass 1 each); otherwise every conjunct takes its own worlds. A
-- combination of the two has contradictory guards and measures 0, so the
-- conjunction still partitions.
conjAnySplit :: IRExpr -> PlanConj -> PlanConj
conjAnySplit s = map (planAnySplit s)

-- | The plan regions a subtree can read, as half-open flat-offset ranges:
-- every maximal plan slice it mentions, plus the accessor constraints on the
-- way to it. Static and conservative. A callee body only reaches the plan
-- through its arguments, so a call's footprint is its arguments'. Nothing
-- when a local binding or lambda could carry the plan somewhere this does not
-- look (the caller then absorbs nothing).
planFootprint :: CompilerMetadata -> PlanEnv -> Expr -> Maybe [(Int, Int)]
planFootprint meta env = go
  where
    occs = planEnvOccs env
    go e
      | not (subtreeHasOcc occs e) = Just []
      | Just r <- planEvalRef meta env e = case r of
          Right (PlanRef p off, cons) -> Just ((off, off + getSize p) : [ (plcBase c, plcBase c + 1) | c <- cons ])
          Left _ -> Nothing
      | otherwise = case e of
          Expr _ (Lambda _ _) -> Nothing
          Expr _ (Apply (Expr _ (Lambda _ _)) _) -> Nothing
          Expr _ (ReadNN _ _) -> Nothing
          _ -> concat <$> mapM go (getSubExprs e)

inRanges :: [(Int, Int)] -> Int -> Bool
inRanges rs b = any (\(lo, hi) -> lo <= b && b < hi) rs

-- | Run a traversal with the value grouping off and fresh specialization
-- memos (so neither ungrouped results leak into the grouped memo nor grouped
-- ones are reused here), restoring both afterwards.
planUngroupedLocally :: PlanM a -> PlanM a
planUngroupedLocally act = do
  st0 <- get
  put st0 { psMerge = False, psFactor = False, psBoolMemo = Map.empty, psEnumMemo = Map.empty }
  r <- act
  st1 <- get
  put st1 { psMerge = psMerge st0, psFactor = psFactor st0, psBoolMemo = psBoolMemo st0, psEnumMemo = psEnumMemo st0 }
  return r

-- | Run a traversal for its result only: its variable bindings are dropped and
-- the plan state and name supply rewound, so it leaves no trace in the IR.
-- The result's worlds may name dropped variables; use only their structure.
planProbe :: PlanM a -> PlanM a
planProbe act = do
  st0 <- get
  sup0 <- lift get
  r <- lift (openValue <$> scoped (fst <$> runStateT act st0))
  lift (put sup0)
  return r

-- | 'planEnumValues' with conjuncts absorbed (task
-- scene-count-conditional-edit-exponential). Each conjunct is pushed down an
-- arithmetic node into the one operand whose static footprint
-- ('planFootprint') holds all of its leaves while no other operand's touches
-- them, and at the bottom it is intersected into that operand's worlds
-- /before/ they are value-grouped. The grouped masses then already carry the
-- conjunct, and the operands stay leaf-disjoint, so nothing clashes: for a
-- count over the slots of a product scene observed slot by slot, this is the
-- DP over (slot, count so far). The operand receiving a conjunct is
-- enumerated ungrouped below that point ('planUngroupedLocally'), since its
-- own grouped masses would bake the leaves the conjunct constrains.
--
-- Returns the (value, world) pairs, the conjuncts not absorbed (to be
-- intersected by the caller as usual), and whether anything was absorbed.
-- Sound for any assignment: a conjunct intersected into some operand's
-- partition still yields a partition of (value, conjunct) outcomes.
planEnumAbsorb :: CompilerMetadata -> PlanEnv -> PlanConj -> Expr -> PlanM (Either String ([(IRExpr, PlanWorld)], PlanConj, Bool))
planEnumAbsorb meta env ks e
  | null ks = fmap (\ps -> (ps, [], False)) <$> planEnumValues meta env e
  | Expr _ (InjF (Named nm) args) <- e
  , Just f <- planArithOp nm (length args)
  , all (subtreeHasOcc (planEnvOccs env)) args
  , Just fps <- mapM (planFootprint meta env) args =
      let owner k = case [ i | (i, fp) <- zip [0 :: Int ..] fps, any (inRanges fp) (conjLeaves k) ] of
            [i] | all (inRanges (fps !! i)) (conjLeaves k), not (null (conjLeaves k)) -> Just i
            _ -> Nothing
          owned = [ (k, owner k) | k <- ks ]
          leftover = [ k | (k, Nothing) <- owned ]
      in if all (isNothing . snd) owned
        then fmap (\ps -> (ps, ks, False)) <$> planEnumValues meta env e
        else do
          rs <- forM (zip [0 :: Int ..] args) $ \(i, a) ->
            planEnumAbsorb meta env [ k | (k, Just j) <- owned, j == i ] a
          case sequence rs of
            Left why -> return (Left why)
            Right parts -> do
              let combos = filter (not . pwUnsat . snd)
                    [ (f (map fst c), foldl1 intersectPlanW (map snd c)) | c <- sequence [ ps | (ps, _, _) <- parts ] ]
              grouped <- planGroupValues combos
              return (Right (grouped, leftover ++ concat [ l | (_, l, _) <- parts ], True))
  | otherwise = do
      rawE <- planUngroupedLocally (planEnumValues meta env e)
      case rawE of
        Left why -> return (Left why)
        Right raw -> do
          let pairs = filter (not . pwUnsat . snd)
                [ (v, foldl intersectPlanW w combo) | (v, w) <- raw, combo <- sequence ks ]
          grouped <- planGroupValues pairs
          return (Right (grouped, [], True))

-- | 'planInvert' of a Bool condition against a polarity target, absorbing
-- conjuncts into it where it is a comparison of an arithmetic value with a
-- deterministic side ('planEnumAbsorb'); anything else is inverted as usual
-- and hands every conjunct back.
planInvertAbsorb :: CompilerMetadata -> PlanEnv -> PlanConj -> Expr -> PTarget -> PlanM (Either String ([PlanWorld], PlanConj, Bool))
planInvertAbsorb meta env ks c target = case c of
  Expr _ (InjF (Named op) [a, b])
    | op `elem` ["gt", "lt", "eq"], absorbable a, isDetSide b -> via op a b False
    | op `elem` ["gt", "lt", "eq"], absorbable b, isDetSide a -> via op b a True
  _ -> plain
  where
    occs = planEnvOccs env
    plain = fmap (\ws -> (ws, ks, False)) <$> planInvert meta env c target
    isDetSide x = not (subtreeHasOcc occs x) && pType (getTypeInfo x) == Deterministic
    absorbable x = case x of
      Expr _ (InjF (Named nm) args) -> isJust (planArithOp nm (length args)) && all (subtreeHasOcc occs) args
      _ -> False
    via op pe de flipped = do
      r <- planEnumAbsorb meta env ks pe
      case r of
        Left why -> return (Left why)
        Right (pairs, left, absorbed) -> do
          d <- planGenDet meta env de
          dv <- lift (mkVariable (if op == "eq" then "eq_rhs" else "cmp_rhs"))
          lift (setVariables [(dv, d)])
          let rt = rType (getTypeInfo pe)
              holds v = case op of
                "eq" -> planDetGuard rt v (PTPoint (IRVar dv))
                _    -> IROp (if (op == "gt") /= flipped then OpGreaterThan else OpLessThan) v (IRVar dv)
              tw = [ planAddGuard (holds v) w                    | (v, w) <- pairs ]
              fw = [ planAddGuard (IRUnaryOp OpNot (holds v)) w | (v, w) <- pairs ]
          return (Right (planBoolWorlds target tw fw, left, absorbed))

-- | The factored inversion of @if c then t else e@ against a point target,
-- for a plan-dependent condition and a branch whose observation factors
-- ('planConjShape'). Each branch's observation is kept as conjuncts, the
-- condition absorbs what it can of them ('planInvertAbsorb'), and the rest is
-- conjoined and flattened ('conjFlatten'). Dead-branch gating is decided on a
-- probe of the condition ('planProbe'), as the unfactored path decides it on
-- the condition's worlds: a branch whose polarity is statically impossible is
-- never traversed.
planInvertIfConj :: CompilerMetadata -> PlanEnv -> Expr -> Expr -> Expr -> PTarget -> PlanM (Either String [PlanWorld])
planInvertIfConj meta env c t e target = do
  probe <- planProbe (planInvertBool meta env c)
  case probe of
    Left why -> return (Left why)
    Right (cts0, cfs0) -> do
      let live = not . all pwUnsat
      wsT <- if live cts0 then branch t constTrueIR else return (Right [])
      wsE <- if live cfs0 then branch e constFalseIR else return (Right [])
      return ((++) <$> wsT <*> wsE)
  where
    -- The branch's conjuncts are first built as usual. A conjunct that comes
    -- back value-grouped has baked the leaves the condition's summands read,
    -- so absorbing it clashes; the branch is then rebuilt with its own
    -- grouping off ('planUngroupedLocally') and absorbed again. The grouped
    -- attempt is discarded without trace ('planAttempt').
    branch b pol = do
      r <- planAttempt (absorbInto False b pol)
      maybe (fst <$> absorbInto True b pol) return r
    absorbInto ungrouped b pol = do
      kE <- (if ungrouped then planUngroupedLocally else id) (planInvertConj meta env b target)
      case kE of
        Left why -> return (Left why, True)
        Right ks -> do
          cE <- planInvertAbsorb meta env ks c (PTPoint pol)
          case cE of
            Left why -> return (Left why, True)
            Right (cws, left, _) -> do
              ws <- conjFlatten (conjAdd (filter (not . pwUnsat) cws) left)
              return (Right ws, not (any pwClash cws))

-- | Run a traversal that reports whether its result is usable; when it is not,
-- discard it without trace (its bindings dropped, the plan state and name
-- supply rewound) and answer Nothing.
planAttempt :: PlanM (a, Bool) -> PlanM (Maybe a)
planAttempt act = either (const Nothing) Just <$> planAttemptEither ((\(r, ok) -> if ok then Right r else Left ()) <$> act)

-- | 'planAttempt' whose failure carries what the caller needs to retry: a
-- 'Right' is kept, a 'Left' is discarded without trace and returned.
planAttemptEither :: PlanM (Either e a) -> PlanM (Either e a)
planAttemptEither act = do
  st0 <- get
  sup0 <- lift get
  o <- lift (scoped (runStateT act st0))
  let (r, st1) = openValue o
  case r of
    Right _ -> void (lift (inline o)) >> put st1 >> return r
    Left _  -> lift (put sup0) >> put st0 >> return r

-- | Worlds of one constructor component whose sub-observation @s@ may be a
-- wildcard at run time (a partial-@ANY@ query such as @(ANY, 1.0)@): a world
-- leaving the component unconstrained when @s@ is @ANY@, and the component's
-- own worlds, each guarded on @s@ not being @ANY@, otherwise. The two guards
-- partition, and the not-@ANY@ test is the outermost guard of each world, so
-- nothing below it ever compares against the wildcard.
planAnySplit :: IRExpr -> [PlanWorld] -> [PlanWorld]
planAnySplit s ws =
  planAddGuard (IRUnaryOp OpIsAny s) (pw1 [])
    : map (planAddGuard (notIR (IRUnaryOp OpIsAny s))) ws

-- | Arithmetic InjFs that value enumeration ('planEnumValuesRaw') combines
-- pointwise, by name and arity: the IR of the forward function applied to
-- the operands' enumerated values. Every entry is total, so no applicability
-- guard is needed on an enumerated value.
planArithOp :: String -> Int -> Maybe ([IRExpr] -> IRExpr)
-- The arity errors below are invariants: the closures are only ever applied
-- to as many values as the arity they were selected for.
planArithOp nm 2
  | Just op <- lookup nm [("plus", OpPlus), ("plusI", OpPlus), ("mult", OpMult), ("multI", OpMult), ("max", OpMax)] =
      Just (\vs -> case vs of
                     [a, b] -> IROp op a b
                     _      -> error ("planArithOp: binary " ++ nm ++ " applied to " ++ show (length vs) ++ " values"))
planArithOp nm 1
  | nm `elem` ["neg", "negI"] = Just (unary (IRUnaryOp OpNeg))
  | nm == "double"            = Just (unary (\a -> IROp OpMult a (IRConst (VFloat 2))))
  where unary f vs = case vs of
          [a] -> f a
          _   -> error ("planArithOp: unary " ++ nm ++ " applied to " ++ show (length vs) ++ " values")
planArithOp _ _ = Nothing

-- | Is @e@ deterministic once the plan-bound variables are fixed? That is: it
-- draws no randomness of its own, so every copy of it denotes the same value
-- -- the one property that makes substituting it for a bound variable sound
-- under SPLL's eager @draw@ (a copy of a fresh draw would be a second,
-- independent draw). Plan-free subtrees answer from their 'pType'; a plan-bound
-- or specialized-parameter occurrence is deterministic by construction; an
-- InjF or @if@ is deterministic when its operands are; a call to a top-level
-- function is when the function draws nothing given deterministic arguments
-- ('detGenNames', from the call-graph fixpoint of 'SPLL.Typing.Determinism')
-- and its arguments are; a nested directly applied lambda is when its argument
-- is and its reduced body is. Anything else -- a neural read, a bare lambda
-- over the plan -- answers False, which only costs coverage.
planDetGivenPlan :: CompilerMetadata -> PlanEnv -> Expr -> Bool
planDetGivenPlan meta env = go
  where
    occs = planEnvOccs env
    go e
      | isJust (planEnvLookup env (chainName (getTypeInfo e))) = True
      | not (subtreeHasOcc occs e) = pType (getTypeInfo e) == Deterministic
    go (Expr _ (InjF _ args)) = all go args
    go (Expr _ (IfThenElse c t f)) = go c && go t && go f
    go (Expr _ (Apply (Expr _ (Lambda x b)) a)) = go a && go (substituteVar x a b)
    go e@(Expr _ (Apply _ _))
      | (Expr _ (Var n), args@(_:_)) <- flattenApplySpine e
      , isJust (lookup n (functions (compilingProgram meta)))
      , (n ++ "_gen") `Set.member` detGenNames meta = all go args
    go _ = False

-- | Beta-reduce a directly applied literal lambda met by the plan traversal:
-- an inner @draw x = a in b@, or a local function applied in place,
-- @(\\s -> p s) a@. The result is @b[x := a]@, traversed in its place.
--
-- Sound exactly when @a@ is deterministic given the plan ('planDetGivenPlan'):
-- then every copy of @a@ reads the same plan leaves and computes the same
-- value, so the eager binding and its substitution agree. A random @a@ is
-- refused -- two copies of it would be two independent draws.
--
-- This descends into a @draw@, which the traversal otherwise never does, and
-- 'planFactorExternals' relies on that: a factor is refused if it reads a
-- random local of the ambient scope, because the traversal cannot see where
-- else that local's single draw is used. Substitution keeps the guard
-- correct rather than weakening it: @x@ does not survive into the reduced
-- body, so no new local enters the scope any factor could read, and the only
-- bindings reduced are those whose value is not a draw at all.
planBetaReduce :: CompilerMetadata -> PlanEnv -> String -> Expr -> Expr -> Either String Expr
planBetaReduce meta env x b a
  | planDetGivenPlan meta env a = Right (substituteVar x a b)
  | otherwise = Left ("a binding inside the plan traversal is not deterministic given the plan-bound variables "
                      ++ "(substituting it would duplicate its draw): " ++ x ++ " = " ++ planNodeName a)

-- | Open a directly applied literal lambda met by the plan traversal: either
-- beta-reduce it ('planBetaReduce', its argument deterministic given the plan)
-- or, when its argument is a fresh neural read, make that read a second plan
-- of the same traversal (task plan-pairwise-across-separate-neural-reads).
--
-- @draw a = readX s1 in draw b = readX s2 in a < b@ is the shape: one read per
-- object, compared pairwise. Two reads are independent draws, so their joint
-- plan is the concatenation of the two plans and a world's mass is the
-- product over the leaves it constrains, whichever read they belong to. The
-- inner read therefore gets its own disjoint range of flat offsets (from
-- 'psNextOff'), its raw logit vector a binding of its own ('psRaws', read by
-- 'planRawRead'), and its bound variable a 'PBPlan' entry in the environment;
-- the body is then traversed as usual. A comparison of a leaf of each read is
-- the same 'pwPairs' difference Gaussian as one inside a single read, and a
-- world that leaves the inner read unconstrained measures its free marginal of
-- 1.
--
-- Each traversal of the binding opens a fresh range. That matches evaluation:
-- the traversal visits a binding once per world family it builds, and two
-- visits of the same syntax (two arms of an @if@, two values of a split) are
-- alternatives, whose worlds are summed and never intersected.
--
-- Refused, with a diagnostic, and so falling back exactly as before:
--
-- * inside a specialized function (a non-empty 'psStack'): specializations
--   are memoized by plan offsets and deterministic arguments, so two calls of
--   one helper would share one range and their reads be counted as one draw;
-- * a symbol argument that is not plan-free and deterministic, since the read
--   is bound once, ahead of every world.
planOpenBinding :: CompilerMetadata -> PlanEnv -> Expr -> String -> Expr -> Expr -> PlanM (Either String (PlanEnv, Expr, [PLeafCon]))
planOpenBinding meta env lam x b a = case planBetaReduce meta env x b a of
  Right b' -> return (Right (env, b', []))
  Left why
    | Just (nnName, plan, symArg, readNode) <- planProjectedReadOf meta a -> do
        stack <- gets psStack
        let symFree = not (subtreeHasOcc (planEnvOccs env ++ planEnvDetOccs env) symArg)
                      && pType (getTypeInfo symArg) == Deterministic
        if not (null stack)
          then return (Left ("a neural read inside a specialized function is not supported by the plan traversal "
                             ++ "(its specializations are shared between calls, which would merge independent reads): "
                             ++ x ++ " = " ++ planNodeName a))
          else if not symFree
            then return (Left ("a nested neural read's argument is not deterministic and free of the plan-bound variables: "
                               ++ x ++ " = " ++ planNodeName a))
            else do
              sym <- planGenDet meta env symArg
              raw <- lift (mkVariable "nn_raw")
              lift (setVariables [(raw, IRApply (IRVar nnName) sym)])
              off <- gets psNextOff
              modify (\st -> st { psRaws = psRaws st ++ [(off, raw)], psNextOff = off + getSize plan })
              let fcd = fcData meta
                  lamCN = chainName (getTypeInfo lam)
                  resolvedCN = case findEquivalentExpression fcd lamCN of
                    Just (rCN, LambdaInfo _ _, _) -> rCN
                    _ -> lamCN
                  occs = fromMaybe [] (Map.lookup resolvedCN (lambdaVarOccurrences fcd))
              -- A projected read binds its slice, the accessors' constructor
              -- flags constraining every world of the body.
              return ((\(ref, cons) -> ((occs, PBPlan ref) : env, b, cons))
                        <$> planProjectedSlice meta plan off readNode a)
    | otherwise -> return (Left why)

-- | Share one plan-dependent value among the children of a node (task
-- plan-fold-disjunction-of-comparisons-blowup).
--
-- A sub-expression that is deterministic given the plan but is not itself a
-- plan slice -- a fold's result, @checksumSum 1 ds@ -- denotes one value
-- however many times it is spelled. Traversed once per spelling, as
-- @(f ds == 0) || (f ds == 10)@ or the copies 'planBetaReduce' makes of
-- @draw s = f ds in (s == 0) || (s == 10)@ would be, each copy enumerates the
-- value separately, and the value grouping bakes the same leaves into both
-- copies' worlds. Intersecting them is then a clash, and the traversal reruns
-- with grouping off -- one world per scene path, exponential in the fold's
-- depth.
--
-- Instead, when such a sub-expression occurs in two or more children of this
-- node (it is shared HERE, not merely inside one child, which splits it at a
-- lower node and keeps the split local), its (value, world) pairs are
-- enumerated once ('planEnumValues'), every occurrence is replaced by a fresh
-- variable (the nodes it frees of the plan re-typed 'Deterministic'), and the node is
-- traversed once per value with that variable bound 'PBDet' to it. This is the
-- value split 'planResolveApply' performs for a helper applied to a fold result
-- (@isValid (checksumSum 1 ds)@), applied to an implicit binding instead of a
-- call argument; soundness is the same. The value worlds partition the
-- outcomes, every occurrence evaluates to that value within a world (it is
-- deterministic given the plan), and given the value the node's worlds
-- partition its own, so intersecting each case's worlds with its value world is
-- again a partition. A node that also reads the value's leaves some other way
-- clashes as before and reruns ungrouped; nothing new is unsound.
--
-- Occurrences are searched and replaced outside lambdas only, so every one
-- sees the same bindings. Candidates are tried outermost first; if the first
-- shared one cannot be enumerated the node is traversed as before (Nothing),
-- so this only ever adds coverage (at worst leaving the failed enumeration's
-- bindings dead in the emitted code).
planShareSplit :: CompilerMetadata -> PlanEnv -> Expr
               -> (CompilerMetadata -> PlanEnv -> Expr -> PlanM (Either String [(a, PlanWorld)]))
               -> PlanM (Maybe (Either String [(a, PlanWorld)]))
planShareSplit meta env e k = case sharedCand of
  Nothing -> return Nothing
  Just s -> do
    vsE <- planEnumValues meta env s
    case vsE of
      Left _ -> return Nothing
      Right pairs -> do
        x <- lift (mkVariable "shared")
        let rty = rType (getTypeInfo s)
        let meta' = meta { typeEnv = (x, (rty, False)) : typeEnv meta }
        let e' = replaceOcc s x e
        rs <- forM pairs $ \(v, w) -> do
          vb <- case v of
            IRConst _ -> return v
            IRVar _   -> return v
            _ -> do
              nm <- lift (mkVariable "shared_val")
              lift (setVariables [(nm, v)])
              return (IRVar nm)
          r <- k meta' (([], PBDet x vb) : env) e'
          return (inCase w <$> r)
        return (Just (concat <$> sequence rs))
  where
    occs = planEnvOccs env
    kids = case e of
      Expr _ (Lambda _ _) -> []
      _ -> getSubExprs e
    -- sub-expressions outside lambdas, outermost first
    subterms (Expr _ (Lambda _ _)) = []
    subterms t = t : concatMap subterms (getSubExprs t)
    isCand t = case t of
      Expr _ (Var _) -> False
      _ -> subtreeHasOcc occs t
           && isNothing (planEvalRef meta env t)
           && not (isArrowT (rType (getTypeInfo t)))
           && planDetGivenPlan meta env t
    isArrowT (TArrow _ _) = True
    isArrowT _            = False
    inKid t kid = any (sameTerm t) (subterms kid)
    -- Two children whose worlds are intersected. An if's two arms are not:
    -- they are alternatives in disjoint worlds, so copies in both arms never
    -- meet and cannot clash, and splitting there only re-traverses the node
    -- once per value. In a recursive fold that branches into the same
    -- recursive call from both arms (planEnumRecJointState's go) that was
    -- the whole recursion's value set enumerated at every level: 2 s -> 36 s.
    meet i j = i /= j && not (isIf && i > 0 && j > 0)
    isIf = case e of
      Expr _ IfThenElse{} -> True
      _ -> False
    sharedCand = listToMaybe
      [ t | (i, kid) <- zip [0 :: Int ..] kids, t <- subterms kid
          , any (\(j, kid') -> meet i j && inKid t kid') (zip [0 ..] kids)
          , isCand t ]
    -- Replace the occurrences by the variable. A node the replacement leaves
    -- free of plan occurrences was deterministic given the plan before it
    -- ('planDetGivenPlan': det InjF/if, a det-generating call, ...), so it is
    -- now deterministic outright and is re-typed as such here, directly, on
    -- 'planDetGivenPlan''s verdict (the syntactic re-typing this module used
    -- to have stopped at a call such as @isValidB x@).
    replaceOcc s x t
      | sameTerm s t = Expr ((getTypeInfo t) { pType = Deterministic }) (Var x)
      | Expr _ (Lambda _ _) <- t = t
      | otherwise =
          let t'@(Expr ti' n') = setSubExprs t (map (replaceOcc s x) (getSubExprs t))
          in if not (subtreeHasOcc occs t') && planDetGivenPlan meta env t
               then Expr (ti' { pType = Deterministic }) n'
               else t'
    inCase w ps
      | planWorldTrivial w = ps
      | otherwise = filter (not . pwUnsat . snd) [ (a, intersectPlanW w bw) | (a, bw) <- ps ]

-- | A type whose observation cannot be a partial wildcard: the node types at
-- which 'planInvert' may split on a shared value ('planShareSplit').
planScalarType :: RType -> Bool
planScalarType rt = rt `elem` [TBool, TInt, TFloat]

-- | Structural equality of two expressions, ignoring every annotation.
sameTerm :: Expr -> Expr -> Bool
sameTerm (Expr _ n1) (Expr _ n2) =
  fmap (const ()) n1 == fmap (const ()) n2
    && and (zipWith sameTerm (foldr (:) [] n1) (foldr (:) [] n2))

-- | Canonical (outcome-True, outcome-False) worlds of a Bool-valued node.
planInvertBool :: CompilerMetadata -> PlanEnv -> Expr -> PlanM (Either String ([PlanWorld], [PlanWorld]))
planInvertBool meta env e = do
  t <- planInvert meta env e (PTPoint constTrueIR)
  f <- planInvert meta env e (PTPoint (IRConst (VBool False)))
  return ((,) <$> t <*> f)

-- | The milestone-4 value-grouped DP ('planGroupValues') applied to the Bool
-- path. A predicate's (True-worlds, False-worlds) pair is already a partition
-- by value -- the same precondition the counting-fold DP relies on -- so each
-- polarity's worlds may be collapsed into one world carrying their summed
-- mass. Without this a per-level DISJUNCTION multiplies the shared recursive
-- continuation instead of summing beside it: a predicate whose per-level test
-- reaches its recursive call through @c@ disjoint worlds (an @Object@ ADT with
-- @c@ constructors, or a @&&@ over two plan leaves) enumerates @c^depth@
-- worlds. Grouping restores the distributive law -- @P(f k) = [sum of the
-- level's local worlds] * P(f (k+1))@ -- making it polynomial.
--
-- Soundness is exactly 'planGroupValues'' (partition, 'commonDiscreteCons'
-- kept live, gated on 'psMerge'); this only supplies Bool-valued pairs to it.
planGroupBool :: ([PlanWorld], [PlanWorld]) -> PlanM ([PlanWorld], [PlanWorld])
planGroupBool (ts, fs) = do
  grouped <- planGroupValues ([(constTrueIR, w) | w <- ts] ++ [(constFalseIR, w) | w <- fs])
  return ( [w | (v, w) <- grouped, v == constTrueIR]
         , [w | (v, w) <- grouped, v /= constTrueIR] )

-- | Fold an IR value expression into a constant Value, when possible.
-- Counting-fold values are always statically foldable (literal increments
-- combined by plus); anything else is left ungrouped by the value DP
-- ('planGroupValues').
--
-- This carries a substitution environment because of how deterministic
-- sub-expressions are GENERATED, not because the language needs one. A fold
-- that threads an automaton STATE through deterministic arguments decides its
-- result with an if-chain over those arguments (@if red then 1 else if met ==
-- 1 then 2 else 0@), and the @==@ InjF emits its operands as let-bindings
-- rather than inline: @let a = 0 in let b = 1 in a == b@. Folding only
-- 'IRConst'/'OpPlus'/'OpMult' therefore returned Nothing for the whole value,
-- 'planGroupValues' classified the pair unmergeable, and the DP never fired at
-- any recursion level -- measured as a CONSTANT number of merges (12) from
-- depth 4 to depth 6 while the pair count grew 22 -> 342, of which 341 were
-- kept ungrouped. Specialization memoization was never the problem there
-- (measured 19 distinct keys at depth 4, 31 at depth 6 -- linear, ~6 per level,
-- exactly the joint states); the pair list was.
--
-- The environment holds let-bound constants met while folding, seeded by the
-- caller with the specialization arguments of known value ('psDetConsts').
foldConstIn :: [(String, IRValue)] -> IRExpr -> Maybe IRValue
foldConstIn _   (IRConst v) = Just v
foldConstIn env (IRVar n)   = lookup n env
foldConstIn env (IRLetIn n v b) = do
  vv <- foldConstIn env v
  foldConstIn ((n, vv) : env) b
foldConstIn env (IRIf c t e) = do
  b <- staticBoolIn env c
  foldConstIn env (if b then t else e)
foldConstIn env (IROp op a b) = do
  va <- foldConstIn env a
  vb <- foldConstIn env b
  case op of
    OpPlus -> num (+) va vb
    OpSub  -> num (-) va vb
    OpMult -> num (*) va vb
    OpEq   -> Just (VBool (va == vb))
    _      -> Nothing
  where
    num f (VFloat x) (VFloat y) = Just (VFloat (f x y))
    num f (VInt  x)  (VInt  y)  = Just (VInt (round (f (fromIntegral x :: Double) (fromIntegral y))))
    num _ _ _                   = Nothing
-- Source subtraction @a - b@ desugars to @plus a (neg b)@, i.e. IR
-- @OpPlus a (OpNeg b)@, so without this case an accumulator updated by
-- subtraction (@checksumSum (4 - w)@) never folds and the M4 grouping merges
-- nothing below the first level (task plan-fold-subtraction-accumulator-blowup).
foldConstIn env (IRUnaryOp OpNeg a) = do
  va <- foldConstIn env a
  case va of
    VFloat x -> Just (VFloat (negate x))
    VInt x   -> Just (VInt (negate x))
    _        -> Nothing
foldConstIn _ _ = Nothing

-- | 'staticBool' under the same environment, so a condition spelled as a
-- let-bound comparison decides just as an inline one does.
staticBoolIn :: [(String, IRValue)] -> IRExpr -> Maybe Bool
staticBoolIn env e = case foldConstIn env e of
  Just (VBool b) -> Just b
  _              -> staticBool e

-- | Milestone-4 value-grouped DP: collapse (value, world) pairs that share a
-- statically-known value into one world carrying the summed mass, bound to a
-- fresh IR variable so the mass is shared rather than re-inlined at every
-- recursion level. This is what turns counting folds from 2^depth enumerated
-- worlds into O(depth) value groups per level -- the
-- [[materialized-marginals-semiring]] idea in its first concrete consumer.
-- Soundness rests on three things: the (value, world) pairs are a partition, so
-- summing a same-value subset is exactly P(value = v); constraints shared
-- identically by every world of a group stay LIVE ('commonDiscreteCons') so an
-- outer re-constraint still dedups; and the residual leaves baked into the
-- mass are recorded ('pwBaked'), so anything re-constraining one of them is
-- caught as a clash and the traversal reruns with merging off ('psMerge',
-- 'planWitnessApply'). Only all-dim-0, uncoupled worlds with a foldable value
-- are merged; multi-world groups collapse (a singleton keeps its constraints, so no
-- premature commitment), and anything non-foldable or carrying a point/pair
-- constraint passes through untouched.
planGroupValues :: [(IRExpr, PlanWorld)] -> PlanM [(IRExpr, PlanWorld)]
planGroupValues pairs = do
  merge <- gets psMerge
  raws <- gets psRaws
  consts <- gets psDetConsts
  sr <- gets psSemiring
  let (mergeable, keep) = partitionEithers (map (classify consts) pairs)
      -- group same-value worlds, keeping ascending value-key order for
      -- reproducible IR
      grouped = Map.elems (Map.fromListWith comb mergeable)
  if not merge
    -- unsafe to collapse (the fold shares leaves with a sibling predicate);
    -- keep the milestone-2 world-per-path enumeration unchanged
    then return pairs
    else do
      merged <- mapM (mergeGroup sr raws) grouped
      return (merged ++ keep)
  where
    -- the value may read specialization argument variables of known value
    -- (a threaded deterministic accumulator); see 'psDetConsts'
    classify consts (ve, w)
      | Just v <- foldConstIn consts ve, canMerge w = Left (show v, (v, [w]))
      | otherwise                                   = Right (ve, w)
    -- A world carrying an independent sub-inference factor is never merged:
    -- 'planWorldMass' (which is what a group's collapsed mass is built from)
    -- measures the plan leaves only, so baking a group would silently drop
    -- the factor. Such worlds pass through ungrouped.
    canMerge w = null (pwPairs w) && null (pwSubFactors w) && not (any isPt (pwCons w))
    isPt PLeafPt{} = True
    isPt _         = False
    comb (v, ws1) (_, ws2) = (v, ws1 ++ ws2)
    mergeGroup _ _ (v, [w]) = return (IRConst v, w)
    -- Merge same-value worlds. Constraints shared identically by every world
    -- in the group (a discrete leaf region with the same slots+guards -- in
    -- practice the recursion's accessor/constructor flags) are kept LIVE on the
    -- collapsed world, so an outer context re-constraining that leaf still
    -- dedups via 'intersectLeafCon' instead of double-counting it. Only the
    -- residual (the internal randomness that varies across the group, disjoint
    -- from anything constrained outside) is baked into the summed mass factor.
    mergeGroup sr raws (v, ws) = do
      let common = planCommonDiscreteCons ws
          residual w = w { pwCons = filter (\c -> not (any (planConEq c) common)) (pwCons w) }
      let groupMass = sumAllSR sr (map (planWorldMass sr raws . residual) ws)
      mv <- lift (mkVariable "cnt_mass")
      lift (setVariables [(mv, groupMass)])
      -- the residual leaves are now hidden inside the mass: record them, with
      -- whatever the members had already baked, so a later constraint on one
      -- of them is caught as a double count ('pwBaked')
      let baked = nub (concatMap (\w -> map plcBase (pwCons (residual w)) ++ pwBaked w) ws)
      return (IRConst v, PlanWorld [] common [] [WMass (IRVar mv)] baked (any pwClash ws))

-- | Discrete leaf constraints present (identically) in every world's cons:
-- what a collapsed group keeps live ('planGroupValues', 'planFieldProduct').
planCommonDiscreteCons :: [PlanWorld] -> [PLeafCon]
planCommonDiscreteCons (w:ws') =
  [ c | c <- pwCons w, isDiscrete c, all (\w' -> any (planConEq c) (pwCons w')) ws' ]
  where isDiscrete PLeafCon{} = True
        isDiscrete PLeafEq{}  = True
        isDiscrete _          = False
planCommonDiscreteCons [] = []

planConEq :: PLeafCon -> PLeafCon -> Bool
planConEq (PLeafCon b1 s1) (PLeafCon b2 s2) = b1 == b2 && s1 == s2
planConEq (PLeafEq b1 _ _ x1 p1 _) (PLeafEq b2 _ _ x2 p2 _) = b1 == b2 && x1 == x2 && p1 == p2
planConEq _ _ = False

-- | The worlds of a constructed value, from its fields' worlds: their
-- cross-intersection. Each field's worlds partition that field's ways of
-- meeting its sub-observation, so the cross product is a partition of the
-- whole -- but its size is the PRODUCT of the fields' world counts, which for
-- a per-slot edit over an N-slot scene (@Scene (f (o1 sc)) .. (f (oN sc))@,
-- task scene-float-passthrough-edit-exponential) is c^N.
--
-- When two or more fields have several worlds, each such field is instead
-- collapsed to ONE world before intersecting: a field's mass is the sum of
-- its worlds' masses, and since the sum over the cross product of products is
-- the product of the per-field sums (distributivity, which the dimension-
-- aware 'mixP' / 'prodP' pair also satisfies), the measure is unchanged.
-- What a field's worlds share identically ('planCommonDiscreteCons', e.g. the
-- scene's own constructor flag) stays live; the residual is measured once
-- and carried as a factor -- a 'WMass' when every world is dim 0 and
-- uncoupled (so an enclosing value DP can still merge it), else a whole
-- measured 'PResult' ('measurePlanWorlds', which handles point densities and
-- couplings). That is sound exactly when nothing else constrains the residual
-- leaves: they are recorded in 'pwBaked', and meeting one again is a clash on
-- which 'planWitnessApply' reruns with 'psFactor' off -- the cross product
-- as before. A field holding an over-coupled world is never collapsed, so
-- 'pwOverCoupled' still sees it at the end.
planFieldProduct :: [[PlanWorld]] -> PlanM [PlanWorld]
planFieldProduct wss = do
  factor <- gets psFactor
  let wss' = map (filter (not . pwUnsat)) wss
      multi = length (filter ((> 1) . length) wss')
  if not factor || multi < 2
    then return (foldl liveIntersects [pw1 []] wss)
    else do
      collapsed <- mapM collapseField wss'
      return (foldl liveIntersects [pw1 []] collapsed)
  where
    collapseField :: [PlanWorld] -> PlanM [PlanWorld]
    collapseField ws
      | length ws <= 1 || any (isJust . pwOverCoupled) ws = return ws
      | otherwise = do
          sr <- gets psSemiring
          raws <- gets psRaws
          modify (\st -> st { psFactored = True })
          let common = planCommonDiscreteCons ws
              residual w = w { pwCons = filter (\c -> not (any (planConEq c) common)) (pwCons w) }
              rs = map residual ws
              baked = nub (concatMap pwLeaves rs)
              clash = any pwClash ws
          if all mergeable rs
            then do
              mv <- lift (mkVariable "field_mass")
              lift (setVariables [(mv, sumAllSR sr (map (planWorldMass sr raws) rs))])
              return [PlanWorld [] common [] [WMass (IRVar mv)] baked clash]
            else do
              -- Measured in its own scope, its bindings carried by the
              -- factor, so whichever world it joins binds them under that
              -- world's guards ('measurePlanWorlds').
              o <- lift (scoped (measurePlanWorlds sr raws rs))
              return [PlanWorld [] common [] [WFactor o] baked clash]
    mergeable w = null (pwPairs w) && null (pwSubFactors w) && not (any isPt (pwCons w))
    isPt PLeafPt{} = True
    isPt _         = False

-- | Enumerate the possible values of a plan-dependent expression as
-- (value, world) pairs -- the milestone-2 mechanism behind counting folds.
-- The worlds partition the plan-consistent outcomes (every fork below is a
-- partition), so a consumer may guard each value independently and sum.
-- Values are IR expressions, usually constants; arithmetic combines them
-- unfolded (constant folding is left to the optimizer). The result is passed
-- through the milestone-4 value DP ('planGroupValues') so same-value worlds
-- collapse at every level -- without it counting folds are 2^depth.
planEnumValues :: CompilerMetadata -> PlanEnv -> Expr -> PlanM (Either String [(IRExpr, PlanWorld)])
planEnumValues meta env planBodyExpr = do
  r <- planEnumValuesRaw meta env planBodyExpr
  case r of
    Left why    -> return (Left why)
    Right pairs -> Right <$> planGroupValues pairs

-- | The (value, world) pairs of an arithmetic node's operands, for the caller
-- to cross. Each operand is grouped ('planEnumValues') unless that bakes a
-- leaf a sibling operand also reads: in @(if isA o then 1 else 0) + (if isT o
-- then 1 else 0)@ with @isA o = if isBlue (color o) then isCube (shape o) else
-- False@ and @isT o = isRed (color o)@, @isA@'s False group bakes @color@,
-- which @isT@ constrains. Crossing them used to clash and rerun the whole
-- traversal ungrouped (task count-fold-field-tested-in-two-branches-
-- exponential); now only such an operand is redone with its own grouping off
-- ('planUngroupedLocally'), the grouped attempt discarded without trace
-- ('planAttemptEither'). Operands that do not collide are enumerated exactly
-- as before.
planEnumOperands :: CompilerMetadata -> PlanEnv -> [Expr] -> PlanM (Either String [[(IRExpr, PlanWorld)]])
planEnumOperands meta env args = do
  r <- planAttemptEither $ do
    vssE <- mapM (planEnumValues meta env) args
    return $ case sequence vssE of
      Left why -> Right (Left why)
      Right vss -> case culprits vss of
        [] -> Right (Right vss)
        is -> Left is
  case r of
    Right vssE -> return vssE
    Left is -> fmap sequence . forM (zip [0 :: Int ..] args) $ \(i, a) ->
      (if i `elem` is then planUngroupedLocally else id) (planEnumValues meta env a)
  where
    -- operands with a live world whose baked leaves a sibling's world reads
    culprits vss =
      [ i | (i, ws) <- zip [0 :: Int ..] (map (map snd) vss)
          , any (\(j, ws') -> i /= j && any (\w -> any (collides w) ws') ws) (zip [0 ..] (map (map snd) vss)) ]
    collides w w' = not (null (pwBaked w)) && touchesBaked (pwBaked w) w'
                    && not (pwUnsat (intersectPlanW w w'))

planEnumValuesRaw :: CompilerMetadata -> PlanEnv -> Expr -> PlanM (Either String [(IRExpr, PlanWorld)])
planEnumValuesRaw meta env bodyExpr
  | not (subtreeHasOcc occs bodyExpr) =
      if pType (getTypeInfo bodyExpr) == Deterministic
        then do
          ir <- planGenDet meta env bodyExpr
          return (Right [(ir, pw1 [])])
        else return (Left ("a subtree independent of the plan-bound variables draws fresh randomness: " ++ planNodeName bodyExpr))
  | Just refE <- planEvalRef meta env bodyExpr = return $ case refE of
      Left why -> Left why
      Right (PlanRef (Discretes _ (MultiDiscretes vals)) off, cons) ->
        Right [ (IRConst (valueToIR v), pw1 (insertLeafCon (PLeafCon off [(i, constTrueIR)]) cons))
              | (i, v) <- zip [0..] vals ]
      Right _ -> Left "value enumeration is only supported for enum plan leaves"
  | otherwise = do
      shared <- planShareSplit meta env bodyExpr planEnumValuesRaw
      maybe (planEnumValuesNode meta env bodyExpr) return shared
  where
    occs = planEnvOccs env

-- | 'planEnumValuesRaw' at a plan-dependent node that is neither a plan slice
-- nor split on a shared value: dispatch on the node.
planEnumValuesNode :: CompilerMetadata -> PlanEnv -> Expr -> PlanM (Either String [(IRExpr, PlanWorld)])
planEnumValuesNode meta env bodyExpr = case bodyExpr of
      Expr _ (IfThenElse c t e)
        | not (subtreeHasOcc occs c) && pType (getTypeInfo c) == Deterministic -> do
            g <- planGenDet meta env c
            vsT <- planEnumValues meta env t
            vsE <- planEnumValues meta env e
            return ((\ts es -> [ (v, planAddGuard g w)                    | (v, w) <- ts ]
                            ++ [ (v, planAddGuard (IRUnaryOp OpNot g) w) | (v, w) <- es ]) <$> vsT <*> vsE)
        | subtreeHasOcc occs c -> do
            cb <- planInvertBool meta env c
            case cb of
              Left why -> return (Left why)
              Right (cts0, cfs0) -> do
                -- same dead-branch gating as in planInvert
                let cts = filter (not . pwUnsat) cts0
                let cfs = filter (not . pwUnsat) cfs0
                vsT <- if null cts then return (Right []) else branchValues cts t
                vsE <- if null cfs then return (Right []) else branchValues cfs e
                return $ do
                  ts <- vsT
                  es <- vsE
                  return (livePairs [ (v, intersectPlanW cw w) | cw <- cts, (v, w) <- ts ]
                       ++ livePairs [ (v, intersectPlanW cw w) | cw <- cfs, (v, w) <- es ])
        | otherwise -> return (Left "an if condition independent of the plan-bound variables draws fresh randomness")
      Expr _ (InjF (Named nm) [a, b]) | Just op <- arithOp nm -> do
        vsE <- planEnumOperands meta env [a, b]
        return ((\vs -> livePairs [ (IROp op va vb, intersectPlanW wa wb) | [(va, wa), (vb, wb)] <- sequence vs ]) <$> vsE)
      -- The remaining arithmetic ('planArithOp'), combined the same way: the
      -- cross product of the operands' value worlds.
      Expr _ (InjF (Named nm) args) | Just f <- planArithOp nm (length args) -> do
        vssE <- planEnumOperands meta env args
        return (map (\combo -> (f (map fst combo), foldl1 intersectPlanW (map snd combo)))
                  . filter (not . pwUnsat . foldl1 intersectPlanW . map snd) . sequence <$> vssE)
      Expr _ (Apply lam@(Expr _ (Lambda x b)) a) -> do
        opened <- planOpenBinding meta env lam x b a
        case opened of
          Left why -> return (Left why)
          Right (env', b', cons) -> fmap (map (fmap (addSliceCons cons))) <$> planEnumValues meta env' b'
      Expr _ (Apply {}) -> do
        specsE <- planResolveApply meta env bodyExpr
        case specsE of
          Left why -> return (Left why)
          Right specs -> fmap concat . sequence <$> mapM enumSpec specs
      _ -> return (Left ("unsupported node in plan value enumeration: " ++ planNodeName bodyExpr))
  where
    occs = planEnvOccs env
    arithOp n = lookup n [("plus", OpPlus), ("mult", OpMult)]
    livePairs = filter (not . pwUnsat . snd)
    -- A branch's values under a plan-dependent condition. Grouped, a branch
    -- may bake a leaf the condition's worlds constrain again: in
    -- @if isBlue (color o) then .. else (if isRed (color o) then (if isX0 (xb
    -- o) then 1 else 0) else 0)@ the else branch's value-0 group bakes
    -- @color@, the outer condition's False worlds re-constrain it, and the
    -- clash used to rerun the whole traversal ungrouped (exponential in a
    -- count fold's depth; task count-fold-field-tested-in-two-branches-
    -- exponential). Such a branch is taken with its own top level ungrouped
    -- instead, so the enclosing grouping runs after the condition is in; the
    -- grouped attempt is discarded without trace ('planAttempt'). A branch
    -- that does not clash is enumerated as before.
    branchValues cws b = do
      r <- planAttempt (do
             vs <- planEnumValues meta env b
             return (vs, either (const True) (not . any (clashesWith cws . snd)) vs))
      maybe (planEnumValuesRaw meta env b) return r
    clashesWith cws w =
      any (\cw -> let iw = intersectPlanW cw w
                  in pwClash iw && not (pwClash cw || pwClash w || pwUnsat iw)) cws
    -- one case of the call's argument value split ('planResolveApply'): the
    -- callee's (value, world) pairs, each intersected with the case's world
    enumSpec (spec, splitW)
      | rType (getTypeInfo bodyExpr) == TBool = do
          r <- planSpecializeBool spec
          return ((\(tw, fw) -> live ([ (constTrueIR, inCase w)          | w <- tw ]
                                   ++ [ (IRConst (VBool False), inCase w) | w <- fw ])) <$> r)
      | otherwise = do
          r <- planSpecializeEnum spec
          return ((\pairs -> live [ (v, inCase w) | (v, w) <- pairs ]) <$> r)
      where
        -- an unsplit call is left exactly as before (no intersection, no
        -- filtering), so its IR does not change
        split = not (planWorldTrivial splitW)
        inCase w = if split then intersectPlanW splitW (addSpecCons spec w) else addSpecCons spec w
        live = if split then livePairs else id

-- | A resolved user-function application, ready to specialize: the callee's
-- parameter frame, its body, the memo key, the plan-descent measure, the
-- call-site accessor constraints of its arguments, and the metadata extended
-- with the callee's parameters (so det subtrees inside the body compile).
data PlanSpec = PlanSpec
  { spEnv   :: PlanEnv
  , spBody  :: Expr
  , spKey   :: PlanSpecKey
  , spDepth :: Int
  , spCons  :: [PLeafCon]
  , spMeta  :: CompilerMetadata
  }

-- | Fold the call-site accessor constraints (e.g. the SCons flag implied by
-- @f (rest s)@) into a world produced by the callee.
addSpecCons :: PlanSpec -> PlanWorld -> PlanWorld
addSpecCons spec w = w { pwCons = foldr insertLeafCon (pwCons w) (spCons spec)
                       , pwClash = pwClash w || any ((`elem` pwBaked w) . plcBase) (spCons spec) }

-- | Resolve a user-function application into a specialization: the callee
-- must be a directly-applied (saturated) top-level function, and each
-- argument either an accessor chain into the plan (bound 'PBPlan') or
-- deterministic given scope (generated at the call site, bound 'PBDet').
--
-- A third kind of argument -- plan-dependent but not an accessor chain, such
-- as a fold's result passed to a helper (@isValid (checksumSum 1 ds)@) -- is
-- handled by a case split on its value (task
-- plan-fold-result-through-helper-crashes): the argument's (value, world)
-- pairs are enumerated ('planEnumValues'), and the callee is specialized once
-- per value combination with the argument bound as that deterministic value.
-- The value worlds partition the argument's outcomes and, given the value, the
-- callee's worlds partition its own, so pairing each specialization with its
-- value world (by intersection) is again a partition. The consumer intersects
-- the returned world into every world of the matching specialization. A call
-- whose arguments need no split returns one specialization under the
-- unconstrained world, so its IR is unchanged.
planResolveApply :: CompilerMetadata -> PlanEnv -> Expr -> PlanM (Either String [(PlanSpec, PlanWorld)])
planResolveApply meta env planBodyExpr = do
  r0 <- planResolveApplyWith meta env [] planBodyExpr
  case r0 of
    Left why -> return (Left why)
    Right (Right spec) -> return (Right [(spec, pw1 [])])
    Right (Left splits) -> do
      vssE <- mapM enumArg splits
      case sequence vssE of
        Left why -> return (Left why)
        Right vss -> do
          let combos = [ (map fst c, foldl intersectPlanW (pw1 []) (map snd c)) | c <- sequence vss ]
          rs <- mapM specAt (filter (not . pwUnsat . snd) combos)
          return (sequence rs)
  where
    enumArg (i, argE) = do
      vs <- planEnumValues meta env argE
      return $ case vs of
        Left why -> Left ("call argument is neither a plan slice (accessor chain) nor deterministic given scope: "
                          ++ planNodeName argE ++ ", and its values could not be enumerated: " ++ why)
        Right pairs -> Right [ ((i, v), w) | (v, w) <- pairs ]
    specAt (overrides, w) = do
      r <- planResolveApplyWith meta env overrides planBodyExpr
      return $ case r of
        Left why         -> Left why
        Right (Right sp) -> Right (sp, w)
        -- every split argument has an override, so none can be left over
        Right (Left _)   -> Left "internal: a call argument still needs a value split after splitting"

-- | 'planResolveApply' for one fixed assignment of the value-split arguments:
-- @overrides@ binds an argument position to the deterministic value it takes
-- in this case of the split. Returns @Left positions@ (without generating
-- anything) when some argument not in @overrides@ needs a split.
planResolveApplyWith :: CompilerMetadata -> PlanEnv -> [(Int, IRExpr)] -> Expr
                     -> PlanM (Either String (Either [(Int, Expr)] PlanSpec))
planResolveApplyWith meta env overrides planBodyExpr = case collectApply planBodyExpr [] of
  Nothing -> return (Left ("unsupported callee in plan traversal (only directly-applied top-level functions can be specialized): " ++ planNodeName planBodyExpr))
  Just (fname, args) -> case lookup fname (functions (compilingProgram meta)) of
    Nothing -> return (Left ("call to '" ++ fname ++ "': not a top-level function (higher-order callees are not specializable)"))
    Just decl -> do
      let (params, calleeBody) = unwrapCalleeLambdas decl
      let splits = [ (i, a) | (i, a) <- zip [0..] args, isNothing (lookup i overrides), needsSplit a ]
      if length params /= length args
        then return (Left ("call to '" ++ fname ++ "': partial application is not specializable (expected "
                           ++ show (length params) ++ " arguments, got " ++ show (length args) ++ ")"))
        else if not (null splits) then return (Right (Left splits)) else do
          classesE <- mapM classifyArg (zip [0..] args)
          case sequence classesE of
            Left why -> return (Left why)
            Right classes -> do
              frame <- mapM bindParam (zip params classes)
              let planOffs = [ off | ArgPlan (PlanRef _ off) _ <- classes ]
              let detKeys  = [ show ir | ArgDet ir <- classes ]
              let key = (chainName (getTypeInfo calleeBody), planOffs, detKeys)
              let callCons = concat [ cons | ArgPlan _ cons <- classes ]
              let meta' = foldl (\m (pname, pti, _) -> extendMetaForLambda m pti pname) meta params
              return (Right (Right (PlanSpec frame calleeBody key (sum planOffs) callCons meta')))
  where
    collectApply (Expr _ (Apply f a)) acc = collectApply f (a : acc)
    collectApply v@(Expr _ (Var n)) acc
      -- a callee bound in the traversal env is a higher-order parameter, not
      -- a top-level function of the same name
      | isJust (planEnvLookup env (chainName (getTypeInfo v))) = Nothing
      | otherwise = Just (n, acc)
    collectApply _ _ = Nothing
    unwrapCalleeLambdas (Expr ti (Lambda n sub)) =
      let (ps, b) = unwrapCalleeLambdas sub in ((n, ti, chainName ti) : ps, b)
    unwrapCalleeLambdas e = ([], e)
    -- plan-dependent, but not an accessor chain: split on its value
    needsSplit argE = isNothing (planEvalRef meta env argE) && subtreeHasOcc (planEnvOccs env) argE
    classifyArg (i, argE)
      | Just v <- lookup i overrides = return (Right (ArgDet v))
      | Just refE <- planEvalRef meta env argE = return (fmap (uncurry ArgPlan) refE)
      | not (subtreeHasOcc (planEnvOccs env) argE) && pType (getTypeInfo argE) == Deterministic =
          Right . ArgDet <$> planGenDet meta env argE
      | otherwise = return (Left ("call argument is neither a plan slice (accessor chain) nor deterministic given scope: " ++ planNodeName argE))
    -- Bind a non-trivial det argument to a fresh variable once; constants and
    -- variables pass through (also keeps memo keys small and collision-free).
    -- A bound argument that folds to a constant under the already-known
    -- argument values is recorded in 'psDetConsts', so the value grouping can
    -- see through it (the variable is still emitted as before).
    bindParam :: ((String, TypeInfo, ChainName), ArgClass) -> PlanM ([ChainName], PlanBinding)
    bindParam ((pname, _, pcn), cls) = case cls of
      ArgPlan ref _ -> return (occsOf pcn, PBPlan ref)
      ArgDet ir -> do
        v <- case ir of
          IRConst _ -> return ir
          IRVar _   -> return ir
          _ -> do
            nm <- lift (mkVariable "spec_arg")
            lift (setVariables [(nm, ir)])
            consts <- gets psDetConsts
            case foldConstIn consts ir of
              Just c  -> modify (\s -> s { psDetConsts = (nm, c) : psDetConsts s })
              Nothing -> return ()
            return (IRVar nm)
        return (occsOf pcn, PBDet pname v)
    occsOf cn = fromMaybe [] (Map.lookup cn (lambdaVarOccurrences (fcData meta)))

data ArgClass = ArgPlan PlanRef [PLeafCon] | ArgDet IRExpr

-- | Push a specialization onto the stack for the duration of the action,
-- declining first if it would re-enter an active body without strictly
-- descending the plan. Plan offsets are bounded by the plan size, so strictly
-- increasing re-entry terminates; anything else (self-recursion at the same
-- slice, mutual recursion cycles, det-arg-only "recursion") is declined.
planEnterSpec :: PlanSpec -> PlanM (Either String a) -> PlanM (Either String a)
planEnterSpec spec act = do
  st <- get
  let (bodyCN, _, _) = spKey spec
  if any (\(cn, d) -> cn == bodyCN && d >= spDepth spec) (psStack st)
    then return (Left ("recursive specialization of the function at " ++ bodyCN
                       ++ " does not strictly descend the plan (non-terminating recursion shape)"))
    else do
      put st { psStack = (bodyCN, spDepth spec) : psStack st }
      r <- act
      modify (\s -> s { psStack = drop 1 (psStack s) })
      return r

-- | Specialize a Bool-valued callee at its arguments: canonical
-- (outcome-True, outcome-False) worlds of its body under the argument frame,
-- memoized. NOTE: the returned worlds do not include the call-site accessor
-- constraints -- the caller applies 'addSpecCons'.
planSpecializeBool :: PlanSpec -> PlanM (Either String ([PlanWorld], [PlanWorld]))
planSpecializeBool spec = do
  st <- get
  case Map.lookup (spKey spec) (psBoolMemo st) of
    Just r  -> return (Right r)
    Nothing -> planEnterSpec spec $ do
      r <- planInvertBool (spMeta spec) (spEnv spec) (spBody spec)
      case r of
        Left why -> return (Left why)
        Right tf0 -> do
          -- Collapse each polarity's worlds (milestone-4 DP on the Bool path):
          -- this is what keeps a per-level disjunction -- an extra Object
          -- constructor, a two-leaf test -- from multiplying the recursive
          -- continuation. See 'planGroupBool'.
          tf <- planGroupBool tf0
          modify (\s -> s { psBoolMemo = Map.insert (spKey spec) tf (psBoolMemo s) })
          return (Right tf)

-- | Specialize a value-valued callee at its arguments: (value, world) pairs
-- of its body under the argument frame, memoized. Same call-site-constraint
-- note as 'planSpecializeBool'.
planSpecializeEnum :: PlanSpec -> PlanM (Either String [(IRExpr, PlanWorld)])
planSpecializeEnum spec = do
  st <- get
  case Map.lookup (spKey spec) (psEnumMemo st) of
    Just r  -> return (Right r)
    Nothing -> planEnterSpec spec $ do
      r <- planEnumValues (spMeta spec) (spEnv spec) (spBody spec)
      case r of
        Left why -> return (Left why)
        Right pairs -> do
          modify (\s -> s { psEnumMemo = Map.insert (spKey spec) pairs (psEnumMemo s) })
          return (Right pairs)

-- | Specialize a structure-returning callee directly against the observation:
-- invert its body with the target pushed in, rather than enumerating its result
-- values. Deliberately NOT memoized -- unlike the Bool and enum specializations,
-- the result depends on the target, and a structural recursion descends into a
-- fresh accessor chain (@tl (tl y)@) at every level, so a memo keyed on it could
-- never hit. Termination therefore rests entirely on 'planEnterSpec''s
-- strict-plan-descent guard, exactly as it does for the memoized paths.
planSpecializeTarget :: PlanSpec -> PTarget -> PlanM (Either String [PlanWorld])
planSpecializeTarget spec target = planEnterSpec spec $ do
  r <- planInvert (spMeta spec) (spEnv spec) (spBody spec) target
  case r of
    Left why -> return (Left why)
    -- The worlds are the disjoint ways this call's observation can be met, i.e.
    -- a partition all carrying the same outcome ("matched"). That is exactly
    -- 'planGroupValues'' precondition, with a constant standing in for the
    -- value, so the milestone-4 DP applies unchanged: the level's shared
    -- constructor flags stay live via commonDiscreteCons and only the deeper
    -- levels' residual mass is baked. Without this a c-constructor ADT costs
    -- c^depth worlds -- the same collapse 'planGroupBool' does for predicates.
    Right ws -> Right . map snd <$> planGroupValues [ (constTrueIR, w) | w <- ws ]

-- | Observation target applied to a user-function application (milestone 2):
-- specialize the callee at its arguments and match its outcome against the
-- target. Bool results go through the canonical two-polarity specialization
-- (so both polarities share one memo entry); anything else through value
-- enumeration.
planApplyTarget :: CompilerMetadata -> PlanEnv -> Expr -> PTarget -> PlanM (Either String [PlanWorld])
planApplyTarget meta env planBodyExpr target = do
  specsE <- planResolveApply meta env planBodyExpr
  case specsE of
    Left why -> return (Left why)
    Right [(spec, splitW)] | planWorldTrivial splitW -> applySpec spec
    -- a value split of a call argument ('planResolveApply'): each case's
    -- worlds are intersected with that case's argument world
    Right specs -> do
      rs <- mapM (\(spec, splitW) -> fmap (filter (not . pwUnsat) . map (intersectPlanW splitW)) <$> applySpec spec) specs
      return (concat <$> sequence rs)
  where
   applySpec spec = case rType (getTypeInfo planBodyExpr) of
      TBool -> do
        r <- planSpecializeBool spec
        return ((\(tw, fw) -> map (addSpecCons spec) (planBoolWorlds target tw fw)) <$> r)
      rt -> do
        r <- planSpecializeEnum spec
        case r of
          Right pairs ->
            return (Right [ addSpecCons spec (planAddGuard (planDetGuard rt v target) w) | (v, w) <- pairs ])
          -- Value enumeration declines a callee that *builds* a value rather than
          -- choosing among a few (a structure-returning recursion is the case in
          -- point: its result set is the whole depth-unrolled support). Such a
          -- body can still be inverted structurally, pushing the observation onto
          -- the constructor's fields. Tried second, so no program that enumerates
          -- today changes path. When both decline, both reasons are reported: for
          -- a structure-returning body the enum diagnostic alone names the
          -- constructor it could not enumerate, which reads like the whole story
          -- but is only the path that was never going to work.
          Left whyEnum
            | TADT _ <- rt -> do
                s <- planSpecializeTarget spec target
                return (either (\whyStruct -> Left (whyEnum ++ "; and structurally: " ++ whyStruct))
                               (Right . map (addSpecCons spec)) s)
            | otherwise -> return (Left whyEnum)

-- | Measure the worlds against the raw logit vector bound at @nnRaw@:
-- p = sum over worlds of (guards -> product of constrained leaf masses),
-- where a discrete leaf's mass is the sum of its allowed slots' logits (each
-- under its own guard), an interval-constrained continuous leaf's is a
-- Gaussian CDF difference over its (mu, sigma) slice, a pairwise coupling's
-- is the closed-form difference Gaussian, and a point-constrained continuous
-- leaf's is its density times |change-of-variables| -- the only dim-1
-- measure. When every world is dim 0 (in particular for any milestone-1/2
-- world set) the worlds sum directly; with point constraints present the
-- worlds combine via 'mixP' (mixture addition, smaller dimension wins). Each
-- world whose guards hold counts as one branch.
measurePlanWorlds :: Semiring -> PlanRaws -> [PlanWorld] -> CompilerMonad PResult
measurePlanWorlds sr raws worlds
  -- The all-dim-0 fast path sums raw masses, which has no place to put a
  -- factor's own dimension or impossibility flag, so a world with a
  -- sub-inference factor always takes the general 'mixP' path below.
  | all (null . pwSubFactors) worlds
  , all ((== 0) . planWorldDim) worlds = do
      opaqueMass sr (sumAllSR sr (map worldMass worlds)) branchSum
  | otherwise = do
      -- A dim-0 world's mass vanishing means its slots were not selected, i.e.
      -- the world is impossible; a dim-1 (point-constrained continuous) world's
      -- density may be arbitrarily small while remaining possible, so it never
      -- derives the flag from its value -- it is impossible exactly when one of
      -- its structural guards fails (the world's own, or the point
      -- constraint's membership/image guards: an observation outside a
      -- peeled step's image, `exp leaf == -1.0`).
      -- A world's own branch count is read only when it is the sole world:
      -- 'mixP' replaces its operands' counts with 'branchSum'. Carrying
      -- 'branchSum' (every world's guard chain) on each of several worlds is
      -- dead there, but a world with a factor binds its whole result
      -- ('guardedResult'), branch count included, so it was emitted and
      -- evaluated once per world: quadratic in the world count, compounding
      -- through nested plan factors (task
      -- plan-world-binds-dead-branch-sum-per-world).
      let worldBranches = case worlds of
            [_] -> branchSum
            _   -> const0
      ws <- forM worlds $ \w -> do
              base <- if planWorldDim w == 0
                        then onBranches (const worldBranches) <$> opaqueMass sr (worldMass w) worldBranches
                        else return (mkPResult (sealP (worldMass w)) (dimC (planWorldDim w)) worldBranches (guardsFail w))
              -- Independent sub-inference factors multiply in. The world's
              -- guards are already baked into 'worldMass', but a factor is a
              -- whole compiled block that must not be evaluated when they
              -- fail, so the product is re-guarded (a no-op on the numbers,
              -- which 'worldMass' has already zeroed), and the factors'
              -- blocks are bound once, under those guards, rather than
              -- copied into each field ('guardedResult').
              if null (pwSubFactors w)
                then return base
                else guardedResult sr "plan_world" (pwGuards w)
                       (foldl (prodP sr) base <$> sequenceA (pwSubFactors w))
      case ws of
        []     -> return (impossibleP sr)
        -- Every world whose guards hold was traversed, so the branch count is the
        -- sum over all of them regardless of which one carries the mixture's mass.
        (m:ms) -> foldM (mixP sr branchSum) m ms
  where
    dimC d = IRConst (VInt d)
    sumUp [] = const0
    sumUp xs = foldr1 (IROp OpPlus) xs
    worldMass = planWorldMass sr raws
    branchSum = sumUp (map branch worlds)
    branch w = foldr (\g acc -> IRIf g acc const0) const1 (pwGuards w)
    guardsFail w = case pwGuards w ++ concat [ gs | PLeafPt _ _ _ gs <- pwCons w ] of
      [] -> constFalseIR
      gs -> notIR (foldr1 andIR gs)

-- | Dimensionality of a world's PLAN-LEAF mass: one per point constraint (a
-- univariate density); discrete slots, CDF intervals, pairwise couplings and
-- the carried scalar mass factor are all dim 0. Independent sub-inference
-- factors are NOT counted here -- their dimension is a runtime
-- 'IRExpr' and is added by 'prodP' in 'measurePlanWorlds'.
planWorldDim :: PlanWorld -> Int
planWorldDim w = length [ () | PLeafPt {} <- pwCons w ]

-- | The mass a world contributes: (guards -> the carried factor times the
-- product of constrained leaf masses), read from the raw logit vectors in
-- @raws@ ('planRawRead'). A discrete leaf's mass is the sum of its allowed slots' logits (each
-- under its own guard), an interval-constrained continuous leaf's is a Gaussian
-- CDF difference over its (mu, sigma) slice, a pairwise coupling's is the
-- closed-form difference Gaussian, and a point-constrained continuous leaf's is
-- its density times |change-of-variables| (the only dim-1 measure). Shared
-- between 'measurePlanWorlds' and the milestone-4 value grouping so a collapsed
-- group's factor measures exactly as the worlds it replaced.
planWorldMass :: Semiring -> PlanRaws -> PlanWorld -> IRExpr
planWorldMass sr raws w =
    foldr (\g acc -> IRIf g acc (srZero sr))
          (withMasses [ m | WMass m <- pwFactors w ] (prodMass (pwCons w) (pwPairs w)))
          (pwGuards w)
  where
    -- carried group masses first, left-nested, then the constraint product;
    -- identities dropped
    withMasses [] p = p
    withMasses ms p = let f = foldl1 (srTimes sr) ms in if p == srOne sr then f else srTimes sr f p
    prodMass []  []  = srOne sr
    prodMass cs prs = foldr1 (srTimes sr) (map leafMass cs ++ map pairMass prs)
    -- A slot's logit is a softmax probability, i.e. a linear quantity with no
    -- native log form: summed linearly, then carried into the semiring.
    leafMass (PLeafCon _ [])       = srZero sr
    leafMass (PLeafCon base slots) = fromLinearSR sr (foldr1 (IROp OpPlus) (map (slotRead base) slots))
    -- One indexed read in place of the guarded sum ('PLeafEq'). The region is
    -- a softmax, so the mass of every slot but @x@'s is the complement of
    -- @x@'s, as an unconstrained leaf's mass is the semiring one. The read is
    -- a raw logit, not a compiled (possibly pruned) result, so the complement
    -- has no lower bound to flip.
    leafMass (PLeafEq base lo hi x pol _) =
      let point = fromLinearSR sr (planRawReadAt raws base lo x)
      in if pol then IRIf (intInRange lo hi x) point (srZero sr)
                else IRIf (intInRange lo hi x) (srComplement sr point) (srOne sr)
    leafMass (PLeafIvl base lo hi) = case (lo, hi) of
      -- one-sided intervals cannot go negative; only a runtime-empty
      -- two-sided intersection needs the clamp (mirrors measureSet). The log
      -- difference is only defined for a non-empty interval, so there the
      -- test reads the bounds themselves (the CDF is increasing).
      (WFinite l, WFinite h)
        | srLogSpace sr ->
            IRIf (IROp OpGreaterThan h l) (measureDiffSR sr (cdfAt base hi) (cdfAt base lo)) (srZero sr)
        | otherwise ->
            let diff = measureDiffSR sr (cdfAt base hi) (cdfAt base lo)
            in IRIf (IROp OpGreaterThan diff const0) diff const0
      -- P(leaf > l) is Phi(-z): the upper tail read directly rather than as a
      -- complement, which in log space would lose the tail to 1 - exp(x)
      (WFinite l, WPosInf) | srLogSpace sr ->
        distCumulative sr IRNormal (IROp OpSub const0 (zScore base l))
      _ -> measureDiffSR sr (cdfAt base hi) (cdfAt base lo)
    leafMass (PLeafPt base v cov gs) =
      let dens = scaledNormalDensity sr (zScore base v) [vecRead (base + 1)]
          scaled = if cov == const1 then dens else srTimes sr dens (fromLinearSR sr (IRUnaryOp OpAbs cov))
      in foldr (\g acc -> IRIf g acc (srZero sr)) scaled gs
    -- P(leaf@a > leaf@b) for independent Gaussians: Phi((mu_a - mu_b) / sqrt(s_a^2 + s_b^2))
    pairMass (a, b) =
      let num = IROp OpSub (vecRead a) (vecRead b)
          sq x = IROp OpMult x x
          var = IROp OpPlus (sq (vecRead (a + 1))) (sq (vecRead (b + 1)))
          -- sqrt spelled as exp(log/2): the IR has no sqrt primitive
          sd = IRUnaryOp OpExp (IROp OpMult (IRConst (VFloat 0.5)) (IRUnaryOp OpLog var))
      in distCumulative sr IRNormal (IROp OpDiv num sd)
    cdfAt _ WNegInf = srZero sr
    cdfAt _ WPosInf = srOne sr
    cdfAt base (WFinite e) = distCumulative sr IRNormal (zScore base e)
    zScore base e = IROp OpDiv (IROp OpSub e (vecRead base)) (vecRead (base + 1))
    slotRead base (i, g)
      | g == constTrueIR = vecRead (base + i)
      | otherwise        = IRIf g (vecRead (base + i)) const0
    vecRead = planRawRead raws

-- | Entry point of the plan-guided dispatch, tried from the probabilistic
-- Apply arm after point inversion failed and before the set-witness fallback.
-- Right: the compiled result. Left Nothing: not applicable (the argument is
-- not a plan-backed ReadNN, or the application shape is out of scope). Left
-- (Just why): applicable, but the body traversal hit an unsupported node --
-- the diagnostic is appended to the set-witness refusal.
--
-- Entered from an untagged application (a @draw@ / @let@, whose lambda sits
-- lexically in the caller) and from a /tagged invocation of a closed callee/:
-- a top-level function applied straight to the read, @sevens (readDigits s)@ or
-- @match (readAttrs s1) ++ match (readAttrs s2)@ (tasks
-- plan-engine-not-entered-for-inline-neural-read,
-- of-annotation-continuous-leaf-disables-enumeration). The invocation tag only
-- names forward chaining's per-call-site inversion variables, which this
-- AST-level traversal never reads; what the tagged case does need is that the
-- callee's body is meaningful in the caller's scope, and a top-level
-- function's own outermost lambda has no free local variables. An inner lambda
-- of a curried callee, @match c (readAttrs s)@, does: @c@ is the outer lambda's
-- parameter, unbound at the call site. That shape is taken when the call spine
-- supplies every outer parameter with an argument deterministic given the
-- enclosing recovered variables ('bindScope', bound by 'enterBindingScope').
-- A lambda whose body reads a scope this call site never entered stays
-- declined.
planWitnessApply :: CompilerMetadata -> Bool -> RType -> Binding -> IRExpr -> CompilerMonad (Either (Maybe String) PResult)
planWitnessApply meta0 cumulative rt binding sample
  | Just (nnName, plan, symArg, readNode) <- planApplicable meta0 rt binding
  , Right (sliceRef, sliceCons) <- planProjectedSlice meta0 plan 0 readNode (bindArg binding)
  = do
      -- Bind the curried callee's leading parameters (none for a draw or a
      -- one-parameter callee) under fresh names, in the caller's scope.
      entered <- enterBindingScope meta0 binding
      let (meta, scopedBody) = fromMaybe (error "planWitnessApply: bindScope was checked") entered
      -- Re-typed after the fetch, as the point-witness fold does: the fetch
      -- returns original annotations, but a variable fixed by an enclosing
      -- construct (a recovered witness, or an enumeration's loop variable when
      -- this is reached from an over-budget nested application) is
      -- Deterministic here and must dispatch as such.
      let bodyExpr = reinferRecovered meta (recoveredVars meta) scopedBody
      let occs = bindOccs binding
      -- A projected read (@draw a = ob1 (readScene sym)@) binds the slice;
      -- its accessors' constructor flags constrain every world.
      let env = [(occs, PBPlan sliceRef)]
      let target = if cumulative then PTUpTo sample else PTPoint sample
      -- Bind the raw logit vector up front: the milestone-4 value grouping
      -- measures collapsed worlds during the traversal, so it needs the name.
      nnRaw <- mkVariable "nn_raw"
      sym <- toIRGenerate meta symArg
      setVariables [(nnRaw, IRApply (IRVar nnName) sym)]
      -- The milestone-4 value grouping ('planGroupValues') bakes a value
      -- group's leaves into one summed mass. That is sound exactly when no
      -- other part of the body constrains those leaves again, which is what
      -- 'pwBaked' / 'pwClash' track: grouping is tried first, and only if some
      -- surviving world met a baked leaf again (two readers asking about the
      -- same slice: @(numRed scene, numRed scene)@, a helper reading its
      -- parameter twice, @draw n = numRed scene in (n, n)@) is the traversal
      -- redone without grouping -- the world-per-path enumeration the old
      -- reader-count gate gave every multi-reader body. Readers of DISJOINT slices -- a flat sum over the fields
      -- of a product scene -- never clash, so each keeps its grouping and the
      -- compile stays linear in the field count (task
      -- plan-flat-sum-over-product-exponential). A clash in a world that is
      -- statically unsatisfiable is harmless: it measures 0.
      -- The abandoned grouped attempt leaves no trace: its variable bindings
      -- are dropped ('pass') and the name supply is rewound, so a body that
      -- clashes emits exactly what the ungrouped traversal alone would.
      -- The traversal may open further neural reads ('planOpenBinding'); the
      -- final state says where each one's logits live.
      -- Field factoring ('planFieldProduct', 'psFactor') bakes leaves the same
      -- way, so it is tried first and dropped on a clash -- before grouping
      -- is: the second attempt is exactly the traversal that ran before field
      -- factoring existed. An attempt that never factored is not repeated.
      let runPlan merge factor = do
            (ws, st) <- runStateT (planInvert meta env bodyExpr target) (emptyPlanState (semiringOf meta) nnRaw (getSize plan) merge factor)
            return ((filter (not . pwUnsat) . map (addSliceCons sliceCons) <$> ws, psRaws st), psFactored st)
          attempt merge factor = do
            supply <- get
            o <- scoped (runPlan merge factor)
            let (r, factored) = openValue o
                c = either (const False) (any pwClash) (fst r)
            unless c (void (inline o))
            return (r, c, factored, supply)
      (factoredR, clashed1, didFactor, supply0) <- attempt True True
      (groupedR, clashed2, supply1) <-
        if clashed1 && didFactor
          then put supply0 >> attempt True False >>= \(r, c, _, sp) -> return (r, c, sp)
          else return (factoredR, clashed1, supply0)
      (worldsE, raws) <- if clashed2 then put supply1 >> (fst <$> runPlan False False) else return groupedR
      case worldsE of
        Left why -> return (Left (Just why))
        Right worlds -> do
          case mapMaybe pwOverCoupled worlds of
           (why:_) -> return (Left (Just why))
           [] -> do
            measured <- measurePlanWorlds (semiringOf meta) raws worlds
            -- Full-ANY marginal short-circuit, mirroring setWitnessApply.
            if cumulative
              then return (Right measured)
              else return (Right (zipResult (\anyVal e -> IRIf (IRUnaryOp OpIsAny sample) anyVal e)
                                    (mass (srOne (semiringOf meta))) measured))
  | otherwise = return (Left Nothing)

-- | The neural read an expression is, when the plan engine can traverse it
-- ('SPLL.AutoNeural.planReadOf' in this compile's program).
planReadOf :: CompilerMetadata -> Expr -> Maybe (String, PartitionPlan, Expr)
planReadOf meta = AutoNeural.planReadOf (compilingProgram meta)

-- | A neural read seen through field accessors, @ob1 (readScene sym)@
-- ('SPLL.AutoNeural.planProjectedReadOf'): also answers the read node.
planProjectedReadOf :: CompilerMetadata -> Expr -> Maybe (String, PartitionPlan, Expr, Expr)
planProjectedReadOf meta = AutoNeural.planProjectedReadOf (compilingProgram meta)

-- | The slice a projected read binds ('planProjectedReadOf'), with the
-- constructor-flag constraints its accessors imply: the accessor chain
-- evaluated with the read node itself bound to the whole plan at @off@.
planProjectedSlice :: CompilerMetadata -> PartitionPlan -> Int -> Expr -> Expr -> Either String (PlanRef, [PLeafCon])
planProjectedSlice meta plan off readNode arg =
  fromMaybe (Left ("not an accessor chain over a neural read: " ++ planNodeName arg))
            (planEvalRef meta [([chainName (getTypeInfo readNode)], PBPlan (PlanRef plan off))] arg)

-- | Fold a projected binding's accessor constraints into a world (the
-- call-site analogue is 'addSpecCons'); a constraint on a leaf the world
-- already baked is a clash.
addSliceCons :: [PLeafCon] -> PlanWorld -> PlanWorld
addSliceCons cons w = w { pwCons = foldr insertLeafCon (pwCons w) cons
                        , pwClash = pwClash w || any ((`elem` pwBaked w) . plcBase) cons }

-- | The compiled inference function a call to top-level function @n@ must
-- reference, given the semiring the CALLER is being compiled under.
--
-- Under the default family this is exactly the @n ++ "_prob"@ / @n ++ "_integ"@
-- it has always been. Under an 'extraSemirings' family it is that family's own
-- group for the callee (@n ++ "_map_prob"@), because otherwise the call falls
-- back to the callee's sum-product group and the requested semiring silently
-- stops applying at the first function boundary -- see 'semiringGroupInfix' for
-- the measured symptom.
--
-- Cumulative position under a non-default family is REFUSED rather than
-- mis-routed: an extra-semiring group deliberately has no @integFun@ at all
-- (a CDF has no settled meaning under max-product -- see 'extraFunGroups'), so
-- there is no @n ++ "_map_integ"@ to call. Failing loudly here is the same
-- choice 'mapHasNoExcept' already makes for AnyExcept under MAP; the
-- alternative is emitting a reference to a function that was never generated.
calleeInferenceName :: CompilerMetadata -> Bool -> String -> CompilerMonad String
calleeInferenceName meta cumulative n = case semiringFamily meta of
  SRSumProduct -> return (n ++ (if cumulative then "_integ" else "_prob"))
  fam
    | cumulative -> refuse "" ("IRCompiler: this program takes a cumulative (CDF) "
        ++ "query through a call to the top-level function " ++ show n ++ ", which has "
        ++ "no defined meaning under the " ++ show fam ++ " semiring: an extra-semiring "
        ++ "function group is compiled in probability mode only, so there is no "
        ++ show (n ++ semiringGroupInfix fam ++ "_integ") ++ " to call. Compile this "
        ++ "program without requesting that semiring, or inline the call.")
    | otherwise -> return (n ++ semiringGroupInfix fam ++ "_prob")

-- | One engine of a probabilistic application: its name, and, where it
-- applies, its construction, which takes the diagnostic an earlier engine
-- that declined left and either declines in turn ('Left', with its own) or
-- answers.
type BindingEngine = (String, Maybe (Maybe String -> CompilerMonad (Either (Maybe String) PResult)))

-- | Try the engines in order, first applicable wins ('applyBinding'); a
-- construction that declines hands on to the next applicable one. @none@
-- answers when every engine is inapplicable or declined.
--
-- Under @-v@ it names the engine a binding compiled from (@onAnswer@), which
-- can differ from the first one the modality engine's report lists: that one
-- may decline here.
dispatchEngines :: (String -> CompilerMonad ()) -> [BindingEngine] -> (Maybe String -> CompilerMonad PResult) -> CompilerMonad PResult
dispatchEngines onAnswer engines none = go Nothing engines
  where
    go diag [] = none diag
    go diag ((_, Nothing) : rest) = go diag rest
    go diag ((name, Just run) : rest) =
      run diag >>= either (\d -> go (d <|> diag) rest) (\r -> onAnswer name >> return r)

-- | The plan-guided engine's applicability to a binding: its argument is a
-- plan read ('planReadOf', the predicate the modality engine reads too), its
-- body is meaningful at this call site ('bindScope'), and it is not
-- function-valued.
planApplicable :: CompilerMetadata -> RType -> Binding -> Maybe (String, PartitionPlan, Expr, Expr)
planApplicable meta rt binding
  | isJust (bindScope binding), not (isTArrowType rt) = planProjectedReadOf meta (bindArg binding)
  | otherwise = Nothing

-- | The in-place engine's applicability to a binding, and the expression it
-- compiles: a lambda in place whose body reads its variable once, with no
-- binder on the way ('readOnceInPlace', the predicate of the modality
-- engine's 'CertInPlace'), is the body with the argument at that read. The
-- read has the argument's own law, so this is the binding's meaning, not a
-- rewrite of it; it is the last engine, for bindings no other one measures
-- ('dispatchEngines').
--
-- Only a body compiled inline here qualifies ('bindInline', no invocation
-- tag, no leading argument, not function-valued): the body handed to the
-- engines is then the lambda's own, and every node it holds on the way to
-- the read is compiled from this tree, not looked up by chain name.
inPlaceApplicable :: RType -> Binding -> Maybe Expr
inPlaceApplicable rt binding
  | bindInline binding, not (bindLeadingArg binding), null (bindTag binding)
  , null (bindOuterVars binding), not (isTArrowType rt)
  , readOnceInPlace (bindVar binding) (bindBody binding)
  = Just (substituteVar (bindVar binding) (bindArg binding) (bindBody binding))
  | otherwise = Nothing

-- | The set-witness engine's applicability to a binding: the shape walk of
-- 'SPLL.Typing.ForwardChaining.worldsShape' over its body, as the modality
-- engine's let rule asks it.
setWitnessApplicable :: CompilerMetadata -> Binding -> Maybe WorldsShape
setWitnessApplicable meta binding =
  worldsShape (WorldsCtx (fcData meta) (adtDecls meta) (functions (compilingProgram meta)) permissiveDet)
              (bindOccs binding) (bindBody binding)

-- | Bind the conditions a point inverse split on ('toInvExprMaybeWith') to
-- their values at this binding: each condition is compiled where the body is
-- made meaningful here ('enterBindingScope'), so a condition reading a
-- leading parameter of the callee (@t < 0.5@ in @step t x@) reads that
-- parameter's argument. 'Nothing' (the engine declines) where the body cannot
-- be entered here, a condition is not in the body this binding compiles, or
-- it reads a parameter of a function-valued body, which is not bound where
-- the inverse is applied.
bindIfConditions :: CompilerMetadata -> Binding -> InvChain -> CompilerMonad (Maybe InvChain)
bindIfConditions meta binding chain = case used of
  [] -> return (Just chain)
  _ -> do
    -- In its own scope: the leading parameters' bindings are folded
    -- into each condition, so a declining binding leaves nothing behind.
    scopeO <- scoped (enterBindingScope meta binding)
    case openValue scopeO of
      Nothing -> return Nothing
      Just (scopeMeta, scopedBody) -> do
        let conds = [ (v, findCond cn scopedBody) | (v, cn) <- used ]
        if any (maybe True readsOuter . snd) conds
          then return Nothing
          else do
            binds <- forM conds $ \(v, c) -> do
              cO <- scoped (toIRGenerate scopeMeta (fromJust c))
              -- Each condition closes over its own copy of the scope's block
              -- (a few parameter bindings), so a declining binding leaves
              -- nothing behind.
              return (v, closeExpr (scopeO *> cO) id)
            let wrap e = foldr (\(v, cIR) acc -> if freeInIR v acc then IRLetIn v cIR acc else acc) e binds
            return (Just chain { invValue = wrap (invValue chain), invCoV = wrap (invCoV chain)
                               , invGuard = wrap (invGuard chain), invReadsAny = wrap (invReadsAny chain)
                               , invCumValue = wrap (invCumValue chain), invCumGuard = wrap (invCumGuard chain) })
  where
    fields = [invValue chain, invCoV chain, invGuard chain, invReadsAny chain, invCumValue chain, invCumGuard chain]
    used = [ vc | vc@(v, _) <- ifConditionVars (fcData meta) (bindTag binding), any (freeInIR v) fields ]
    -- The condition, under the @let@s on the way to it whose variables it
    -- reads: a split reached through a @let@ ('toInvExprMaybeWith') has a
    -- condition that may read the let-bound variable (@draw c = 0.2 < 0.5 in
    -- if c ..@), which the binding's scope does not bind.
    findCond cn e
      | chainName (getTypeInfo e) == cn = Just e
      | Expr ti (Apply (Expr lti (Lambda y b)) v) <- e
      , Just c <- findCond cn b
      = Just (if y `Set.member` freeVarsExpr c then Expr ti (Apply (Expr lti (Lambda y c)) v) else c)
      | otherwise = listToMaybe (mapMaybe (findCond cn) (getSubExprs e))
    readsOuter c = any (`Set.member` freeVarsExpr c) (bindOuterVars binding)

-- | The probabilistic 'Apply' arm's engines, over one resolved application
-- ('Binding'), in dispatch order ('engineOrder'): plan-guided enumeration,
-- point inversion with its body factor, joint affine and affine
-- marginalisation, set-valued witnesses, and in place.
applyBinding :: CompilerMetadata -> Bool -> RType -> Binding -> IRExpr -> CompilerMonad PResult
applyBinding meta cumulative rt binding sample = do
  let clauses = fcData meta
  let localAdts = adtDecls meta
  let Binding{bindHead = l, bindArg = v, bindVar = toInvCN, bindBodyCN = lambdaBodyCN, bindTag = tag} = binding
  let lChainName = chainName (getTypeInfo l)
  -- Whether the body factor is compiled inline (see 'bindInline'); where it
  -- is not, a top-level callee's is a call ('namedCall'), and any other
  -- binding keeps the single witness.
  let inlineBody = bindInline binding
  let (boundVar, _) = unwrapLambdas (fcData meta) lambdaBodyCN
  let lambdaVars = bindOuterVars binding
  let wrapInLambdas ex = foldr IRLambda ex lambdaVars
  do
   -- Plan-guided lazy enumeration (design plan-guided-lazy-enumeration): when
   -- the bound value is a neural network's structured output, its distribution
   -- factorizes per PartitionPlan slot and the observation can be inverted
   -- onto individual plan leaves without ever materializing the support. This
   -- is tried BEFORE point inversion: for the body shapes the plan traversal
   -- supports (accessor chains, is<Ctor>/==/comparison predicates, if splits),
   -- forward chaining's "inverse" routes through the VAnyExcept machinery and
   -- crashes at runtime on ADT accessors — an M0-style silent-failure path —
   -- so interception strictly improves them; bodies the traversal declines
   -- keep their current path untouched.
   -- Whether the bound variable sits in a field of a constructed result. Only
   -- then can forward chaining's witness leave other parts of the body
   -- unaccounted for; a pure invertible chain down to one occurrence is exact
   -- as a single witness, and keeps its emitted code.
   let underField = occursUnderFieldCtor (adtDecls meta) toInvCN (bindBody binding)
   -- A saturated call of a top-level function whose leading arguments are
   -- deterministic: its body factor is the callee's own probability function
   -- at the recovered witness (the 'namedCall' arm of the result below).
   let namedCall = case flattenApplySpine l of
         (Expr _ (Var fName), fArgs)
           | underField && not cumulative && bindTopLevel binding == Just fName
           , all ((== Deterministic) . pType . getTypeInfo) fArgs
           , Just (TArrow _ _, True) <- lookup fName (typeEnv meta) -> Just (fName, fArgs)
         _ -> Nothing
   -- Forward chaining sees through a field constructor in a callee's body.
   -- Where neither the inline fold nor the 'namedCall' arm folds the body
   -- back in, the single-witness branch below would recover the variable from
   -- one field and silently drop every other one (`f Normal Normal` with
   -- `f x y = (x, y)` answered p(y) alone). For such a binding whose bound
   -- variable occurs under a field constructor, point inversion is therefore
   -- not offered. Integrate mode keeps the single witness, as it does for a
   -- lambda in place: a CDF of a structured value is not a product of
   -- per-field factors anyway.
   let fieldWitnessUnfolded = underField && not cumulative && not inlineBody && isNothing namedCall
   -- An if-then-else on the way is split when its condition is deterministic
   -- here ('toInvExprMaybeWith'; the condition is bound in 'bindIfConditions').
   -- Not for a cumulative query: the point path refuses a variable read more
   -- than once (its occurrences in both arms count), where the set-witness
   -- engine splits the same if and answers it.
   let condKnown cn = not cumulative && pType (getTypeInfo (reinferRecovered meta (recoveredVars meta) (exprWithCN meta cn))) == Deterministic
   let pointInversion = if fieldWitnessUnfolded then Nothing
                        else toInvExprMaybeWith condKnown condKnown clauses localAdts lChainName
   -- A binding whose certificate is an affine Gaussian form, all of whose
   -- uses flow affinely into one density leaf, needs no witness at all: it is
   -- integrated out analytically inside that leaf (task
   -- affine-gaussian-closure-lost-across-let-bindings; dispatched on the
   -- certificate since law-carrying-modality M4, not offered as the
   -- set-witness engine's fallback).
   let affineCollapse x lamBody = do
          form <- affineFormOf meta v
          let bodyMeta = marginaliseAs x form (withBindingLaw (extendMetaForLambda meta (getTypeInfo l) x) binding x)
          toIRInference bodyMeta cumulative lamBody sample
   -- Point inversion: the witness recovered by the inverse chain, the
   -- change of variables, and the body factor at the witness.
   let pointInvertWith witnessOf chain@InvChain{invCoV = invExprCoV0, invReadsAny = invExprReadsAny0} = do
        -- A cumulative query transports a bound, rounded at integer quotients
        -- (task cdf-through-discrete-inverse-wrong); a point query the point.
        let (invExprP0, invExprGuard0)
              | cumulative = (invCumValue chain, invCumGuard chain)
              | otherwise  = (invValue chain, invGuard chain)
        -- A CUMULATIVE query transports a bound through each step, and an '=='
        -- or constructor-test step has none to transport. Observed True, the
        -- bound @<= True@ holds for either outcome, so it constrains nothing --
        -- yet the step recovered the compared point, and @right (v2 == 0)@ at
        -- cdf(Right True) answered P(v2 = 0) rather than 1. Observed False, it
        -- recovers the set "any value but this one" ('VAnyExcept'), neither a
        -- bound nor a point: the interpreter compared it as a point, and no text
        -- backend can render it, so 'anyExceptCodegenRefusal' refused the whole
        -- module, the probability function's queries included (task
        -- fuzz-unconsumed-vanyexcept-reaches-codegen, second seed). Either
        -- polarity is wrong, so the cumulative variant is refused. A step handed
        -- a wildcard the chain made up never shows the sentinel here: forward
        -- chaining replaces it by the wildcard ('injectedWildcards').
        --
        -- A point query's '==' arm is refused at run time by forward chaining
        -- ('SPLL.Typing.ForwardChaining.toPointValueExpr'); a constructor
        -- test's keeps the sentinel, which the bound value's own inference
        -- answers in some shapes (a single-constructor value observed False is
        -- impossible, tupleCtorTestOfSharedDraw at @(False, ANY)@; task
        -- point-inversion-vanyexcept-witness-crashes).
        when (cumulative && hasAnyExceptExpr invExprP0) $
          refuse lChainName ("cannot compute a cumulative distribution through binding '"
            ++ (case l of Expr _ (Lambda n _) -> n; _ -> toInvCN)
            ++ "': it is recovered through an == or constructor test, which transports no bound"
            ++ " (task fuzz-unconsumed-vanyexcept-reaches-codegen)")
        invExprP        <- pruneDeadLetIns <$> materializeAnchors meta invExprP0
        invExprCoV      <- pruneDeadLetIns <$> materializeAnchors meta invExprCoV0
        invExprGuard    <- pruneDeadLetIns <$> materializeAnchors meta invExprGuard0
        invExprReadsAny <- pruneDeadLetIns <$> materializeAnchors meta invExprReadsAny0
        let appliedCoV = IRApply (IRLambda (boundVar ++ tag) invExprCoV) sample
        -- 'witnessOf' is 'id' except under 'pointInvert''s enumeration of a
        -- wildcard leaf, which reads the inverse as a parameter instead.
        let lInv = witnessOf (IRLambda (boundVar ++ tag) invExprP)
        -- Apply the sample to the inverse
        let appliedSample = IRApply lInv sample
        -- The inversion chain may pass through a deconstructing InjF whose inverse
        -- (e.g. fromLeft/fromRight) is only applicable on one arm (isLeft/isRight):
        -- 'guard' is False exactly when `sample` falls outside that domain, in which
        -- case the whole result below must be forced to zero WITHOUT evaluating it
        -- (it crashes on out-of-domain input -- observe-partials-umbrella N1b). Each
        -- `IRIf guard ... 0` below relies on the interpreter's short-circuit
        -- evaluation of the untaken branch, same as the existing appTestExpr/zeroCheck
        -- idiom elsewhere in this module.
        --
        -- Whether the chain's own arithmetic reads a wildcard ('invReadsAny', see
        -- 'readsAnyW' below). The domain guard is a step of that same chain --
        -- @exp@'s applicability test reads the very slot @log@ would -- so it is
        -- not asked of an unevaluable witness: there it raised a type error in
        -- the interpreter, and the optimizer folded the comparison on the
        -- sentinel into a False guard, a silent impossible answer
        -- (fuzz-admission-oracle-bugs item 8). Every arm below answers a reading
        -- wildcard before it evaluates the inverse.
        let readsAnyW = IRApply (IRLambda (boundVar ++ tag) invExprReadsAny) sample
        let guard = IRIf readsAnyW (IRConst (VBool True)) (IRApply (IRLambda (boundVar ++ tag) invExprGuard) sample)
        let userVar = case l of Expr _ (Lambda n _) -> n; _ -> toInvCN
        -- Query-dependent (the wildcard is in the query value), so a runtime
        -- IRError rather than a static 'refuse'.
        let anyRefusal = IRError ("cannot compute marginal: binding '" ++ userVar
              ++ "' is unobserved (ANY in its witnessing slot), but its value feeds"
              ++ " observed slots or further randomness; integrating it out is beyond"
              ++ " this engine (design modality-witnessed-inference)")
        -- Do probabilistic inference using the applied inverse; unpruned when the
        -- cumulative CoV below may flip it through a complement ('covOperandMeta').
        --
        -- In its own scope: a binding the argument's inference floats (a
        -- mixture's operands, an enumerated sum) reads the inverse, and floated
        -- to the enclosing scope it is evaluated before -- and regardless of --
        -- the domain guard: @draw r = (if Uniform < 0.5 then Stop else Stop) in
        -- Link 8.4 r@ at @Stop@ ran @lnext Stop@ (found by the admission oracle).
        -- So the block is bound under the guard, and under the condition every
        -- arm below reads the result at all: never on an unevaluable witness, and
        -- where a wildcard witness has its own answer, not on one either.
        let sr = semiringOf meta
        let wildcardHasOwnAnswer = case rt of
              TArrow _ _ -> False
              _ -> cumulative || inlineBody
        --
        -- Where a wildcard witness has no answer of its own, the operand's
        -- result IS read at it, as the operand's marginal: one, as
        -- 'toIRInferenceSave' answers a wildcard, before the operand's own
        -- inverse steps apply arithmetic to it. Unguarded, a compound operand
        -- -- @snd (if ..) + 0.0@ handed a helper's chain-made wildcard -- died
        -- in its @plus@ inverse's @Minus (VAny, 0.0)@ at -O0 (task
        -- any-slot-through-injf-inverse-reaches-condition).
        let wildW = IRUnaryOp OpIsAny appliedSample
        let resReadable = IRIf readsAnyW (IRConst (VBool False)) (notIR wildW)
        let wildcardSafe = if wildcardHasOwnAnswer then id else anySafe sr appliedSample id
        let operandAt c = do
              resO <- scoped (toIRInference (covOperandMeta cumulative appliedCoV meta) c v appliedSample)
              wildcardSafe <$> if openIsEmpty resO then return (openValue resO)
                else closeResult sr "inverted" [guard, resReadable] resO
        res <- operandAt cumulative
        -- Change of variables for the inverse the observation was pushed through;
        -- a decreasing CDF flip adds the operand's mass at the bound back.
        scaled <- pointInverseCoV meta cumulative appliedCoV res (operandAt False)
        let guarded e zero = IRIf guard e zero
        -- Guarded-to-zero: outside the inverse's domain the whole result is zero,
        -- and must not be evaluated (short-circuit, see 'guard' above).
        let guardedZero = guardP sr [guard]
        -- The recovered variable (and any recovered by enclosing folds) is
        -- Deterministic for the body's dispatch; re-typing happens after the
        -- fetch because the fetch always returns original annotations.
        let recovered = toInvCN : recoveredVars meta
        let bodyExpr = reinferRecovered meta recovered (bindBody binding)
        -- The body references the bound variable, so it must be in scope in the type
        -- environment (mirrors how the Lambda arm descends into a lambda body).
        let bodyMeta = recoverVars recovered (withBindingLaw (extendMetaForLambda meta (getTypeInfo l) toInvCN) binding toInvCN)
        -- ANY in the witnessing slot (design modality-witnessed-inference, §ANY):
        -- appliedSample is VAny at runtime iff the slot FC recovers this binding
        -- from was queried marginally. If the binding is a "sink" — a single
        -- occurrence and no further randomness in the body — its density
        -- integrates to 1 and the body factor alone is the correct marginal
        -- (the ANY-valued occurrence lands in the very slot that is ANY, where
        -- the deconstruction Save-guard absorbs it). Otherwise the marginal is a
        -- genuine convolution (or the ANY value would flow into inverse
        -- arithmetic / observed-slot comparisons), so refuse at runtime rather
        -- than crash or return a silently wrong density.
        --
        -- The occurrence count is forward chaining's, syntactic, and does not
        -- see through a @draw@: in @draw y = x in (y, y + 1.0)@ the one
        -- occurrence of @x@ reaches two slots through @y@. Re-inference types
        -- @y@ Deterministic there, so 'containsRandomSource' no longer
        -- vetoes it, and the uses are counted through binders as well
        -- ('usesThroughBinders').
        let occurrences = bindOccs binding
        let singleUse = not (bindLeadingArg binding) && length occurrences == 1
              && usesThroughBinders toInvCN (bindBody binding) <= 1
        let bindingIsSink = singleUse && not (containsRandomSource bodyExpr)
        let anyW = IRIf readsAnyW (IRConst (VBool True)) (IRUnaryOp OpIsAny appliedSample)
        let constResult = constantResult
        case rt of
          -- A saturated call of a top-level function (`f v`, `step 2.0 v`) whose
          -- parameter was just recovered: the body factor is the callee's own
          -- probability function evaluated at the recovered witness, i.e. the
          -- deterministic-argument call with the witness in v's place. Inlining the
          -- body (the literal-lambda fold below) would mis-bind its tagged chain
          -- names, which is why this used to fall into the single-witness branch
          -- and drop the body entirely -- every other slot of `x : [x + Normal]`,
          -- including the consistency indicator on the witnessing one (task
          -- named-function-list-head-witness-not-recovered).
          --
          -- A call returning a function (`mk v 1.0`, compiled at `mk v`) gets the
          -- same factor inside the closure over the remaining parameters, which
          -- the call then also passes on.
          _ | Just (fName, fArgs) <- namedCall -> do
                let namedRefusal = IRError ("cannot compute marginal: the argument of '" ++ fName
                      ++ "' is unobserved (ANY in its witnessing slot), but its value feeds"
                      ++ " observed slots or further randomness; integrating it out is beyond"
                      ++ " this engine (design modality-witnessed-inference)")
                argIRs <- mapM (toIRGenerate meta) fArgs
                calleeName <- calleeInferenceName meta cumulative fName
                let callee = inferenceCall meta cumulative (IRVar calleeName) sample
                let call = foldl IRApply callee (argIRs ++ [appliedSample] ++ map IRVar lambdaVars)
                callVar <- mkVariable "call"
                let bodyReadable = if bindingIsSink then notIR readsAnyW else notIR anyW
                let whenAny whenAnySink
                      | bindingIsSink = IRIf readsAnyW namedRefusal whenAnySink
                      | otherwise     = namedRefusal
                let guardAny ok whenAnySink = IRIf anyW (whenAny whenAnySink) ok
                let withBody bodyRes = guardedZero (zipResult guardAny (prodP sr scaled bodyRes) bodyRes)
                case rt of
                  -- Inside the closure the call reads its parameters, so its
                  -- binding cannot float out: it is let-bound in place, under the
                  -- same two guards 'closeResult' would have put on it.
                  TArrow _ _ -> do
                    let impossible = packResult (impossibleP sr)
                    let guardedCall = IRIf guard (IRIf bodyReadable call impossible) impossible
                    -- Outside the inverse's domain the closure answers an
                    -- impossible event, flagged, as 'guardedZero' does for a
                    -- value result: an unflagged zero made @mk Normal 1.0@
                    -- (@mk x y = x : [x + y]@) answer p([]) as a possible
                    -- zero (task ir-contract-violations-in-compiler-output).
                    return (detP (guarded
                      (wrapInLambdas (IRLetIn callVar guardedCall (packResult (withBody (unpackResult callVar)))))
                      (wrapInLambdas impossible)))
                  _ -> do
                    bodyRes <- closeResult sr "body_factor" [guard, bodyReadable]
                                 (openWith [(callVar, call)] (unpackResult callVar))
                    return (withBody bodyRes)
          TArrow _ _ -> return (detP (IRIf readsAnyW anyRefusal
                                       (guarded (wrapInLambdas (packResult scaled)) (wrapInLambdas (packResult (impossibleP sr))))))
          -- Integrate mode, a binding read more than once, whatever its head
          -- (a named callee's single witness answered these CDFs wrong too,
          -- e.g. @f x = (x, x + 1.0)@ at @cdf((0.3, 1.0))@ 0.618 for 0.5): the
          -- point inversion recovers it from ONE slot, but its other uses
          -- correlate that slot with the rest of the body, and a joint CDF of
          -- correlated slots is no product of per-slot factors -- @draw v =
          -- Uniform in (v, v + 1.0)@ at @cdf((0.5, 1.2))@ is P(v <= min(0.5,
          -- 0.2)) = 0.2, where the single witness answered 0.5 and the body
          -- factor (v fixed at its witness, 1.5 <= 1.2 fails) answers 0. No
          -- engine here measures that region, so the variant is refused rather
          -- than answered wrong (task tuple-cdf-through-draw-ignores-other-slots).
          -- A binding read ONCE reaches only the slot it is recovered from, so
          -- the body's other slots are independent of it and the generic arm
          -- below folds them in as a body factor, exactly as probability mode
          -- does: @draw v = Uniform in (v, 2.0)@ at @(0.5, 1.0)@ is 0.5 * [2.0
          -- <= 1.0] = 0, where the single witness alone answered 0.5.
          _ | cumulative && not singleUse ->
                refuse lChainName ("cannot compute a cumulative distribution through binding '" ++ userVar
                  ++ "': it is read more than once, so the slots it reaches are correlated and"
                  ++ " their joint CDF is not a product of per-slot factors"
                  ++ " (task tuple-cdf-through-draw-ignores-other-slots)")
          _ | not inlineBody ->
                -- The single witness, where the body cannot be folded in inline
                -- ('bindInline'): a top-level callee's body (folded by the
                -- 'namedCall' arm above where it must be), or one that reads a
                -- variable this scope does not bind. A wildcard witness has no
                -- answer here (in integrate mode it used to crash in 'irCDF'), and
                -- an unevaluable one none anywhere. A tuple-valued CDF through
                -- such a callee still measures only the witnessed slot.
                let anyHere = if cumulative then anyW else readsAnyW in
                return (underLambdas lambdaVars (guardedZero (errorWhen anyHere anyRefusal scaled)))
          _ -> do
            -- The inversion above only recovers and infers the variable bound by THIS
            -- lambda. Any additional independent latents bound deeper in the body (e.g. a
            -- second `let` whose value is repacked alongside this one in a tuple) are not
            -- captured by the bound-value inference. Infer the body too and fold it in as an
            -- independent factor: probabilities multiply, dimensions add, branch counts add.
            -- For a body that is deterministic given the recovered variable, the exact
            -- inverse makes the body factor an always-true (dim-0) indicator, so the product
            -- collapses to the original result; only genuinely new latents add density/dim.
            -- Asking whether the recovered witness IS a wildcard evaluates the
            -- inverse, and an inverse whose own arithmetic READS one has no value
            -- to evaluate to: it dies in the interpreter's `Minus` / `Fst` with a
            -- raw type error, and in the typed backends on the string "ANY" (task
            -- fc-inverse-refuses-on-any-input). 'invReadsAny' is the chain's own
            -- static answer to which of its steps read the observation, as a
            -- runtime disjunction over their inputs, so testing it FIRST is what
            -- makes the question below safe to ask at all.
            --
            -- It is folded into 'anyW' rather than wrapped around the result,
            -- which would be a fifth IRIf level per field: every field already
            -- reads 'anyW', so putting it here adds no reader and no nesting,
            -- where wrapping each field of the whole result grew the emitted chain
            -- programs up to 6x (the duplication 'closeResult' documents).
            -- Compile the body factor in its own scope: any bindings the
            -- recursion floats (e.g. the shared `l_*_call` triple of an inner Apply)
            -- must stay under the recovered-variable binding -- evaluation is
            -- strict, so a floated binding that mentions the bound variable would
            -- otherwise be evaluated before the recovered value is in scope.
            bodyO <- scoped (toIRInference bodyMeta cumulative bodyExpr sample)
            -- The recovered value of the bound variable heads that block, so free
            -- occurrences in the body factor resolve (and redundant comparisons
            -- collapse to true), and the whole block is bound ONCE ('closeResult'),
            -- with the fields below projected off it.
            --
            -- It used to be kept inline and unpacked field by field, i.e. one copy
            -- of the block per field that reads it, and the block of a nested
            -- witnessed let holds the enclosing copies of every inner one: the
            -- -O0 IR of a K-step observed chain grew ~6x per step, and the optimizer
            -- spent exponential time folding it back (task
            -- chained-gaussian-trajectory-compile-exponential). Inline was a
            -- workaround for 'stripBranchCount' mis-shifting projections off a
            -- hoisted local result, which it no longer does.
            --
            -- Being bound, the block is evaluated wherever its binding lands, not
            -- where a field reads it, so it carries its own guards: the inverse's
            -- domain guard (outside it the inverse crashes), and the condition
            -- under which the body is read at all below -- a sink's body absorbs a
            -- wildcard-valued witness but not an unevaluable one, and any other
            -- body is read only when the witness is not a wildcard.
            --
            -- Only a body that itself holds a probabilistic let is bound. The
            -- duplication compounds only through such nesting, and a leaf body
            -- factor is typically an indicator whose dim and flag fold to
            -- constants inline but not through a tuple ('closeResult' records
            -- the -O2 cost of routing constants through one), so the innermost
            -- level keeps the inline form -- and single-let programs their
            -- emitted code.
            let bodyReadable = if bindingIsSink then notIR readsAnyW else notIR anyW
            let bodyBlock = openWith [(toInvCN, appliedSample)] () *> bodyO
            bodyRes <- shareUnlessLeaf sr "body_factor" (holdsProbabilisticLet bodyExpr)
                         [guard, bodyReadable] bodyBlock
            -- Independent factors: probabilities multiply, dims add, branch counts add.
            let combined = prodP sr scaled bodyRes
            -- A sink's body factor absorbs a wildcard-VALUED witness, which is
            -- why it may answer with the body alone. It cannot absorb an
            -- unevaluable one: there is no witness to bind, and letting the body
            -- proceed with a wildcard in its place is exactly the silent p = 1.0
            -- this refusal exists to prevent. So a sink refuses here too.
            -- A wildcard witness -- the recovered value is ANY, or a step of the
            -- chain read one (unevaluable) -- means the binding's one occurrence
            -- sits under an ANY slot of the observation, which constrains
            -- nothing there: the marginal is the body's own inference with the
            -- binding left random, its occurrence never evaluated (the slot's
            -- 'anySafe' answers first). That holds for any single-use binding --
            -- fresh randomness elsewhere in the body is independent of it -- not
            -- only a sink (fuzz-admission-oracle-bugs item 8: @snd (draw h =
            -- Uniform in (exp h, True))@ answered p(True) = 0; @draw z = x + 1.0
            -- in (z, Uniform)@ at @(ANY, 0.5)@ refused). A sink keeps its cheaper
            -- answer for a wildcard-valued witness, and a body that cannot be
            -- compiled this way keeps the refusal.
            unevaluable <- if not singleUse then return (constResult anyRefusal) else do
              let openBody = bindBody binding
              let openMeta = withBindingLaw (extendMetaForLambda meta (getTypeInfo l) toInvCN) binding toInvCN
              r <- (Just <$> scoped (toIRInference openMeta cumulative openBody sample))
                     `catchError` (\_ -> return Nothing)
              -- Bound ONCE ('closeResult'), like the body factor above: unpacked
              -- inline, every field of the result carried its own copy of the
              -- open body, which holds the next binding's fold and so its own
              -- four copies -- ~8x per binding on independent single-use lets
              -- (task witness-fold-open-body-copied-per-field). Its guards are
              -- exactly the conditions 'whenAny' reads it under ('guardedZero'
              -- adds 'guard' outside): a wildcard witness, and for a sink an
              -- unevaluable one. As for the body factor, only a body that itself
              -- holds a probabilistic let is bound: the copies compound only
              -- through such nesting, and a leaf block's constant dim and flag
              -- fold away inline but not through the shared tuple.
              --
              -- The open body is read only where the witness is a wildcard,
              -- and the binding's one occurrence is read only behind its
              -- slot's own wildcard test, so it is never evaluated. It is still
              -- a free variable of the block, which the IR contract does not
              -- allow, whatever the evaluation order (task
              -- ir-contract-violations-in-compiler-output: @draw x = Uniform
              -- in draw y = Uniform in (x, y)@ at @(ANY, 0.5)@ read @x@ in an
              -- arm that bound it nowhere). So it is replaced by the wildcard
              -- it stands for: the witness's own value where that is
              -- evaluable, and a value the dead read cannot tell from it where
              -- not. Substituted rather than bound: a leaf block is copied per
              -- field, and a binding with it.
              case r of
                Just openO ->
                  shareUnlessLeaf sr "open_body" (holdsProbabilisticLet openBody)
                    [guard, if bindingIsSink then readsAnyW else anyW]
                    (substFreeOpen toInvCN (IRConst VAny) openO)
                Nothing -> return (constResult anyRefusal)
            let whenAny whenAnySink whenUneval
                  | bindingIsSink = IRIf readsAnyW whenUneval whenAnySink
                  | singleUse     = whenUneval
                  | otherwise     = anyRefusal
            let guardAny ok whenAnySink whenUneval = IRIf anyW (whenAny whenAnySink whenUneval) ok
            return (underLambdas lambdaVars (guardedZero (zip3Result guardAny combined bodyRes unevaluable)))
   -- A wildcard in a finite leaf of the witness that the body reads again
   -- (task any-mark-passed-as-recursive-call-state). The witness is the
   -- query slot itself, so an ANY there reaches every other read of the
   -- bound variable as a value: @draw e = ev prev in e : gen (snd e)@ at
   -- @[(0.0, ANY), ..]@ handed @gen@ the ANY as its state, every @prev == 0@
   -- test answered False, and the marginal was the @prev = 1@ arm alone. The
   -- slot is marginal, so it is summed out: where the leaf is ANY at run
   -- time (and its enclosing tuples are not), the binding's result is the
   -- mixture over the leaf's finite domain of the same result at the witness
   -- with that leaf fixed. The observation compares the fixed leaf against
   -- its ANY slot as a wildcard, the bound value's density is read at the
   -- fixed witness, and the body's other reads see a value. Exact by the law
   -- of total probability, whatever those reads do with it.
   --
   -- The result at a witness is compiled once, as a closure over the inverse
   -- ('pointInvertWith'), and called per leaf value, so the binding is not
   -- compiled once per value; the calls sit in the arm of the run-time test,
   -- so a query without the wildcard makes exactly the one call it made
   -- before. Only a leaf read by more than one occurrence, or by one that
   -- computes with it ('varFieldReads'), with a domain the bound value
   -- states ('fieldDomainOf'), qualifies; any other binding keeps its code.
   -- A point query of a value-typed body only: a closure-valued result has no
   -- mixture, and a cumulative one is left to the existing refusals.
   let enumLeaves =
         let occReads = varFieldReads (compilingProgram meta) (adtDecls meta) toInvCN (bindBody binding)
             overlapping p = [ r | r@(_, q) <- occReads, q `isPrefixOf` p || p `isPrefixOf` q ]
             readAgain p = let ov = overlapping p in length ov >= 2 || any (not . fst) ov
             leaves = [ (p, vals)
                      | p <- tupleLeafPaths (rType (getTypeInfo v)), readAgain p
                      , Just vals <- [fieldDomainOf (compilingProgram meta) 8 v p], not (null vals) ]
         -- At most 'wildcardLeafSumBound' witnesses per wildcard pattern. Not
         -- the materialization budget: that is the dense tables' off switch,
         -- and the sum is not a table.
         in if length occReads >= 2 && product (map (length . snd) leaves) <= wildcardLeafSumBound
              then leaves else []
   let isArrowRT = case rt of TArrow _ _ -> True; _ -> False
   let pointInvert chain
         | cumulative || isArrowRT || not (null lambdaVars) || null enumLeaves = pointInvertWith id chain
         | otherwise = do
            let sr = semiringOf meta
            invExprP <- pruneDeadLetIns <$> materializeAnchors meta (invValue chain)
            invExprGuard <- pruneDeadLetIns <$> materializeAnchors meta (invGuard chain)
            invExprReadsAny <- pruneDeadLetIns <$> materializeAnchors meta (invReadsAny chain)
            let lInv = IRLambda (boundVar ++ tag) invExprP
            let atSample e = IRApply (IRLambda (boundVar ++ tag) e) sample
            -- Whether the witness may be evaluated at all: inside the
            -- inverse's domain and not computed from a wildcard.
            let evaluable = IRIf (atSample invExprReadsAny) constFalseIR (atSample invExprGuard)
            inverseParam <- mkVariable "inverse"
            atWitness <- mkVariable "at_witness"
            resO <- scoped (pointInvertWith (const (IRVar inverseParam)) chain)
            setVariables [(atWitness, IRLambda inverseParam (closeExpr resO packResult))]
            argVar <- mkVariable "witness_arg"
            -- The result at the witness 'fixLeaves' makes of the inverse's.
            let callAt fixLeaves = do
                  r <- mkVariable "at_w"
                  setVariables [(r, IRApply (IRVar atWitness)
                                   (IRLambda argVar (fixLeaves (IRApply lInv (IRVar argVar)))))]
                  return (unpackResult r)
            let leafIsAny w [] = IRUnaryOp OpIsAny w
                leafIsAny w (st : rest) = IRIf (IRUnaryOp OpIsAny w) constFalseIR (leafIsAny (fieldStepIR st w) rest)
            let go [] fixLeaves = callAt fixLeaves
                go ((p, vals) : rest) fixLeaves = do
                  let w = fixLeaves (IRApply lInv sample)
                  summedO <- scoped $ do
                    terms <- forM vals $ \k ->
                      go rest (\x -> setFieldIR p (IRConst (valueToIR k)) (fixLeaves x))
                    foldM (\a b -> mixP sr (IROp OpPlus (rBranches a) (rBranches b)) a b) (head terms) (tail terms)
                  keptO <- scoped (go rest fixLeaves)
                  r <- mkVariable "marginal_leaf"
                  setVariables [(r, IRIf (IRIf evaluable (leafIsAny w p) constFalseIR)
                                       (closeExpr summedO packResult) (closeExpr keptO packResult))]
                  return (unpackResult r)
            go enumLeaves id
   -- The engines of a probabilistic application, as data, in dispatch order
   -- ('engineOrder', the one statement of it, which the modality engine's
   -- 'bindingCerts' lists certificates in too): each entry's applicability is
   -- the predicate the modality engine's let rule reads, and its
   -- construction. First applicable wins. A construction that declines
   -- ('Left') passes its diagnostic on to the next applicable engine; one
   -- that refuses refuses the variant. Enumeration is first in the order but
   -- is not constructed here: it is tried at the Apply arm's earlier
   -- equations ('isEnumerableApplication', under the materialization budget),
   -- ahead of the dead-binding and leading-argument handling a 'Binding'
   -- needs, so a binding reaching this point is one it declined.
   -- Where none applies, the set-witness engine is asked anyway, for its
   -- diagnostic: its predicate is its necessary condition only.
   let engineFor k = case k of
         EnumerationEngine -> Nothing
         PlanEngine -> planApplicable meta rt binding <&> \_ _ ->
              planWitnessApply meta cumulative rt binding sample
         PointInversionEngine -> pointInversion <&> \chain diag -> do
              bound <- bindIfConditions meta binding chain
              case bound of
                Just chain' -> Right <$> pointInvert chain'
                Nothing -> return (Left diag)
         AffineEngine -> affineMarginalisable meta rt binding <&> \(x, lamBody) _ ->
              Right <$> affineCollapse x lamBody
         JointAffineEngine -> jointAffineApplicable meta rt binding <&> \ja _ ->
              jointAffineApply meta cumulative binding ja sample
         WorldsEngine -> setWitnessApplicable meta binding <&> \_ diag ->
              Right <$> setWitnessApply meta cumulative rt binding diag sample
         -- Last, after the set-witness engine's fallback below too: that
         -- one can answer where the set-witness predicate, only its
         -- necessary condition, declined (the all-ANY mask variant of
         -- let-bindings/letWitnessedChain), and must keep doing so.
         InPlaceEngine -> Nothing
   let engines = [ (engineLabel k, engineFor k) | k <- engineOrder ]
   -- Set-valued witnesses invert the observation structurally into guarded
   -- constraint sets on the bound variable (intervals from comparisons, case
   -- splits from ifs, intersections across occurrences) and measure them
   -- against the bound distribution (design set-valued-witnesses).
   let compiledFrom name = when (verbose (compilerConfig meta) >= 1) $
         traceM ("binding of '" ++ userBound ++ "' (" ++ lChainName ++ ", "
                 ++ (if cumulative then "integrate" else "probability") ++ ") compiled by " ++ name)
       userBound = case l of Expr _ (Lambda n _) -> n; _ -> toInvCN
   -- Where no engine applies, the set-witness engine is asked anyway, and
   -- where it refuses, the in-place engine answers if it applies.
   let fallback diag = case inPlaceApplicable rt binding of
         Nothing -> setWitnessApply meta cumulative rt binding diag sample
         Just inPlace -> do
           sw <- (Right <$> scoped (setWitnessApply meta cumulative rt binding diag sample)) `catchError` (return . Left)
           case sw of
             Right o -> inline o
             Left _ -> do
               compiledFrom (engineLabel InPlaceEngine)
               toIRInference meta cumulative inPlace sample
   dispatchEngines compiledFrom engines fallback


-- PROBE (task gaussian-catch-all-dispatch-on-codegen-law), not for merging.
probeLine :: CompilerMetadata -> Expr -> String
probeLine meta e = "PROBE\t" ++ show (pType (getTypeInfo e))
  ++ "\ttoday=" ++ (if today then "take" else "skip")
  ++ "\tshape=" ++ shape e
  ++ "\tstatic=" ++ kind sj
  ++ "\tcodegen=" ++ kind cj
  ++ "\treadsRecovered=" ++ show readsRec
  ++ "\treadsMarg=" ++ show (mentionsAffineVar meta e)
  ++ "\tbinding=" ++ show isBinding
  ++ "\tlawEnvVar=" ++ varStatus
  ++ "\tfree=" ++ show (Set.toList (freeVarsExpr e)) ++ "\tenv=" ++ show [ (k, bvRecovered b, isJust (bvForm b)) | (k, b) <- Map.toList (lawEnv meta) ]
  ++ "\texpr=" ++ take 200 (show e)
  where
    ti = getTypeInfo e
    today = if pType ti == PNormal then gaussianLeaf meta e else not (hasOwnInferenceHandler meta e)
    sj = ModalityInfer.lawJust (nodeLaw meta e)
    rec = recoveredVars meta
    readsRec = not (null rec)
    cj = if readsRec then ModalityInfer.lawJust (ModalityInfer.reinferLawGiven (reinferContext meta) rec e) else sj
    kind j = case j of
      ModalityInfer.JLeaf n _ -> "leaf:" ++ n
      ModalityInfer.JAffine _ -> "affine"
      ModalityInfer.JDirac _ -> "dirac"
      ModalityInfer.JStructured n _ -> "structured:" ++ n
      ModalityInfer.JBinding _ -> "binding"
      ModalityInfer.JReturns _ _ -> "returns"
      ModalityInfer.JUnjustified -> "unjustified"
      _ -> takeWhile (/= ' ') (ModalityInfer.renderJustification j)
    isBinding = case e of
      Expr _ (Apply l _) -> case Map.lookup (chainName (getTypeInfo l)) (lawTable meta) of
        Just (ModalityInfer.Law _ (ModalityInfer.JBinding _)) -> True
        _ -> case Map.lookup (ModalityInfer.callBindingKey (chainName ti)) (lawTable meta) of
          Just (ModalityInfer.Law _ (ModalityInfer.JBinding _)) -> True
          _ -> False
      _ -> False
    varStatus = case e of
      Expr _ (Var n) -> case Map.lookup n (lawEnv meta) of
        Just bv -> "bound(form=" ++ show (isJust (bvForm bv)) ++ ",rec=" ++ show (bvRecovered bv) ++ ")"
        Nothing -> case lookup n (typeEnv meta) of
          Just (_, True) -> "top"
          Just (_, False) -> "local-notInLawEnv"
          Nothing -> "none"
      _ -> "-"
    shape (Expr _ nd) = case nd of
      Var "Normal" -> "Normal"
      Var n -> case lookup n (typeEnv meta) of
        Just (_, False) -> "localVar"
        Just (_, True) -> "topVar"
        _ -> "var?"
      Apply (Expr _ (Lambda _ _)) _ -> "lambdaRedex"
      Apply _ _ -> "apply"
      IfThenElse {} -> "if"
      InjF (Named n) _ -> n
      ReadNN _ _ -> "ReadNN"
      _ -> takeWhile (/= ' ') (show nd)


-- PROBE: (mu, sigma) of a catch-all node. Under NEST_PROBE_GATE=A4 a node
-- whose codegen law is affine is built by the affine algebra, which follows
-- calls, redexes and the binder environment; a leaf by the scalar extractor.
gaussianParams :: CompilerMetadata -> Expr -> CompilerMonad (IRExpr, IRExpr)
gaussianParams meta e
  | probeGate == Just "A4"
  , ModalityInfer.JAffine _ <- ModalityInfer.lawJust (codegenLaw meta e) = collapseAffine <$> affineFormOf meta e
  | otherwise = toIRNormalParams meta e

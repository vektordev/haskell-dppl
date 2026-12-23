-- | The @run*C@ entry points: run a compiled program's generate, probability,
-- integrate or writeLogits function in the reference interpreter, with the
-- program's mock networks ("MockNN") as its neural oracle. "SPLL.Prelude"
-- re-exports them, next to the @run*@ variants that compile first.
--
-- Kept apart from the compile driver in "SPLL.Prelude" because the test
-- suite's interpreter fingerprint (@test/ImpactManifest.hs@) hashes this
-- module's import closure: an interpreter-run corpus check's verdict depends
-- on the compiled IR (in its key already) and on the code here, not on how
-- the IR was produced. Keep its imports to the interpreter's side.
module SPLL.RunCompiled
  ( runGenC
  , runProbC
  , runIntegC
  , runGenNamedC
  , runProbNamedC
  , runIntegNamedC
  , runGenWith
  , runProbWith
  , runIntegWith
  , withTopKCutoff
  , hiddenArguments
  , runWriteLogitsC
  , runWriteLogitsRandC
  ) where

import SPLL.ReservedNames (topKCutoffName, accProbInitName)
import SPLL.Lang.Types (CompilerError, Program(..))
import SPLL.PartitionPlan (validateWriteLogitsGaussian)
import SPLL.IntermediateRepresentation
import SPLL.IR.Neural (NeuralOracle)
import SPLL.IR.Value (GenericValue(..))
import SPLL.IRTypeCheck (CheckedIR, checkedEnv, passOver)
import IRInterpreter (generateRand, generateDet, generateRandE)
import MockNN (programMockOracle)
import Control.Monad.Random (Rand, RandomGen, evalRand)
import System.Random (mkStdGen)
import Data.Char (toUpper)
import Data.List (find)
import Data.Maybe (fromMaybe)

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
runGenNamedC p = runGenWith (programMockOracle p)

-- | The @run*NamedC@ entry points with the networks given, instead of the
-- program's own mocks.
runGenWith :: (RandomGen g) => NeuralOracle -> CheckedIR -> String -> [IRValue] -> Rand g IRValue
runGenWith oracle compiled name args =
  case genFun (lookupIREnv name (checkedEnv compiled)) of
    Just (gen, _) -> generateRand oracle compiled (map IRConst args) gen
    -- Unlike the prob/integ runners there is no error channel in the return
    -- type to report this through.
    Nothing -> error (missingVariant "generate" "gen" (lookupIREnv name (checkedEnv compiled)))

runProbNamedC :: Program -> CheckedIR -> String -> [IRValue] -> IRValue -> Either CompilerError IRValue
runProbNamedC p = runProbWith (programMockOracle p)

runProbWith :: NeuralOracle -> CheckedIR -> String -> [IRValue] -> IRValue -> Either CompilerError IRValue
runProbWith oracle compiled name args x =
  case probFun (lookupIREnv name (checkedEnv compiled)) of
    Nothing -> Left (missingVariant "probability" "prob" (lookupIREnv name (checkedEnv compiled)))
    Just (prob, _) -> generateDet oracle compiled (map IRConst args') prob
      -- topK-compiled prob functions take an accumulated-probability parameter
      -- right after the sample; seed it with the semiring's multiplicative
      -- identity at the query root -- linear 1.0, or log-space 0.0. Hardcoding
      -- 1.0 here silently discarded all probability mass under logSpace, since
      -- the compiled cutoff comparisons expect a log-space accumulator
      -- (task topk-logspace-unsound).
      -- The runtime cutoff follows it, read from the env's TOP_K_CUTOFF (the
      -- compiled-in default, or whatever 'withTopKCutoff' set).
      where args' = x : fst (hiddenArguments compiled) ++ args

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

-- | What a compiled probability function and an integrate function take between the value
-- and the program's own arguments: under topK, the accumulated probability to start from
-- (the former only) and the cutoff.
hiddenArguments :: CheckedIR -> ([IRValue], [IRValue])
hiddenArguments compiled = case topKCutoff compiled of
  Just cutoff -> ([accProbInit compiled, cutoff], [cutoff])
  Nothing -> ([], [])

-- The IRCompiler emits ACC_PROB_INIT alongside TOP_K_CUTOFF, in the same
-- space (linear 1.0 / log-space 0.0), so the caller never has to know
-- separately whether the compilation was log-space.
accProbInit :: CheckedIR -> IRValue
accProbInit checked = fromMaybe (VFloat 1.0) (lookup accProbInitName (envConsts (checkedEnv checked)))

runIntegC :: Program -> CheckedIR -> [IRValue] -> IRValue -> Either CompilerError IRValue
runIntegC p compiled = runIntegNamedC p compiled "main"

runIntegNamedC :: Program -> CheckedIR -> String -> [IRValue] -> IRValue -> Either CompilerError IRValue
runIntegNamedC p = runIntegWith (programMockOracle p)

runIntegWith :: NeuralOracle -> CheckedIR -> String -> [IRValue] -> IRValue -> Either CompilerError IRValue
runIntegWith oracle compiled name args sample =
  case integFun (lookupIREnv name (checkedEnv compiled)) of
    -- A topK-compiled integrate function takes the runtime cutoff right
    -- after the sample (no acc_prob: its root seeds its own).
    Just (integ, _) -> generateDet oracle compiled (map IRConst (sample : snd (hiddenArguments compiled) ++ args)) integ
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

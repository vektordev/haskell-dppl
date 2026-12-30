{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE TemplateHaskell #-}

module TestInternals (
  internalsTests,
  slowInternalsTests
) where

import SPLL.IRTypeCheck (CheckedIR, pattern CheckedEnv, inferIRExpr)
import SPLL.Lang.Lang
import SPLL.Lang.Types

import ArbitrarySPLL ()

import Test.QuickCheck hiding (collect, label, sample, total)
import SPLL.Typing.RInfer (tryAddRTypeInfo, RTypeError(..), addRTypeInfo)
import SPLL.Typing.RType (RType(..))
import SPLL.Prelude
import SPLL.Parser (tryParseProgram)
import SPLL.DrawSinking (sinkEnumerableDraws)
import SPLL.Analysis (annotate, annotateEnumsProg, definitelyUntagged, closedConstant, materializationDomain, withinMaterializationBudget, structuralTag, listedTag)
import qualified SPLL.CodeGenPyTorch
import qualified SPLL.CodeGenJulia
import SPLL.Typing.Infer (addTypeInfo, addModalityLaws)
import SPLL.Typing.ModalityInfer (Law(..), Justification(..), EngineCert(..), engineName)
import SPLL.Typing.ForwardChaining (WorldsShape(..))
import SPLL.Typing.ForwardChaining (FCData, annotateProg, progToFCData, isInvertibleLambda, isWitnessedLambda, untag, getTag)
import qualified Data.Set as Set
import qualified Data.Map.Strict as Map
import SPLL.AutoNeural (PartitionPlan(..), makePartitionPlan, makeProb, InputSlot(..), inputSlots, inputWidth, inputLayoutString, planLayoutString)
import qualified SPLL.AutoNeural
import MockNN (flattenMockInput, mockInputFor, shapedMockLogits, planAwareMockLogits)
import SPLL.IntermediateRepresentation
import SPLL.IR.PResult (resultImpossible, pattern VProbDim, pattern VProbDimBC)
import SPLL.CompilerConfig
import SPLL.Semiring (semiringSuffix, prunedDim)
import SPLL.IRGatherPass (gatherPassExpr)
import SPLL.IRUtil (irEnvNodeCount)
import SPLL.OptimizerProjection (optimizerConfig)
import IRInterpreter (valueConformsTo)
import SPLL.IRLeafTablePass (leafTablePassExpr)
import SPLL.IROptimizer (defaultOptimizerConfig, postProcess, optimizeEnv, optimizeIREnv, shareNetworkCallsCounted, deterministicGens, distributeIf, headHash, OptEnv(..), emptyOptEnv, optEnvFromADTs, simplify, propagateCondition)
import SPLL.CodeGenPyTorchBatched (adtEnv, adtEnvWith, batchedGuard, enumAdtNames, generateFunctionsBatched, prepBatchedBody, structural)
import SPLL.IR.ADT (accessorMismatchMessage, implicitFunctionNames, implicitFunctionImpl, implicitFunctionApplicable)
import SPLL.IRCompiler (injFLatentVerdicts, materializationVerdicts, planFactorExternals, enumeratedCount)
import SPLL.Typing.PType (PType(Integrate, Deterministic, Bottom))
import Data.Foldable (toList)
import Data.List (isInfixOf, intercalate, isPrefixOf, isSuffixOf, sort, nub, tails)
import Data.Maybe (fromMaybe, mapMaybe)
import Control.Exception (AllocationLimitExceeded(..), try, evaluate, finally, ErrorCall(..))
import System.Mem (disableAllocationLimit, enableAllocationLimit, getAllocationCounter, setAllocationCounter)
import ScalingCheck (Point(..), Verdict(..), climb)
import System.Timeout (timeout)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, assertBool, assertEqual, assertFailure, (@?=))
import SPLL.IR.Neural (noNeurals, neuralOracle, NeuralPrimitive(..), oracleSignatures)
import SPLL.IR.Type (IRType(..), IRADTDecl(..))
import SPLL.Typing.AlgebraicDataTypes (irADTDecl, fieldReads)
import Data.Either (isLeft)
import IRInterpreter (generateDet, generateRand)
import TestCaseParser (Backend(..), TestCase(..), ExpectFailure(..), CodeVariant(..), expectationProb, expectationDim, defaultBackends,
                        parseTestCasesFromString, corpusPplPath, corpusTstPath, TstFile(..), parseTstFileFromString)
import CorpusSweep (Corpus, CorpusEntry(..), SweepSpec(..), Tier(..), SlowHeader(..), corpusSweepAll, sweepLoaderNames)
import System.Directory (listDirectory)
import System.FilePath ((</>), takeExtension)
import Data.Char (isAlphaNum)
import Test.Tasty.QuickCheck (testProperties, testProperty)
import System.Random (StdGen, mkStdGen)
import Control.Monad.Random (Rand, evalRand)
import Control.Monad (forM, forM_, replicateM, when)
import Data.Number.Erf (erf)
import Utils (splitByString, reflexiveEq)
import Data.Maybe (isJust)
import TestSupport (expectVariantRefused, mustCheck, partialReads)
import Data.Functor.Identity (runIdentity)
import qualified PredefinedFunctions as PF
import SPLL.Validator (validateProgram)
import SPLL.ReservedNames (queryParamName, distributionPrimitiveNames, languageKeywords, reservedIdentifierReason, internalNameReason, pythonReservedIdentifiers, juliaReservedIdentifiers)
import System.Process (readProcessWithExitCode)
import System.Exit (ExitCode(..))
import SPLL.TestKit.Runner (withJulia, findTorchPython, noTorch)
import SPLL.TestKit.Answer (Answer(..), answersAgree)
import BackendAgreement (AgreementCase(..), Query(..), interpreterAnswer, interpreterBodyAnswer, runPythonBatch, runJuliaBatch, renderDisagreement,
                         runPythonBatchWith, runJuliaBatchWith, Disagreement(..), interpreterGenerateFails,
                         prepareBatchedCase, runBatchedPythonBatch)


-- | The (prob, dim) pair a probability query must return; a different shape
-- is a compiler bug rather than a wrong number, so say which.
probDimOf :: IRValue -> (Double, Int)
probDimOf (VProbDim p d) = (p, d)
probDimOf v = error ("probability query returned " ++ show v ++ ", not a (prob, dim) pair")

-- | As 'probDimOf', for a countBranches build's (prob, dim, branchCount).
probDimBCOf :: IRValue -> (Double, Int, Double)
probDimBCOf (VProbDimBC p d bc) = (p, d, bc)
probDimBCOf v = error ("probability query returned " ++ show v ++ ", not a (prob, dim, bc) triple")

prop_tMapId :: Expr -> Property
prop_tMapId expr = tMap getTypeInfo expr === expr

prop_tMapMId :: Expr -> Property
prop_tMapMId expr = tMapM (return . getTypeInfo) expr === [expr]
    -- Ensures the test works with any monad that can be used with tMapM
    -- forAll (return . getTypeInfo) $ \typeInfoFunc ->
        -- Run tMapM and check if the result is identical to the original
        -- tMapM typeInfoFunc expr === return expr

-- Helper: type-check a single-function program
typechecks :: Program -> Bool
typechecks p = case tryAddRTypeInfo p of
  Right _ -> True
  Left _  -> False

-- GreaterType (SPLL.Typing.RType) is a transient unification device used only
-- inside RInfer's constraint solver (unifies/greaterType) to defer choosing
-- between two candidate types; it must never survive into an RType annotation
-- once inference has finished (task cleanup-rinfer).
containsGreaterType :: RType -> Bool
containsGreaterType (GreaterType _ _) = True
containsGreaterType (ListOf t)        = containsGreaterType t
containsGreaterType (Tuple t1 t2)     = containsGreaterType t1 || containsGreaterType t2
containsGreaterType (TEither t1 t2)   = containsGreaterType t1 || containsGreaterType t2
containsGreaterType (TArrow t1 t2)    = containsGreaterType t1 || containsGreaterType t2
containsGreaterType _                 = False

exprSubtree :: Expr -> [Expr]
exprSubtree e = e : concatMap exprSubtree (getSubExprs e)

-- Property: for any (untyped) generated program, if RType inference succeeds,
-- no GreaterType ever appears in any of the resulting RType annotations.
-- Ill-typed programs (Left) are out of scope for this invariant -- there is no
-- annotated tree to inspect. So are programs that declare one name twice
-- (function or neural): the Validator rejects those before RInfer runs in the
-- real pipeline, and RInfer's monomorphization assumes unique names.
-- Like Left, they pass vacuously rather than being discarded, so they cost no
-- test budget.
prop_noGreaterTypeAfterRInfer :: Program -> Property
prop_noGreaterTypeAfterRInfer prog = case tryAddRTypeInfo prog of
  _ | hasDuplicateDecl -> property True
  Left _ -> property True
  Right typed ->
    let allRTypes = [ rType (getTypeInfo e)
                     | (_, body) <- functions typed
                     , e <- exprSubtree body ]
    in property (not (any containsGreaterType allRTypes))
  where
    declNames = map fst (functions prog) ++ [ n | (n, _, _) <- neurals prog ]
    hasDuplicateDecl = Set.size (Set.fromList declNames) /= length declNames

-- plus on two float constants should succeed
test_plusFloat :: TestTree
test_plusFloat = testCase "plusFloat" $
  assertBool "plus TFloat TFloat should typecheck" $
    typechecks (Program [("main", constF 1.0 #+# constF 2.0)] [] [] [] [])

-- plus on two int constants should succeed
test_plusInt :: TestTree
test_plusInt = testCase "plusInt" $
  assertBool "plusI TInt TInt should typecheck" $
    typechecks (Program [("main", constI 1 #<+># constI 2)] [] [] [] [])

-- Bool + Bool should be rejected with a ClassConstraintViolation
test_plusBoolReject :: TestTree
test_plusBoolReject = testCase "plusBoolReject" $ do
  let src = unlines
        [ "coin = if Uniform < 0.5 then True else False"
        , "main = coin + coin"
        ]
  case tryParseProgram "<test>" src of
    Left err -> assertFailure ("Parse failed: " ++ show err)
    Right prog -> case tryAddRTypeInfo prog of
      Left (ClassConstraintViolation _ _ _) -> return ()
      other -> assertFailure ("Expected ClassConstraintViolation, got: " ++ show other)

classConstraintTests :: TestTree
classConstraintTests = testGroup "classConstraints"
  [ test_plusFloat
  , test_plusInt
  , test_plusBoolReject
  ]

-- Specification test: a closed-form tuple-of-normals program with known, constant
-- parameters.  The writeLogits function is expected to recover those parameters directly
-- from the compiled SPLL distribution rather than reading the raw NN logit-vector slots.
--
-- Expected writeLogits output: [mu1, sigma1, mu2, sigma2] = [2.0, 1.5, -1.0, 0.5]
-- regardless of which sample is passed in.
--
-- makeWriteLogitsPlan handles TuplePlan by delegating each Continuous sub-plan to
-- the per-component normal function (main_normal_fst / main_normal_snd), which
-- returns (mu, sigma) derived from the compiled SPLL program rather than the raw
-- NN logit vector.
test_writeLogitsTupleGaussianParams :: TestTree
test_writeLogitsTupleGaussianParams = testCase "writeLogitsTupleGaussianParams" $ do
  let src = unlines
        [ "neural tupleNN :: (Symbol -> (Float, Float))"
        , "main = (1.5 * Normal + 2.0, 0.5 * Normal + (-1.0))"
        ]
  prog <- case tryParseProgram "<test>" src of
    Left err -> assertFailure ("Parse failed: " ++ show err) >> return undefined
    Right p  -> return p
  -- Closed-form program: no outer params, so runWriteLogits takes an empty arg list.
  -- The writeLogits function lives on main (the value producer), derived from its
  -- (Float, Float) output.
  case runWriteLogits defaultCompilerConfig prog "main" [] of
    Left err -> assertFailure ("runWriteLogits failed: " ++ err)
    Right (VList lst) -> do
      let items = toList lst
      assertEqual "writeLogits length" 4 (length items)
      -- writeLogits must recover the actual distribution parameters,
      -- not the mock NN's random output.
      let checkSlot i expected = case items !! i of
            VFloat actual ->
              assertBool ("slot " ++ show i ++ ": expected " ++ show expected
                          ++ ", got " ++ show actual)
                         (abs (actual - expected) < 1.0e-6)
            other -> assertFailure ("slot " ++ show i ++ " is not VFloat: " ++ show other)
      checkSlot 0   2.0   -- mu1
      checkSlot 1   1.5   -- sigma1
      checkSlot 2 (-1.0)  -- mu2
      checkSlot 3   0.5   -- sigma2
    Right other -> assertFailure ("expected VList, got: " ++ show other)

-- Property: for a discrete-output program, the writeLogits output (probability vector) should
-- sum to approximately 1.0 for any mock NN sym input.
-- Tests with the discrete nonidentity program: main sym = if discreteNN sym == 0 then 2 else 0
-- Output type Int with values [0,1,2], so writeLogits returns [P(0), P(1), P(2)] which must
-- sum to 1.
test_writeLogitsDiscreteSumsToOne :: TestTree
test_writeLogitsDiscreteSumsToOne = testCase "writeLogitsDiscreteSumsToOne" $ do
  let src = unlines
        [ "neural discreteNN :: (Symbol -> Int) of [0, 1, 2]"
        , "main sym = if discreteNN sym == 0 then 2 else 0"
        ]
  prog <- case tryParseProgram "<test>" src of
    Left err -> assertFailure ("Parse failed: " ++ show err) >> return undefined
    Right p  -> return p
  -- Try several different mock syms; each should give a prob vector summing to 1.
  let mockSyms = [ VTuple (VInt 0) (VInt s) | s <- [0, 1, 42, 100, 999] ]
  mapM_ (\sym -> case runWriteLogits defaultCompilerConfig prog "main" [sym] of
    Left err -> assertFailure ("runWriteLogits failed: " ++ err)
    Right (VList lst) -> do
      let items = toList lst
          total = sum [ x | VFloat x <- items ]
      assertBool ("writeLogits probs should sum to ~1.0, got " ++ show total)
                 (abs (total - 1.0) < 1.0e-4)
    Right other -> assertFailure ("expected VList, got: " ++ show other)
    ) mockSyms

-- Property: for the Gaussian identity program, writeLogits always returns exactly 2 elements
-- and sigma > 0, regardless of mock sym.
test_writeLogitsGaussianSigmaPositive :: TestTree
test_writeLogitsGaussianSigmaPositive = testCase "writeLogitsGaussianSigmaPositive" $ do
  let src = unlines
        [ "neural gaussNN :: (Symbol -> Float)"
        , "main sym = gaussNN sym"
        ]
  prog <- case tryParseProgram "<test>" src of
    Left err -> assertFailure ("Parse failed: " ++ show err) >> return undefined
    Right p  -> return p
  let mockSyms = [ VTuple (VInt 0) (VInt s) | s <- [0, 1, 7, 42] ]
  mapM_ (\sym -> case runWriteLogits defaultCompilerConfig prog "main" [sym] of
    Left err -> assertFailure ("runWriteLogits failed: " ++ err)
    Right (VList lst) -> do
      let items = toList lst
      assertEqual "writeLogits length for Gaussian" 2 (length items)
      case items of
        [_, VFloat sigma] ->
          assertBool ("sigma should be positive, got " ++ show sigma) (sigma > 0)
        _ -> assertFailure ("expected [mu, sigma], got: " ++ show items)
    Right other -> assertFailure ("expected VList, got: " ++ show other)
    ) mockSyms

-- A standalone "neural writeLogits :: Int of [...]" declaration registers a PartitionPlan
-- annotation for Int without declaring any callable network. main's Int output picks up
-- that registry entry, so main's own writeLogits group produces the registered number of
-- slots (3) even though Int is not auto-derivable on its own.
test_writeLogitsUsesStandaloneRegistration :: TestTree
test_writeLogitsUsesStandaloneRegistration = testCase "writeLogitsUsesStandaloneRegistration" $ do
  let src = unlines
        [ "neural writeLogits :: Int of [0, 1, 2]"
        , "neural decA :: (Symbol -> Int)"
        , "main sym = decA sym"
        ]
  prog <- case tryParseProgram "<test>" src of
    Left err -> assertFailure ("Parse failed: " ++ show err) >> return undefined
    Right p  -> return p
  let sym = VTuple (VInt 0) (VInt 42)
  case runWriteLogits defaultCompilerConfig prog "main" [sym] of
    Left err          -> assertFailure ("runWriteLogits main failed: " ++ err)
    Right (VList lst) -> assertEqual "main writeLogits length" 3 (length (toList lst))
    Right other       -> assertFailure ("expected VList, got: " ++ show other)

-- A program with no neural declarations at all, whose main has an auto-derivable output
-- type (Bool), still gets an writeLogitsFun on its own "main" group (task
-- encode-main-auto-derived). The writeLogits output is a probability vector over
-- [True, False], queried from main_prob, so it must sum to ~1.0.
test_writeLogitsMainAutoDerivedBool :: TestTree
test_writeLogitsMainAutoDerivedBool = testCase "writeLogitsMainAutoDerivedBool" $ do
  let src = unlines
        [ "main = if Uniform < 0.3 then True else False"
        ]
  prog <- case tryParseProgram "<test>" src of
    Left err -> assertFailure ("Parse failed: " ++ show err) >> return undefined
    Right p  -> return p
  case runWriteLogits defaultCompilerConfig prog "main" [] of
    Left err -> assertFailure ("runWriteLogits main failed: " ++ err)
    Right (VList lst) -> do
      let items = toList lst
          total = sum [ x | VFloat x <- items ]
      assertEqual "writeLogits length over [True, False]" 2 (length items)
      assertBool ("writeLogits probs should sum to ~1.0, got " ++ show total)
                 (abs (total - 1.0) < 1.0e-4)
    Right other -> assertFailure ("expected VList, got: " ++ show other)

-- Registry-first: main's Int output is not auto-derivable, but the read-logits network's
-- "of [0,1,2]" registers a PartitionPlan for Int into writeLogitsDecls (the of-clause
-- sugar). So main's own group gets an writeLogitsFun, sliced by that registry entry
-- (length 3) — the registry ∪ auto-derive rule from the parent design
-- (encode-partitionplan-decoupling). The read-logits group itself hosts no writeLogits
-- (it is an NN1 reader).
test_writeLogitsMainIntViaRegistry :: TestTree
test_writeLogitsMainIntViaRegistry = testCase "writeLogitsMainIntViaRegistry" $ do
  let src = unlines
        [ "neural decA :: (Symbol -> Int) of [0, 1, 2]"
        , "main sym = decA sym"
        ]
  prog <- case tryParseProgram "<test>" src of
    Left err -> assertFailure ("Parse failed: " ++ show err) >> return undefined
    Right p  -> return p
  let sym = VTuple (VInt 0) (VInt 42)
      writeLogitsLen target = case runWriteLogits defaultCompilerConfig prog target [sym] of
        Left err          -> assertFailure ("runWriteLogits " ++ target ++ " failed: " ++ err) >> return (-1)
        Right (VList lst) -> return (length (toList lst))
        Right other       -> assertFailure ("expected VList, got: " ++ show other) >> return (-1)
  lenMain <- writeLogitsLen "main"
  assertEqual "main writeLogits length (registry Int)" 3 lenMain
  -- The read-logits group is an NN1 reader and hosts no writeLogits.
  case runWriteLogits defaultCompilerConfig prog "decA_auto" [sym] of
    Left _  -> return ()
    Right v -> assertFailure ("decA_auto should host no writeLogits, got: " ++ show v)

-- A program with no neural declarations whose main has a type that is neither
-- auto-derivable nor in the registry (a list) gets NO writeLogitsFun — the addition is purely
-- additive and degrades to a clean "no writeLogits function" error rather than crashing.
test_writeLogitsMainNotRepresentable :: TestTree
test_writeLogitsMainNotRepresentable = testCase "writeLogitsMainNotRepresentable" $ do
  let src = unlines
        [ "main = (Normal : (Normal : []))"
        ]
  prog <- case tryParseProgram "<test>" src of
    Left err -> assertFailure ("Parse failed: " ++ show err) >> return undefined
    Right p  -> return p
  case runWriteLogits defaultCompilerConfig prog "main" [] of
    Left err -> assertBool ("error should mention main has no writeLogits function, got: " ++ err)
                           ("main" `isInfixOf` err)
    Right v  -> assertFailure ("expected main to have no writeLogitsFun, got: " ++ show v)

-- main's output type is auto-derivable (Bool); main carries its own writeLogitsFun even when a
-- read-logits declaration shares that type. The read-logits group itself hosts no writeLogits
-- (it is an NN1 reader), so only "main" is addressable for writeLogits.
test_writeLogitsMainAndReadLogitsShareType :: TestTree
test_writeLogitsMainAndReadLogitsShareType = testCase "writeLogitsMainAndReadLogitsShareType" $ do
  let src = unlines
        [ "neural decB :: (Symbol -> Bool)"
        , "main sym = if decB sym then True else False"
        ]
  prog <- case tryParseProgram "<test>" src of
    Left err -> assertFailure ("Parse failed: " ++ show err) >> return undefined
    Right p  -> return p
  let sym = VTuple (VInt 0) (VInt 42)
  case runWriteLogits defaultCompilerConfig prog "main" [sym] of
    Left err          -> assertFailure ("runWriteLogits main failed: " ++ err)
    Right (VList lst) -> assertEqual "main writeLogits length over [True, False]" 2 (length (toList lst))
    Right other       -> assertFailure ("expected VList, got: " ++ show other)
  -- The read-logits group is an NN1 reader and hosts no writeLogits.
  case runWriteLogits defaultCompilerConfig prog "decB_auto" [sym] of
    Left _  -> return ()
    Right v -> assertFailure ("decB_auto should host no writeLogits, got: " ++ show v)

-- An *auxiliary* (non-main) function with sum-type output gets a correct, non-stub Either
-- writeLogits via its OWN prob function (classify_prob) — proving the old null-probFnName stub
-- arms are gone (they emitted all-zero vectors). The flag slot is a real P(Left) = P(cond).
-- (task encode-per-function-endpoints, encode_aux_either)
test_writeLogitsAuxEither :: TestTree
test_writeLogitsAuxEither = testCase "writeLogitsAuxEither" $ do
  let src = unlines
        [ "neural writeLogits :: Either Int Bool of ([0] | _)"
        , "classify s = if Uniform < s then left 0 else right True"
        , "main s = classify s"
        ]
  prog <- case tryParseProgram "<test>" src of
    Left err -> assertFailure ("Parse failed: " ++ show err) >> return undefined
    Right p  -> return p
  case runWriteLogits defaultCompilerConfig prog "classify" [VFloat 0.4] of
    Left err -> assertFailure ("runWriteLogits classify failed: " ++ err)
    Right (VList lst) -> do
      let items = toList lst
      assertEqual "Either writeLogits length (flag + Int[0] + Bool[True,False])" 4 (length items)
      case items of
        (VFloat flag : _) -> do
          assertBool ("flag should be a real P(Left) ~= 0.4, not a zero stub, got " ++ show flag)
                     (abs (flag - 0.4) < 1.0e-3)
        _ -> assertFailure ("expected a VFloat flag slot, got: " ++ show items)
    Right other -> assertFailure ("expected VList, got: " ++ show other)

-- writeLogits(readLogits(L)) ≈ normalise(L): for an identity `main sym = nnB sym` over a Bool
-- read-logits network, writeLogits reproduces the (normalised) read-logits distribution.
-- Spiking the mock NN toward a value shifts the written distribution toward that value, and
-- the slots always sum to 1 — i.e. reading then re-writing is a no-op on the normalised
-- logit vector. (encode_roundtrip_noop)
test_writeLogitsRoundtripNoop :: TestTree
test_writeLogitsRoundtripNoop = testCase "writeLogitsRoundtripNoop" $ do
  let src = unlines
        [ "neural nnB :: (Symbol -> Bool)"
        , "main sym = nnB sym"
        ]
  prog <- case tryParseProgram "<test>" src of
    Left err -> assertFailure ("Parse failed: " ++ show err) >> return undefined
    Right p  -> return p
  let spike v = VTuple (VInt 1) (VTuple v (VInt 0))
      encSlots sym = case runWriteLogits defaultCompilerConfig prog "main" [sym] of
        Left err          -> assertFailure ("runWriteLogits main failed: " ++ err) >> return []
        Right (VList lst) -> return [ x | VFloat x <- toList lst ]
        Right other       -> assertFailure ("expected VList, got: " ++ show other) >> return []
  slotsTrue  <- encSlots (spike (VBool True))
  slotsFalse <- encSlots (spike (VBool False))
  assertEqual "Bool writeLogits length" 2 (length slotsTrue)
  assertBool ("True-spiked slots should sum to ~1, got " ++ show slotsTrue)
             (abs (sum slotsTrue - 1.0) < 1.0e-4)
  assertBool ("False-spiked slots should sum to ~1, got " ++ show slotsFalse)
             (abs (sum slotsFalse - 1.0) < 1.0e-4)
  assertBool ("readLogits->writeLogits should track the input: True-spiked P(True) > 0.5, got " ++ show (head slotsTrue))
             (head slotsTrue > 0.5)
  assertBool ("readLogits->writeLogits should track the input: False-spiked P(True) < 0.5, got " ++ show (head slotsFalse))
             (head slotsFalse < 0.5)

-- Sibling positive case to the reversed-shape rejection (TestRejection/reversedNeuralShapeDecl):
-- with the (Bool -> Symbol) reversed declaration gone, Bool auto-derives and main's own
-- writeLogits yields the exact [P(True), P(False)] vector — confirming the registration job
-- survives via honest syntax / auto-derivation.
test_writeLogitsBoolExactProbs :: TestTree
test_writeLogitsBoolExactProbs = testCase "writeLogitsBoolExactProbs" $ do
  let src = "main = if Uniform < 0.4 then True else False"
  prog <- case tryParseProgram "<test>" src of
    Left err -> assertFailure ("Parse failed: " ++ show err) >> return undefined
    Right p  -> return p
  case runWriteLogits defaultCompilerConfig prog "main" [] of
    Left err -> assertFailure ("runWriteLogits main failed: " ++ err)
    Right (VList lst) -> case [ x | VFloat x <- toList lst ] of
      [pT, pF] -> do
        assertBool ("P(True) should be ~0.4, got " ++ show pT) (abs (pT - 0.4) < 1.0e-4)
        assertBool ("P(False) should be ~0.6, got " ++ show pF) (abs (pF - 0.6) < 1.0e-4)
      other -> assertFailure ("expected [P(True), P(False)], got: " ++ show other)
    Right other -> assertFailure ("expected VList, got: " ++ show other)

-- | True if `name` is directly applied (IRApply (IRVar name) _) anywhere inside
-- an enumeration loop body.  Used to check that NN forward calls are hoisted
-- out of loops.
--
-- The loop is a tensor map: an enumerated sum is built as 'BReduce' over
-- 'BMap' over 'BTensor' (design ir-tensor-values; the @IREnumSum@ spelling this
-- once also matched was retired by task retire-irenumsum).
nnCallInsideEnumSum :: String -> IRExpr -> Bool
nnCallInsideEnumSum name (IRBuiltin BMap [IRLambda _ body, _]) = containsDirectNNApply name body
nnCallInsideEnumSum name expr = any (nnCallInsideEnumSum name) (getIRSubExprs expr)

-- | Is there an enumeration loop anywhere in this expression? Guards the
-- hoisting assertion above against going vacuous.
irAnyLoop :: IRExpr -> Bool
irAnyLoop e = isLoop e || any irAnyLoop (getIRSubExprs e)
  where
    isLoop (IRBuiltin BMap _) = True
    isLoop _ = False

-- The argument must be searched too: the network call sits in argument
-- position of its own reader (@name_auto_prob (name sym) x@), so stopping at
-- the first @IRApply (IRVar _)@ answered False for exactly the nested shape it
-- was meant to catch -- which is how the second operand's unhoisted call went
-- unnoticed (task plusi-second-operand-oracle-not-hoisted).
containsDirectNNApply :: String -> IRExpr -> Bool
containsDirectNNApply name (IRApply (IRVar v) arg) = v == name || containsDirectNNApply name arg
containsDirectNNApply name expr = any (containsDirectNNApply name) (getIRSubExprs expr)

-- | mNistAdd: readMNist(a) ++ readMNist(b) — the NN forward pass is loop-invariant
-- w.r.t. the enumeration over digit values, so it must be hoisted outside the loop.
test_nnHoistedOutOfEnumSum :: TestTree
test_nnHoistedOutOfEnumSum = testCase "nnHoistedOutOfEnumSum" $ do
  path <- corpusPplPath "mNistAdd"
  src <- readFile path
  case tryParseProgram "mNistAdd.ppl" src of
    Left err -> assertFailure ("Parse error: " ++ show err)
    Right prog ->
      case compile defaultCompilerConfig prog of
        Left err -> assertFailure ("Compile error: " ++ show err)
        Right irEnv -> do
          (probExpr, _) <- case probFun (lookupIREnv "main" irEnv) of
            Just pf -> return pf
            Nothing -> assertFailure "compiled main has no probability variant"
          -- Assert the loop is there before asserting nothing is inside it:
          -- the property is "hoisted out of the loop", so a compile with no
          -- loop at all would satisfy the negative check vacuously. That is
          -- not hypothetical -- it is what happened when the enum-sum lowering
          -- (design ir-tensor-values) replaced the loop with a tensor map.
          assertBool "mNistAdd's probability body should still contain an enumeration loop" $
            irAnyLoop probExpr
          assertBool "readMNist forward call should be hoisted outside the enumeration loop" $
            not (nnCallInsideEnumSum "readMNist" probExpr)

-- | The same property one enumeration deeper, on the program task
-- plusi-second-operand-oracle-not-hoisted was filed from: the sum feeds a
-- helper, and the helper's result a continuous mixture, so the plusI loop sits
-- inside two further loops. Before the fix the second operand's network call
-- ran once per cell of all three -- 1900 calls for one query at the MNIST
-- domain, against 1 for the first operand.
test_nnHoistedOutOfNestedEnumSum :: TestTree
test_nnHoistedOutOfNestedEnumSum = testCase "nnHoistedOutOfNestedEnumSum" $ do
  let src = unlines
        [ "neural n :: (Symbol -> Int) of [0, 1]"
        , "toF d = if d == 0 then 0.0 else if d == 1 then 1.0 else 2.0"
        , "main a b = (toF (n(a) ++ n(b))) + Normal * 0.5" ]
  case tryParseProgram "<test>" src of
    Left err -> assertFailure ("Parse error: " ++ show err)
    Right prog ->
      case compile defaultCompilerConfig prog of
        Left err -> assertFailure ("Compile error: " ++ show err)
        Right irEnv -> do
          (probExpr, _) <- case probFun (lookupIREnv "main" irEnv) of
            Just pf -> return pf
            Nothing -> assertFailure "compiled main has no probability variant"
          assertBool "the probability body should still contain an enumeration loop" $
            irAnyLoop probExpr
          assertBool "neither operand's network call may sit inside an enumeration loop" $
            not (nnCallInsideEnumSum "n" probExpr)

-- | Task split-read-field-leaf-rebuilt-per-world: a field read of a split
-- neural record was measured inside every enclosing field's loop, so at
-- enumeration depth k the leaf @see_auto_prob@ ran 2^(k+1) - 2 times per query
-- where 2k suffice (126 against 12 per face on the exact-EIG Guess-Who model).
-- Each nested field's measure is now tabulated once ahead of the loops. The
-- check: no reader sits more than one enumeration loop deep (the outermost
-- field's read stays in its own loop, which costs the same |domain| reads),
-- while the loops themselves are still there. Corpus
-- neural/splitReadFieldChain pins the values.
test_splitReadFieldLeafTabulated :: TestTree
test_splitReadFieldLeafTabulated = testCase "splitReadFieldLeafTabulated" $ do
  path <- corpusPplPath "splitReadFieldChain"
  src <- readFile path
  prog <- either (\e -> assertFailure ("parse error: " ++ show e) >> error "unreachable") return
            (tryParseProgram path src)
  irEnv <- either (\e -> assertFailure ("compile error: " ++ show e) >> error "unreachable") return
             (compile defaultCompilerConfig { noIntegrate = True } prog)
  (probExpr, _) <- case probFun (lookupIREnv "main" irEnv) of
    Just pf -> return pf
    Nothing -> assertFailure "compiled main has no probability variant"
  let depths = readerDepths 0 probExpr
  assertBool "main's probability body should still enumerate the fields" (irAnyLoop probExpr)
  assertBool "main's probability body should still read see_auto_prob" (not (null depths))
  assertBool ("a field leaf read sits " ++ show (maximum depths)
              ++ " enumeration loops deep; tabulated leaves sit at most one deep")
    (maximum depths <= 1)
  where
    readerDepths :: Int -> IRExpr -> [Int]
    readerDepths d (IRBuiltin BMap [IRLambda _ body, t]) = readerDepths (d + 1) body ++ readerDepths d t
    readerDepths d e@(IRApply (IRVar v) _) | v == "see_auto_prob" = d : concatMap (readerDepths d) (getIRSubExprs e)
    readerDepths d e = concatMap (readerDepths d) (getIRSubExprs e)

-- | Task batched-topk-noisy-if-fold-of-reads-disagrees: whether an operand's
-- marginal is materialized is gated on the size of its compiled leaf, and the
-- scalar compile's leaf held the nested draw tables --batched leaves out
-- ('nestedDrawTables'). On neural/noisyIfFoldOfReads the scalar leaf was then
-- over 'maxTabulatedLeafNodes', so scalar answered through the joint
-- enumeration (no topK guard) while batched materialized (guarded per cell),
-- and the two pruned differently: Slow.BatchedPython topk-is-per-element.
-- Both compiles now materialize the same cells.
test_tabulatedLeafBackendIndependent :: TestTree
test_tabulatedLeafBackendIndependent = testCase "tabulatedLeafBackendIndependent" $ do
  path <- corpusPplPath "noisyIfFoldOfReads"
  src <- readFile path
  prog <- either (\e -> assertFailure ("parse error: " ++ show e) >> error "unreachable") return
            (tryParseProgram path src)
  let cells b = do
        irEnv <- either (\e -> assertFailure ("compile error: " ++ show e) >> error "unreachable") return
                   (compile defaultCompilerConfig { noIntegrate = True, topKThreshold = Just 0.3, batched = b } prog)
        case probFun (lookupIREnv "main" irEnv) of
          Just (pf, _) -> return (matCells pf)
          Nothing -> assertFailure "compiled main has no probability variant" >> error "unreachable"
  scalarCells <- cells False
  batchedCells <- cells True
  assertBool "the batched compile should materialize s - toF z" (batchedCells > 0)
  assertEqual "materialized cells, scalar against batched" batchedCells scalarCells
  where
    matCells :: IRExpr -> Int
    matCells e = (case e of
                    IRLetIn n _ _ | "mat_cell" `isInfixOf` n -> 1
                    _ -> 0)
                 + sum (map matCells (getIRSubExprs e))

-- | Saturated applications of the network @name@ anywhere in the expression.
-- The reader @name_auto_prob (name sym) x@ is not one: its head is a
-- different name, and only the inner @name sym@ is counted.
countNNApply :: String -> IRExpr -> Int
countNNApply name e = here + sum (map (countNNApply name) (getIRSubExprs e))
  where here = case e of
          IRApply (IRVar v) _ | v == name -> 1
          _                               -> 0

-- | Task repeated-neural-read-not-shared: a program reading several fields of
-- one network read, each through its own read, called the network once per
-- field, inside that field's enumeration loop and under the guards the field
-- equations add -- 2J calls of @see(img)@ per query. The optimizer now shares
-- them, so main's probability body holds exactly one application, outside
-- every loop. Covered: the ticket's @define@ spelling, the J=20 @draw@ corpus
-- program, and the exact-EIG Guess-Who shape (the constructor is a further
-- binding's value).
test_repeatedNeuralReadShared :: TestTree
test_repeatedNeuralReadShared = testGroup "repeatedNeuralReadShared"
  [ testCase "define spelling, 4 fields" $ checkSrc "<define4>" (unlines
      [ "data Face = Face x0::Bool, x1::Bool, x2::Bool, x3::Bool"
      , "neural see :: (Symbol -> Face)"
      , "tells yes no truth = if truth then Uniform < yes else Uniform < no"
      , "main img ="
      , "  define truth = see img in"
      , "  Face (tells 0.9 0.2 (x0 truth)) (tells 0.9 0.2 (x1 truth)) (tells 0.9 0.2 (x2 truth)) (tells 0.9 0.2 (x3 truth))" ])
  , testCase "draw spelling, 20 fields (corpus drawProductReadPerField20)" $ checkCorpus "drawProductReadPerField20"
  , testCase "Guess-Who shape (corpus drawProductReadUnderBinding)" $ checkCorpus "drawProductReadUnderBinding"
  ]
  where
    checkCorpus base = do
      path <- corpusPplPath base
      readFile path >>= checkSrc path
    checkSrc label src = case tryParseProgram label src of
      Left err -> assertFailure ("Parse error: " ++ show err)
      Right prog -> case compile defaultCompilerConfig prog of
        Left err -> assertFailure ("Compile error: " ++ show err)
        Right irEnv -> do
          (probExpr, _) <- case probFun (lookupIREnv "main" irEnv) of
            Just pf -> return pf
            Nothing -> assertFailure "compiled main has no probability variant"
          -- The loops are still there (the property is not vacuous) ...
          assertBool "main's probability body should still enumerate the fields" (irAnyLoop probExpr)
          -- ... and the one network call is outside all of them.
          assertEqual "network applications of see in main's probability body" 1
            (countNNApply "see" probExpr)
          assertBool "the shared call must not sit inside an enumeration loop"
            (not (nnCallInsideEnumSum "see" probExpr))

-- | Task neural-read-arg-hoisted-out-of-guard: in an enumerated draw on a
-- recursive walk, @case ys of { [] -> f x; y : _ -> g y }@ compiles
-- each arm under an if on a let-bound condition weight (@l_condF@), which
-- reads @ys@ only through its binding. The network sharing pass took that
-- condition for one that does not read the argument and bound @g(ys[0])@
-- above the loop, outside every if inside it, so @ys = []@ crashed on
-- @head []@. Every application of @g@ in walk's probability body must stay
-- in the loop, under an if arm of the loop body (the walk's own @isNull xs@
-- if, which encloses the loop, does not count).
test_neuralReadArgStaysUnderGuard :: TestTree
test_neuralReadArgStaysUnderGuard = testCase "neuralReadArgStaysUnderGuard" $ do
  let src = unlines
        [ "neural f :: (Symbol -> Int) of [0, 1]"
        , "neural g :: (Symbol -> Int) of [0, 1]"
        , "walk xs ys = case xs of { [] -> True; x : rest -> draw t = (case ys of { [] -> f x; y : _ -> g y }) in (if t == 1 then walk rest ys else False) }"
        , "main xs ys = walk xs ys" ]
  prog <- either (\e -> assertFailure ("parse error: " ++ show e) >> error "unreachable") return
            (tryParseProgram "<guardedRead>" src)
  irEnv <- either (\e -> assertFailure ("compile error: " ++ show e) >> error "unreachable") return
             (compile defaultCompilerConfig { noIntegrate = True } prog)
  pf <- case probFun (lookupIREnv "walk" irEnv) of
    Just (pf, _) -> return pf
    Nothing -> assertFailure "compiled walk has no probability variant" >> error "unreachable"
  assertBool "walk's probability body should apply g" (countNNApply "g" pf > 0)
  assertEqual "applications of g outside the loop, or in it but under no if arm" 0 (unguarded Nothing pf)
  where
    -- Nothing: outside every enumeration loop, where an application of g has
    -- left the guard that sits inside the loop body. Just armed: inside one.
    unguarded :: Maybe Bool -> IRExpr -> Int
    unguarded st e = case e of
      IRBuiltin BMap [IRLambda _ body, d] -> unguarded (Just False) body + unguarded st d
      IRIf c t f     -> unguarded st c + unguarded (arm st) t + unguarded (arm st) f
      IRSelect c t f -> unguarded st c + unguarded (arm st) t + unguarded (arm st) f
      IRApply (IRVar v) a | v == "g" -> (if st == Just True then 0 else 1) + unguarded st a
      _ -> sum (map (unguarded st) (getIRSubExprs e))
    arm = fmap (const True)

-- | The scoping rules of 'shareNetworkCallsCounted' (task
-- repeated-neural-read-not-shared), on hand-built IR: what may be shared, and
-- what must stay where it is.
test_networkShareScoping :: TestTree
test_networkShareScoping = testGroup "networkShareScoping"
  [ testCase "arms whose condition does not read the argument share one call above the if" $ do
      let e = IRIf (IRVar "c") (IROp OpPlus call one) (IROp OpMult call two)
      case share e of
        IRLetIn v val (IRIf (IRVar "c") t f) -> do
          val @?= call
          t @?= IROp OpPlus (IRVar v) one
          f @?= IROp OpMult (IRVar v) two
        other -> assertFailure ("expected one binding above the if, got " ++ show other)
  , testCase "a condition reading the argument keeps the call under it" $ do
      -- Lifted above this if, @n(x)@ would run on the ANY sentinel the
      -- condition exists to keep away from it.
      let guardC = IRUnaryOp OpIsAny (IRVar "x")
          e = IRIf guardC (IROp OpPlus call one) (IROp OpMult call two)
      share e @?= e
      -- Within one guarded arm, sharing is still fine.
      let e2 = IRIf guardC zero (IROp OpPlus call call)
      case share e2 of
        IRIf c t (IRLetIn v val body) -> do
          c @?= guardC
          t @?= zero
          val @?= call
          body @?= IROp OpPlus (IRVar v) (IRVar v)
        other -> assertFailure ("expected the call shared inside the guarded arm, got " ++ show other)
  , testCase "a condition reading the argument through a let alias keeps the call under it" $ do
      -- Task neural-read-arg-hoisted-out-of-guard: the compiler binds an
      -- if's condition (@l_condF@) before the if, so the condition reads the
      -- argument only through that binding. It still guards the call.
      let guardC = IRUnaryOp OpIsAny (IRVar "x")
          e = IRLetIn "c" guardC (IRLetIn "c2" (IRUnaryOp OpNot (IRVar "c"))
                (IRIf (IRVar "c2") (IROp OpPlus call one) (IROp OpMult call two)))
      share e @?= e
      -- The same aliasing on the argument's side: the call reads @y@, bound
      -- to @x@, and the condition reads @x@.
      let callY = IRApply (IRVar "n") (IRVar "y")
          e2 = IRLetIn "y" (IRVar "x") (IRIf guardC (IROp OpPlus callY one) (IROp OpMult callY two))
      share e2 @?= e2
  , testCase "a single loop-invariant call leaves the loop; a loop-dependent one stays" $ do
      let dep = IRApply (IRVar "n") (IRVar "k")
          loopE = IRBuiltin BMap [IRLambda "k" (IROp OpPlus call dep), IRVar "dom"]
      case share loopE of
        IRLetIn v val (IRBuiltin BMap [IRLambda "k" body, IRVar "dom"]) -> do
          val @?= call
          body @?= IROp OpPlus (IRVar v) dep
        other -> assertFailure ("expected the invariant call bound outside the loop, got " ++ show other)
  , testCase "a rebound argument is a different value and is not merged" $ do
      let e = IROp OpPlus call (IRLetIn "x" one call)
      share e @?= e
  , testCase "an impure argument is never shared" $ do
      let drawCall = IRApply (IRVar "n") (IRSample IRUniform)
          e = IROp OpPlus drawCall drawCall
      share e @?= e
  , testCase "a name that is not a declared network is left to CSE" $ do
      let other = IRApply (IRVar "m") (IRVar "x")
          e = IRIf (IRVar "c") other other
      share e @?= e
  ]
  where
    call = IRApply (IRVar "n") (IRVar "x")
    zero = IRConst (VFloat 0.0)
    one = IRConst (VFloat 1.0)
    two = IRConst (VFloat 2.0)
    share = fst . shareNetworkCallsCounted (emptyOptEnv { optNeurals = Set.fromList ["n"] })

-- A program with no "main" function must be rejected with a descriptive
-- CompilerError early on, instead of crashing deep in the IR lookup
-- (lookupIREnv) or with a failed irrefutable pattern match in
-- runGen/runProb/runInteg.
test_missingMainFunction :: TestTree
test_missingMainFunction = testCase "missingMainFunction" $ do
  let prog = Program [("notMain", constF 1.0)] [] [] [] []
  let assertMissingMain label result = case result of
        Left err -> assertBool (label ++ ": error should mention 'main', got: " ++ err)
                                ("main" `isInfixOf` err)
        Right _ -> assertFailure (label ++ ": expected a CompilerError for a program without 'main'")
  assertMissingMain "compile" (compile defaultCompilerConfig prog)
  assertMissingMain "runGen" (runGen defaultCompilerConfig prog [] :: Either CompilerError (Rand StdGen IRValue))
  assertMissingMain "runProb" (runProb defaultCompilerConfig prog [] (VFloat 1.0))
  assertMissingMain "runInteg" (runInteg defaultCompilerConfig prog [] (VFloat 1.0))

-- Regression for observe-partials-umbrella N4: addP's mixture combinator used to
-- decide "which branch contributed zero" via an epsilon-approximate float compare
-- (floatApproxEqThresh = 1e-10). A far-tail continuous density is legitimately
-- smaller than that threshold without being the impossible-event zero the check
-- was meant to catch, so it got mistaken for the *other* (structurally zero, wrong
-- constructor arm) branch and silently discarded. The probTolerance-based End2End
-- harness can't see this: a tail density this small is already within tolerance of
-- 0, so a magnitude check would pass either way. What distinguishes fixed from
-- broken is that the broken path collapses to an *exact* 0.0/dim 0, so assert
-- non-zero-ness and dimensionality directly instead.
test_farTailEitherDensityNotZeroed :: TestTree
test_farTailEitherDensityNotZeroed = testCase "farTailEitherDensityNotZeroed" $ do
  let prog = Program [("main", ifThenElse (normal #>#  constF 0.0) (left normal) (right unit))] [] [] [] []
  case runProb defaultCompilerConfig prog [] (VEither (Left (VFloat 7.0))) of
    Right (VProbDim p d) -> do
      assertBool ("expected a nonzero far-tail density, got exactly " ++ show p) (p > 0)
      assertEqual "far-tail density must keep dim=1 (continuous)" 1 d
    other -> assertFailure ("expected a probability tuple, got: " ++ show other)

-- The same program past the float underflow floor -- the residual half of the
-- bug above (task addp-zero-check-non-total). At x=39 the true density is around
-- 1e-331, which is not representable: the density itself IS exactly 0.0, so no
-- amount of care with the zero test can tell it apart from an impossible branch
-- BY VALUE. What still distinguishes them is provenance, and that is what the
-- impossibility flag carries: the Left arm's density underflowed (possible,
-- dim 1), the Right arm's indicator did not match (impossible), so the mixture
-- must report the Left arm's dimension. Before the flag, this returned dim 0.
test_underflowedTailKeepsDimension :: TestTree
test_underflowedTailKeepsDimension = testCase "underflowedTailKeepsDimension" $ do
  let prog = Program [("main", ifThenElse (normal #>#  constF 0.0) (left normal) (right unit))] [] [] [] []
  case runProb defaultCompilerConfig prog [] (VEither (Left (VFloat 39.0))) of
    Right res@(VProbDim p d) -> do
      assertEqual "the density underflows to a true float zero at this depth" 0.0 p
      assertEqual "but the branch is possible, so the mixture keeps dim=1" 1 d
      assertEqual "and the result is not flagged impossible" (Just False) (resultImpossible res)
    other -> assertFailure ("expected a probability tuple, got: " ++ show other)

-- Task if-condition-approx-zero-drops-tiny-branch-mass: an if-arm's dead-arm
-- guard ('deadWeightIR') compared the condition's probability with 0.0
-- approximately (floatApproxEqThresh = 1e-10) in linear space, so an arm whose
-- condition has probability 1e-14 was dropped and its mass answered as
-- (0.0, impossible); log space compared exactly and kept it. The mass is far
-- below the corpus's probTolerance, so assert the value and the flag directly,
-- in both semirings, for a literal bound, a run-time bound and an ADT arm.
test_tinyConditionArmKeepsItsMass :: TestTree
test_tinyConditionArmKeepsItsMass = testCase "tinyConditionArmKeepsItsMass" $ do
  let parse src = case tryParseProgram "<test>" src of
        Left err -> assertFailure ("Parse failed: " ++ show err) >> return undefined
        Right p  -> return p
      check label conf prog params sample expected = case runProb conf prog params sample of
        Right res@(VProbDim p d) -> do
          let p' = if logSpace conf then exp p else p
          assertBool (label ++ ": expected " ++ show expected ++ ", got " ++ show p')
                     (abs (p' - expected) <= 1e-6 * expected)
          assertEqual (label ++ ": dim") 0 d
          assertEqual (label ++ ": not impossible") (Just False) (resultImpossible res)
        other -> assertFailure (label ++ ": expected a probability tuple, got: " ++ show other)
  literal <- parse "main = if Uniform < 1.0e-14 then True else False"
  runtime <- parse "main b = if Uniform < b then True else False"
  adt <- parse (unlines [ "data Obj = Obj | Nil", "main = if Uniform < 1.0e-15 then Obj else Nil" ])
  forM_ [(\c -> c, "linear"), (\c -> c { logSpace = True }, "log")] $ \(f, sp) ->
    forM_ [0, 1, 2] $ \o -> do
      let conf = f (defaultCompilerConfig { optimizerLevel = o })
          tag = sp ++ " -O" ++ show o
      check ("literal " ++ tag) conf literal [] (VBool True) 1e-14
      check ("runtime " ++ tag) conf runtime [VFloat 1e-14] (VBool True) 1e-14
      check ("adt " ++ tag) conf adt [] (VADT "Obj" []) 1e-15

-- The same bug scaled so the dropped mass is a density of 1.0 (the arm's body
-- is Uniform * t, a density of 1/t on [0, t]), checked on the interpreter and
-- the scalar text backends. With t a run-time parameter 5e-10, between the
-- interpreter's old threshold (1e-10) and pythonLib's isclose (1e-9), Python
-- alone dropped the arm. These were the known-issues pins
-- tinyConditionArmDroppedAsImpossible and tinyConditionArmPythonThreshold;
-- they are not corpus programs because the sampling sweeps cannot estimate a
-- density on an interval of width 5e-11.
test_tinyConditionArmScaledOnEveryBackend :: TestTree
test_tinyConditionArmScaledOnEveryBackend = testCase "tinyConditionArmScaledOnEveryBackend" $ do
  let rows = [ ("main = if Uniform < 0.00000000005 then Uniform * 0.00000000005 else 5.0 + Uniform", [], 2e-11)
             , ("main t = if Uniform < t then Uniform * t else 5.0 + Uniform", [VFloat 5e-10], 2e-10) ]
      want = Answered 1.0 1 False
  acs <- forM rows $ \(src, args, x) -> do
    prog <- case tryParseProgram "<test>" src of
      Left err -> assertFailure ("Parse failed: " ++ show err)
      Right p  -> return p
    env <- either (\e -> assertFailure (src ++ ": " ++ show e)) return (compile defaultCompilerConfig prog)
    let qs = [(QProb (VFloat x), want), (QProb (VFloat 5.5), want)]
    forM_ qs $ \(q, w) -> do
      let got = interpreterAnswer prog env args q
      assertBool (src ++ " interpreter at " ++ show q ++ ": want " ++ show w ++ ", got " ++ show got)
        (maybe False (answersAgree w) got)
    return (AgreementCase prog env args [] qs)
  pyD <- runPythonBatch acs
  assertBool (concatMap renderDisagreement pyD) (null pyD)
  withJulia "Internals julia arm" () $ \jl -> do
    jlD <- runJuliaBatch jl acs
    assertBool (concatMap renderDisagreement jlD) (null jlD)

-- Task enumerated-sum-over-density-body: an enumerated sum whose terms are
-- densities of different dims reports the lowest dim among the possible terms
-- and sums only the terms at that dim. Here the terms at (0, 3) are a dim-2
-- density (b true: both slots Normal) and a dim-1 one (b false: the second
-- slot is the atom 3.0), so the answer is the dim-1 term 0.5*phi(0). Pinned
-- here because the corpus's sampling sweep cannot estimate a mixed
-- atom/density point of a pair (corpus let-bindings/enumLetGatesFreshTupleDims
-- holds the other rows).
test_enumeratedSumLowestDimWins :: TestTree
test_enumeratedSumLowestDimWins = testCase "enumeratedSumLowestDimWins" $ do
  let src = "main = draw b = Uniform < 0.5 in if b then (Normal, Normal) else (Normal, 3.0)"
  prog <- case tryParseProgram "<test>" src of
    Left err -> assertFailure ("Parse failed: " ++ show err) >> return undefined
    Right p  -> return p
  case runProb defaultCompilerConfig prog [] (VTuple (VFloat 0.0) (VFloat 3.0)) of
    Right (VProbDim p d) -> do
      assertEqual "the dim-1 term outvotes the dim-2 one" 1 d
      assertBool ("expected 0.5*phi(0) = 0.19947, got " ++ show p) (abs (p - 0.5 / sqrt (2 * pi)) < 1.0e-9)
    other -> assertFailure ("expected a probability tuple, got: " ++ show other)

-- Design mar-sum-types-observe §3: renormalising an observation needs no
-- compiler feature of its own, because 'observe' keeps the result in Maybe --
-- the conditional distribution p(v | Just) is the ratio of two ordinary
-- probability queries, p(Just v) / p(Just ANY), and the denominator is what the
-- structural-ANY marginalisation over the sum type provides. Pinned as a
-- direct HUnit assertion rather than a .tst case because a ratio of two query
-- results is not expressible in the .tst expectation language.
test_observeRenormalizesViaJustAny :: TestTree
test_observeRenormalizesViaJustAny = testCase "observeRenormalizesViaJustAny" $ do
  -- Unconditionally: 1 with p=0.3, else 2 or 3 with p=0.35 each. Observing
  -- "v /= 1" rejects the 1, so the renormalised posterior is 2 and 3 at 1/2 each.
  let src = "main = observe (if Uniform < 0.3 then 1 else (if Uniform < 0.5 then 2 else 3)) (\\v -> not (v == 1))"
  prog <- case tryParseProgram "<test>" src of
    Left err -> assertFailure ("Parse failed: " ++ show err) >> return undefined
    Right p  -> return p
  let probOf v = case runProb defaultCompilerConfig prog [] v of
        Right (VProbDim p _) -> return p
        other -> assertFailure ("expected a probability tuple, got: " ++ show other) >> return 0
      approx name expected actual =
        assertBool (name ++ ": expected " ++ show expected ++ ", got " ++ show actual)
                   (abs (actual - expected) < 1.0e-9)
  pJust2   <- probOf (VEither (Right (VInt 2)))
  pJust3   <- probOf (VEither (Right (VInt 3)))
  pJustAny <- probOf (VEither (Right VAny))
  pNothing <- probOf (VEither (Left VUnit))
  approx "p(Just 2)" 0.35 pJust2
  approx "p(Just 3)" 0.35 pJust3
  -- The denominator is the marginal over the whole Just branch, i.e. exactly
  -- the mass the observation keeps.
  approx "p(Just ANY)" 0.7 pJustAny
  -- ... and the Maybe-valued result is a proper distribution to begin with:
  -- nothing is renormalised away by 'observe' itself (umbrella N2b).
  approx "p(Just ANY) + p(Nothing)" 1.0 (pJustAny + pNothing)
  approx "p(2 | Just)" 0.5 (pJust2 / pJustAny)
  approx "p(3 | Just)" 0.5 (pJust3 / pJustAny)

-- The flag's own meaning, in the case where value-based detection is right but
-- says nothing about why: a sample in the wrong Either arm is not a zero-valued
-- density, it is an event the program cannot produce.
test_structurallyImpossibleSampleIsFlagged :: TestTree
test_structurallyImpossibleSampleIsFlagged = testCase "structurallyImpossibleSampleIsFlagged" $ do
  let prog = Program [("main", left uniform)] [] [] [] []
  case runProb defaultCompilerConfig prog [] (VEither (Right (VFloat 0.5))) of
    Right res -> do
      assertEqual "wrong Either arm is impossible" (Just True) (resultImpossible res)
    other -> assertFailure ("expected a probability tuple, got: " ++ show other)
  -- ... whereas a sample the program CAN produce is never flagged, however
  -- little density it carries.
  case runProb defaultCompilerConfig prog [] (VEither (Left (VFloat 0.5))) of
    Right res -> assertEqual "a live arm is possible" (Just False) (resultImpossible res)
    other -> assertFailure ("expected a probability tuple, got: " ++ show other)

-- Uniform is the case where a *density* leaf really is a structural zero: off
-- its support the event cannot occur, and the mixture must be able to tell that
-- apart from the deep-tail case above (where the value is equally zero but the
-- event is possible).
test_uniformOffSupportIsImpossible :: TestTree
test_uniformOffSupportIsImpossible = testCase "uniformOffSupportIsImpossible" $ do
  let prog = Program [("main", uniform)] [] [] [] []
  case runProb defaultCompilerConfig prog [] (VFloat 2.0) of
    Right res -> assertEqual "2.0 is outside [0,1]" (Just True) (resultImpossible res)
    other -> assertFailure ("expected a probability tuple, got: " ++ show other)
  case runProb defaultCompilerConfig prog [] (VFloat 0.5) of
    Right res -> assertEqual "0.5 is in support" (Just False) (resultImpossible res)
    other -> assertFailure ("expected a probability tuple, got: " ++ show other)

-- An impossible result reports dim 0 whatever it was built from (task
-- impossible-branch-dimension-semantics), and the flag decides: a density that
-- underflows to 0.0 is possible and keeps its dim. Every compile that changes
-- what a function returns is asked: branch counts, log space, topK.
test_impossibleResultHasDimZero :: TestTree
test_impossibleResultHasDimZero = testGroup "an impossible result has dim 0"
  [ testCase (label ++ ", " ++ confName) $ do
      prog <- either (assertFailure . show) return (tryParseProgram "<dim>" (unlines src))
      case runProb conf prog [] query of
        Right res@(VProbDim p d) -> do
          assertEqual "flag" (Just imposs) (resultImpossible res)
          assertEqual "dim" dim d
          assertBool ("a zero, got " ++ show p) (p == (if logSpace conf then -1 / 0 else 0) || (logSpace conf && not imposs))
        other -> assertFailure ("expected a probability tuple, got: " ++ show other)
  | (label, src, query, imposs, dim) <-
      [ ("a leaf off its support", ["main = Uniform"], VFloat 2, True, 0)
      , ("a product, the first factor impossible", pair, VTuple (VFloat 2) (VFloat 0.5), True, 0)
      , ("a product, the last factor impossible", pair, VTuple (VFloat 0.5) (VFloat 2), True, 0)
      , ("a product of two underflowing tails", ["main = (Normal, Normal)"], VTuple (VFloat 40) (VFloat 40), False, 2)
      , ("an underflowing tail beside an impossible factor", ["main = (Normal, Uniform)"], VTuple (VFloat 40) (VFloat 2), True, 0)
      , ("a mixture of impossible products", ["main = if Uniform < 0.5 then (Uniform, 1) else (Uniform, 2)"], VTuple (VFloat 0.5) (VInt 3), True, 0)
      , ("a call", ["f a = (Uniform + a, Uniform)", "main = (f 1.0, Uniform)"], VTuple (VTuple (VFloat 1.5) (VFloat 2)) (VFloat 0.5), True, 0) ]
  , (confName, conf) <-
      [ ("default", defaultCompilerConfig), ("branch counts", defaultCompilerConfig { countBranches = True })
      , ("log space", defaultCompilerConfig { logSpace = True }), ("-O0", defaultCompilerConfig { optimizerLevel = 0 })
      , ("topK", defaultCompilerConfig { topKThreshold = Just 0 }) ]
  ]
  where pair = ["main = (Uniform, Uniform)"]

-- An InjF whose image is smaller than its type is a second way a *density*
-- result can be a structural zero, alongside a leaf's own support: observing a
-- value the function cannot produce. Where the inverse declares an
-- applicability test (exp, sq: b > 0) the flag comes from that test for free,
-- and where the argument has bounded support the observation is often caught
-- transitively -- pushed back through the inverse, it lands off the leaf's
-- support. Neither covers `sqrt` and `recip` at an observation whose preimage
-- lands back INSIDE the argument's support, which is why their inverses now
-- carry image tests of their own. p(sqrt(X) = -0.5) used to report X's density
-- at 0.25 (squaring maps the negative observation right back into [0,1]), and
-- p(recip(X) = 0) used to report NaN.
test_injFImageIsImpossible :: TestTree
test_injFImageIsImpossible = testGroup "InjF image constraints"
  [ testCase "sqrt: a negative observation is impossible, not X's density at its square" $ do
      let prog = Program [("main", sqrtF uniform)] [] [] [] []
      assertImpossible prog (VFloat (-0.5))
      assertPossible   prog (VFloat 0.9) 1.8
  , testCase "recip: a zero observation is impossible, not NaN" $ do
      let prog = Program [("main", recipF uniform)] [] [] [] []
      assertImpossible prog (VFloat 0.0)
      assertPossible   prog (VFloat 2.0) 0.25
  , testCase "exp: an observation off (0, inf) is impossible (via the declared applicability test)" $ do
      let prog = Program [("main", expF normal)] [] [] [] []
      assertImpossible prog (VFloat (-1.0))
      assertPossible   prog (VFloat 2.0) 0.1568740192789811
  ]
  where
    assertImpossible prog x = case runProb defaultCompilerConfig prog [] x of
      Right res@(VProbDim p _) -> do
        assertEqual ("probability at " ++ show x) 0.0 p
        assertEqual ("impossibility flag at " ++ show x) (Just True) (resultImpossible res)
      other -> assertFailure ("expected a probability tuple, got: " ++ show other)
    assertPossible prog x expected = case runProb defaultCompilerConfig prog [] x of
      Right res@(VProbDim p _) -> do
        assertBool ("expected " ++ show expected ++ " at " ++ show x ++ ", got " ++ show p)
                   (abs (p - expected) < 1e-9)
        assertEqual ("impossibility flag at " ++ show x) (Just False) (resultImpossible res)
      other -> assertFailure ("expected a probability tuple, got: " ++ show other)

-- Regression for observe-partials-umbrella: 'intersectSet's WPoint/WPoint case
-- (IRCompiler.hs) used to unconditionally keep the first witness and silently
-- discard the second whenever a let-bound stochastic Either is destructured
-- via the named-binding idiom `let e = ... in if isLeft e then fromLeft e
-- else fromRight e` -- three occurrences of `e` force the set-witness
-- fallback, which case-splits on `isLeft e` and then intersects that
-- condition's own witness (isLeft's inverse: tag-only, `Left VAny`) with the
-- branch's sample-derived witness (fromLeft's inverse, the actual value). The
-- condition's placeholder witness always won, so the compiled program ignored
-- the query sample entirely and returned the constant marginal
-- P(isLeft)+P(isRight)=1 for every query -- and, separately, a structurally
-- impossible sample (`Left ()`/Nothing, which fromLeft/fromRight's own guard
-- makes unreachable here) also wrongly returned 1 instead of 0, since neither
-- placeholder witness carries enough information to detect the Left-vs-Right
-- tag conflict on its own. Fixed by tracking, per witness, a runtime
-- "informative" guard (mirrors the witness expression's own branching -- a
-- single static flag can't work, since e.g. fromLeft/fromRight's *total*
-- inverse is only ANY-tainted on the arm that reconstructs a Nothing) and
-- using 'OpEq' -- already deep VAny-wildcard-aware in the interpreter -- as
-- the cross-check guard.
test_letBoundEitherDestructureUsesSample :: TestTree
test_letBoundEitherDestructureUsesSample = testCase "letBoundEitherDestructureUsesSample" $ do
  let boundE = ifThenElse (uniform #<# constF 0.5) (left normal) (right (constF 0.0))
  let body = ifThenElse (sisLeft (var "e")) (sfromLeft (var "e")) (sfromRight (var "e"))
  let prog = Program [("main", letIn "e" boundE body)] [] [] [] []
  let phi x = (1 / sqrt (2 * pi)) * exp (-0.5 * x * x)
  case runProb defaultCompilerConfig prog [] (VEither (Right (VFloat 0.3))) of
    Right (VProbDim p d) -> do
      assertBool ("expected 0.5*phi(0.3) =~ 0.1907, got " ++ show p) (abs (p - 0.5 * phi 0.3) < 0.0001)
      assertEqual "continuous arm keeps dim=1" 1 d
    other -> assertFailure ("expected a probability tuple, got: " ++ show other)
  case runProb defaultCompilerConfig prog [] (VEither (Left VUnit)) of
    Right (VProbDim p _) ->
      assertEqual "Nothing is structurally impossible here (fromLeft/fromRight always succeed under their own isLeft/isRight guard)" 0.0 p
    other -> assertFailure ("expected a probability tuple, got: " ++ show other)

-- Regression for observe-partials-umbrella N6, second half: 'intersectSet's
-- WPoint/WPoint case, once fixed to prefer whichever witness is informative
-- (above), still silently dropped information when TWO witnesses each hold
-- *complementary* partial knowledge of a composite (tuple) variable -- e.g.
-- one occurrence recovered only the first field via fst's inverse
-- (`TCons(b, VAny)`), another only the second via snd's (`TCons(VAny, b)`).
-- Neither side is "the informative one"; both need to be merged field-by-field.
-- The set-witness fallback's TCons-body case (`let e = (Normal, Uniform) in
-- (fst e, snd e)`, wrapped in a deterministic if to force the fallback instead
-- of the ordinary point-inversion path, which already merges this correctly
-- via ForwardChaining.hs's mergeExpr2) intersects exactly such a pair. Before
-- the fix, the second field silently fell back to a *marginal* (P(ANY)=1)
-- instead of the concrete point density -- invisible in the probability
-- magnitude (a marginal always integrates to exactly 1, masking the loss) but
-- visible in the dimensionality (1.0 instead of the correct 2.0, one
-- continuous dimension short). Fixed by 'mergeWitnessValue' recursing through
-- IRConstruct TgTuple to pick whichever side of each field is not ANY-tainted, checked
-- fresh per field via 'irRuntimeContainsAny' (a first attempt that checked
-- with 'OpEq' per decomposed field, mirroring the sibling Either fix, broke
-- this: OpEq's VAny-wildcard tolerance only applies to a VAny *nested inside*
-- a container comparison -- IRInterpreter.hs's cmp -- not a bare top-level
-- VAny, which a field-level comparison always is after decomposition; the
-- compatibility guard has to stay a single 'OpEq' on the whole undecomposed
-- value, where OpEq's own recursion already handles nested VAny correctly).
test_setWitnessMergesComplementaryTupleFields :: TestTree
test_setWitnessMergesComplementaryTupleFields = testCase "setWitnessMergesComplementaryTupleFields" $ do
  let boundE = tuple normal uniform
  let body = ifThenElse (constF 1.0 #># constF 0.0)
               (tuple (tfst (var "e")) (tsnd (var "e")))
               (tuple (constF 0.0) (constF 0.0))
  let prog = Program [("main", letIn "e" boundE body)] [] [] [] []
  let phi x = (1 / sqrt (2 * pi)) * exp (-0.5 * x * x)
  case runProb defaultCompilerConfig prog [] (VTuple (VFloat 0.3) (VFloat 0.7)) of
    Right (VProbDim p d) -> do
      assertBool ("expected phi(0.3)*1 =~ 0.3814, got " ++ show p) (abs (p - phi 0.3) < 0.0001)
      assertEqual "both fields recovered => dim=2 (two independent continuous slots)" 2 d
    other -> assertFailure ("expected a probability tuple, got: " ++ show other)

-- AutoNeural: auto-derivation of MultiValue annotations for the "Nothing" (no "of ...")
-- and "_" (MultiAuto) cases. Float, Bool, Tuple/Either/non-recursive ADTs of these can be
-- fully derived from the RType alone; Int and recursive ADTs cannot (unbounded/non-terminating).
test_autoDeriveFloat :: TestTree
test_autoDeriveFloat = testCase "autoDeriveFloat" $
  assertEqual "Float auto-derives to MultiContinuous"
    (Right MultiContinuous) (autoDeriveMultiValue [] TFloat)

test_autoDeriveBool :: TestTree
test_autoDeriveBool = testCase "autoDeriveBool" $
  assertEqual "Bool auto-derives to [True, False]"
    (Right (MultiDiscretes [VBool True, VBool False])) (autoDeriveMultiValue [] TBool)

test_autoDeriveIntFails :: TestTree
test_autoDeriveIntFails = testCase "autoDeriveIntFails" $ case autoDeriveMultiValue [] TInt of
  Left err -> assertBool ("error should mention Int: " ++ err) ("Int" `isInfixOf` err)
  Right mv -> assertFailure ("expected auto-derive of Int to fail, got: " ++ show mv)

test_autoDeriveTuple :: TestTree
test_autoDeriveTuple = testCase "autoDeriveTuple" $
  assertEqual "Tuple of (Bool, Float) auto-derives componentwise"
    (Right (MultiTuple (MultiDiscretes [VBool True, VBool False]) MultiContinuous))
    (autoDeriveMultiValue [] (Tuple TBool TFloat))

colorADT :: ADTDecl
colorADT = ADTDecl "Color" [("Red", []), ("Green", []), ("Blue", [])] Nothing

test_autoDeriveNonRecursiveADT :: TestTree
test_autoDeriveNonRecursiveADT = testCase "autoDeriveNonRecursiveADT" $
  assertEqual "non-recursive enum ADT auto-derives all constructors"
    (Right (MultiADT [("Red", []), ("Green", []), ("Blue", [])]))
    (autoDeriveMultiValue [colorADT] (TADT "Color"))

-- Recursive, no `depth`: auto-derivation has no finite enumeration to produce.
treeADT :: ADTDecl
treeADT = ADTDecl "Tree"
  [ ("Leaf", [("val", TInt)])
  , ("Node", [("l", TADT "Tree"), ("r", TADT "Tree")])
  ] Nothing

test_autoDeriveRecursiveADTFails :: TestTree
test_autoDeriveRecursiveADTFails = testCase "autoDeriveRecursiveADTFails" $ case autoDeriveMultiValue [treeADT] (TADT "Tree") of
  Left err -> assertBool ("error should mention recursion: " ++ err) ("recursive" `isInfixOf` err)
  Right mv -> assertFailure ("expected auto-derive of recursive ADT to fail, got: " ++ show mv)

-- Mutually recursive, directly or below a self-recursive host with a depth:
-- the direct-recursion check sees neither, and auto-derivation recursed
-- A -> B -> A forever (task mutually-recursive-adt-hangs-compiler). It refuses
-- now, naming the cycle; the timeout keeps a regression from hanging the suite.
mutualADTs :: [ADTDecl]
mutualADTs =
  [ ADTDecl "A" [("A0", []), ("A1", [("ab", TADT "B")])] Nothing
  , ADTDecl "B" [("B0", []), ("B1", [("ba", TADT "A")])] Nothing
  , ADTDecl "R" [("R0", []), ("R1", [("r", TADT "R"), ("a", TADT "A")])] (Just 2) ]

test_autoDeriveMutualADTRefuses :: TestTree
test_autoDeriveMutualADTRefuses = testCase "autoDeriveMutualADTRefuses" $ do
  let refusal ty = either Just (const Nothing) (autoDeriveMultiValue mutualADTs ty)
  forM_ [("A", "B"), ("B", "A"), ("R", "B")] $ \(host, partner) -> do
    r <- timeout 5000000 (evaluate (length (show (refusal (TADT host)))) >> return (refusal (TADT host)))
    case r of
      Nothing -> assertFailure ("auto-deriving " ++ host ++ " did not terminate")
      Just Nothing -> assertFailure ("expected auto-deriving " ++ host ++ " to refuse")
      Just (Just err) -> assertBool ("refusal should name the cycle: " ++ err)
                           (("mutually recursive with " ++ partner ++ " ") `isInfixOf` err)

-- Recursive WITH a declared depth: auto-derivation unrolls to that depth. At
-- depth 1 the self-referential FCons tail may only be FNil (the recursive
-- constructor is dropped at the leaf).
flistADT :: ADTDecl
flistADT = ADTDecl
  { dataName = "FList"
  , constructors = [ ("FCons", [("hd", TFloat), ("tl", TADT "FList")]), ("FNil", []) ]
  , adtDepth = Just 1 }

test_autoDeriveRecursiveADTWithDepth :: TestTree
test_autoDeriveRecursiveADTWithDepth = testCase "autoDeriveRecursiveADTWithDepth" $
  assertEqual "recursive ADT with `depth 1` unrolls one level (tail must be FNil)"
    (Right (MultiADT
      [ ("FCons", [MultiContinuous, MultiADT [("FNil", [])]])
      , ("FNil", []) ]))
    (autoDeriveMultiValue [flistADT] (TADT "FList"))

-- AutoNeural: makePartitionPlan resolves "Nothing" and "_" (MultiAuto) via auto-derivation,
-- and "Real" (MultiContinuous) directly to a Continuous plan.
test_makePartitionPlanNothingFloat :: TestTree
test_makePartitionPlanNothingFloat = testCase "makePartitionPlanNothingFloat" $
  assertEqual "Nothing for Float resolves to Continuous"
    Continuous (makePartitionPlan [] TFloat Nothing)

test_makePartitionPlanNothingTuple :: TestTree
test_makePartitionPlanNothingTuple = testCase "makePartitionPlanNothingTuple" $
  assertEqual "Nothing for (Bool, Float) resolves componentwise"
    (TuplePlan (Discretes TBool (MultiDiscretes [VBool True, VBool False])) Continuous)
    (makePartitionPlan [] (Tuple TBool TFloat) Nothing)

test_makePartitionPlanWildcardMatchesNothing :: TestTree
test_makePartitionPlanWildcardMatchesNothing = testCase "makePartitionPlanWildcardMatchesNothing" $
  assertEqual "explicit '_' placeholders resolve the same as Nothing"
    (makePartitionPlan [] (Tuple TBool TFloat) Nothing)
    (makePartitionPlan [] (Tuple TBool TFloat) (Just (MultiTuple MultiAuto MultiContinuous)))

test_makePartitionPlanMixedExplicitAuto :: TestTree
test_makePartitionPlanMixedExplicitAuto = testCase "makePartitionPlanMixedExplicitAuto" $
  assertEqual "an explicit Int enumeration alongside an auto-derived ('_') Float"
    (TuplePlan (Discretes TInt (MultiDiscretes [VInt 0, VInt 1, VInt 2])) Continuous)
    (makePartitionPlan [] (Tuple TInt TFloat) (Just (MultiTuple (MultiDiscretes [VInt 0, VInt 1, VInt 2]) MultiAuto)))

autoNeuralDerivationTests :: TestTree
autoNeuralDerivationTests = testGroup "autoNeuralDerivation"
  [ test_autoDeriveFloat
  , test_autoDeriveBool
  , test_autoDeriveIntFails
  , test_autoDeriveTuple
  , test_autoDeriveNonRecursiveADT
  , test_autoDeriveRecursiveADTFails
  , test_autoDeriveMutualADTRefuses
  , test_autoDeriveRecursiveADTWithDepth
  , test_makePartitionPlanNothingFloat
  , test_makePartitionPlanNothingTuple
  , test_makePartitionPlanWildcardMatchesNothing
  , test_makePartitionPlanMixedExplicitAuto
  , test_neuralAdtContinuousFieldDim
  , test_neuralAdtBranchCountUnscaled
  ]

-- The read-logits reader of a multi-constructor neural ADT selects a
-- constructor's (prob, dim, branches) by its constructor test. It used to
-- scale all three by the constructor's flag probability, so a continuous
-- field's dim 1 came back as the flag's 0.6 (task presult-dim-as-int).
test_neuralAdtContinuousFieldDim :: TestTree
test_neuralAdtContinuousFieldDim = testCase "a neural ADT's continuous field has dim 1, not its flag probability" $ do
  prog <- either (\e -> assertFailure ("parse: " ++ show e) >> error "unreachable") return $ tryParseProgram "<inline>" $ unlines
    [ "data Color = Red | Green"
    , "data Attrs = Nil | Obj color::Color, px::Float"
    , "neural readAttrs :: (Symbol -> Attrs) of {Nil | Obj {Red | Green} Real}"
    , "main s = readAttrs s" ]
  env <- either (\e -> assertFailure ("compile: " ++ show e) >> error "unreachable") return (compile defaultCompilerConfig prog)
  -- P(Nil) = 0.4, P(Obj) = 0.6; P(Red) = 0.75; px ~ Normal(0, 1).
  let logits = VTuple (VInt 2) (constructVList (map VFloat [0.4, 0.6, 0.75, 0.25, 0.0, 1.0]))
  case runProbC prog env [logits] (VADT "Obj" [VADT "Red" [], VFloat 0.5]) of
    Right (VProbDim p d) -> do
      assertEqual "Obj Red 0.5: a density" 1 d
      assertBool ("Obj Red 0.5: 0.6 * 0.75 * N(0.5), got " ++ show p)
        (abs (p - 0.6 * 0.75 * exp (-0.125) / sqrt (2 * pi)) < 1e-9)
    other -> assertFailure ("Obj Red 0.5: " ++ show other)
  case runProbC prog env [logits] (VADT "Nil" []) of
    Right (VProbDim p d) -> assertEqual "Nil: a mass" (0.4, 0) (p, d)
    other -> assertFailure ("Nil: " ++ show other)

-- The branch count, like the dim, is selected by the constructor test and
-- never scaled by the constructor's flag probability (task
-- autoneural-adt-branch-count-scaled-by-constructor-flag).  No leaf of a
-- neural read carries a branch itself, so the count is always 0 and the scaling
-- (flag * 0) was unobservable by value; the test pins the reader's shape
-- instead: the branch-count component must not read a logit slot.
test_neuralAdtBranchCountUnscaled :: TestTree
test_neuralAdtBranchCountUnscaled = testCase "a neural ADT's branch count is not scaled by a constructor flag" $ do
  prog <- either (\e -> assertFailure ("parse: " ++ show e) >> error "unreachable") return $ tryParseProgram "<inline>" $ unlines
    [ "data Color = Red | Green"
    , "data Attrs = Nil | Obj color::Color, px::Float"
    , "neural readAttrs :: (Symbol -> Attrs) of {Nil | Obj {Red | Green} Real}"
    , "main s = readAttrs s" ]
  let plan = makePartitionPlan (adts prog) (TADT "Attrs") Nothing
  case makeProb (adts prog) defaultCompilerConfig plan of
    IRLambda _ (IRLambda _ (IRLetIn _ _ (IRLetIn _ _
      (IRConstruct TgTuple [_, IRConstruct TgTuple [_, IRConstruct TgTuple [bc, _]]])))) ->
        assertBool ("branch count reads a logit slot: " ++ show bc) (not ("BListIndex" `isInfixOf` show bc))
    other -> assertFailure ("unexpected reader shape: " ++ show other)

-- A .tst dim is an Int (task presult-dim-as-int): written @0@ or, as the
-- older corpus does, @0.0@; a non-integral or negative dim is a typo the
-- parser refuses rather than rounds.
test_tstDimIsInt :: TestTree
test_tstDimIsInt = testCase "tstDimIsInt" $ do
  let dimOf src = case parseTestCasesFromString "dim.tst" src of
        Left err -> Left err
        Right (_, _, _, [ProbTestCase _ _ _ e _]) -> Right (expectationDim e)
        Right (_, _, _, tcs) -> Left ("expected one row, got " ++ show tcs)
  assertEqual "an integer dim" (Right 1) (dimOf "p(0.5)=(0.35, 1)\n")
  assertEqual "a float spelling of an integral dim" (Right 2) (dimOf "p(0.5)=(0.35, 2.0)\n")
  assertEqual "with an impossibility flag" (Right 0) (dimOf "p(0.5)=(0.35, 0, False)\n")
  let refused src = either (const True) (const False) (dimOf src)
  assertBool "a non-integral dim is refused" (refused "p(0.5)=(0.35, 0.5)\n")
  assertBool "a negative dim is refused" (refused "p(0.5)=(0.35, -1)\n")

-- .tst files name no backends (design ir-self-contained-test-suite, S6: the
-- interpreter checks every row, and the `backends:` header is a parse
-- error). They may carry an optional `slow` header that moves the file into
-- the opt-in Slow test group, standalone `dense` and `no-normalization`
-- lines, and an optional `expect-failure:` header (design
-- testcases-corpus-restructure) that marks the file as a known-issues pinned
-- repro.
test_tstBackendsHeader :: TestTree
test_tstBackendsHeader = testCase "tstBackendsHeader" $ do
  let parse = parseTestCasesFromString "header.tst"
  case parse "p(0.5)=(1.0, 1.0)\n" of
    Left err -> assertFailure err
    Right (bs, slow, ef, tcs) -> do
      assertEqual "every file routes to the default backends" defaultBackends bs
      assertEqual "no header defaults to not slow" False slow
      assertEqual "no header defaults to no expected failure" Nothing ef
      assertEqual "test case count without header" 1 (length tcs)
  forM_ ["backends: interpreter\np(0.5)=(1.0, 1.0)\n", "slow\nbackends: python\np(0.5)=(1.0, 1.0)\n"] $ \src ->
    case parse src of
      Left err -> assertBool ("the retired header's message says why: " ++ err) ("the `backends:` header is gone" `isInfixOf` err)
      Right (bs, _, _, _) -> assertFailure ("a backends: line still parses, as " ++ show bs)
  case parse "slow\np(0.5)=(1.0, 1.0)\n" of
    Left err -> assertFailure err
    Right (bs, slow, _, _) -> do
      assertEqual "slow header alone still routes to the default backends" defaultBackends bs
      assertEqual "slow header is recognized" True slow
  -- `dense` and `no-normalization` are standalone lines, in any order with
  -- the others.
  case parseTstFileFromString "header.tst" "slow\ndense\np(0.5)=(1.0, 1.0)\n" of
    Left err -> assertFailure err
    Right t -> do
      assertEqual "standalone dense joins the default" (defaultBackends ++ [Dense]) (tstBackends t)
      assertEqual "slow among standalone tokens" True (tstSlow t)
      assertEqual "no no-normalization line" False (tstNoNormalization t)
      assertEqual "rows after the standalone tokens" 1 (length (tstCases t))
  case parseTstFileFromString "header.tst" "no-normalization\ndense\np(0.5)=(1.0, 1.0)\n" of
    Left err -> assertFailure err
    Right t -> do
      assertEqual "dense after no-normalization" (defaultBackends ++ [Dense]) (tstBackends t)
      assertEqual "no-normalization is recognized" True (tstNoNormalization t)
  case parseTstFileFromString "header.tst" "densex\np(0.5)=(1.0, 1.0)\n" of
    Left _ -> return ()
    Right t -> assertFailure ("a word merely starting with a token is not that token: " ++ show (tstBackends t))
  -- Batched admission is universal (docs-repo task batched-admission-universal):
  -- the standalone `batched` declaration is gone, and a file still carrying it
  -- does not parse.
  case parseTstFileFromString "header.tst" "batched\np(0.5)=(1.0, 1.0)\n" of
    Left _ -> return ()
    Right t -> assertFailure ("a standalone batched line is no header any more: " ++ show (tstBackends t))

-- The four `expect-failure:` shapes (design testcases-corpus-restructure),
-- order-independent with `slow`.
test_tstExpectFailureHeader :: TestTree
test_tstExpectFailureHeader = testCase "tstExpectFailureHeader" $ do
  let parse = parseTestCasesFromString "header.tst"
  case parse "expect-failure: crash\n" of
    Left err -> assertFailure err
    Right (_, _, ef, tcs) -> do
      assertEqual "crash shape" (Just ExpectCrash) ef
      assertEqual "a known-issue file need not carry any p()/cdf() rows" 0 (length tcs)
  case parse "expect-failure: diagnostic \"set-valued witness construction failed\"\n" of
    Left err -> assertFailure err
    Right (_, _, ef, _) ->
      assertEqual "diagnostic shape carries its substring"
        (Just (ExpectDiagnostic "set-valued witness construction failed")) ef
  case parse "expect-failure: no-code probability integrate\n" of
    Left err -> assertFailure err
    Right (_, _, ef, _) ->
      assertEqual "no-code shape names its variants" (Just (ExpectNoCode [ProbabilityCode, IntegrateCode])) ef
  case parse "expect-failure: no-code\n" of
    Left _ -> return ()
    Right (_, _, ef, _) -> assertFailure ("a no-code pin must name a variant, but parsed as " ++ show ef)
  case parse "expect-failure: wrong-result\np(0.5)=(1.0, 1.0)\n" of
    Left err -> assertFailure err
    Right (_, _, ef, tcs) -> do
      assertEqual "wrong-result shape" (Just ExpectWrongResult) ef
      assertEqual "wrong-result rows parse as ordinary test cases" 1 (length tcs)
  case parse "slow\nexpect-failure: crash\n" of
    Left err -> assertFailure err
    Right (_, slow, ef, _) -> do
      assertEqual "slow-then-expect-failure: slow" True slow
      assertEqual "slow-then-expect-failure is recognized" (Just ExpectCrash) ef
  case parse "expect-failure: crash\nslow\n" of
    Left err -> assertFailure err
    Right (_, slow, ef, _) -> do
      assertEqual "expect-failure-then-slow: slow" True slow
      assertEqual "expect-failure-then-slow is recognized" (Just ExpectCrash) ef

return []

-- ---------------------------------------------------------------------------
-- ForwardChaining invertibility certificate (modality-split-forwardchaining)
-- ---------------------------------------------------------------------------

-- | Parse + the pre-inference annotation stages + type inference that the FC
-- certificate depends on (progToFCData reads rType, so types must be present).
prepTypedFC :: String -> (Program, FCData)
prepTypedFC src =
  let p0    = annotateProg (annotateEnumsProg (parse src))
      -- addTypeInfo returns its own (knownAnchors-seeded) certificate since
      -- witnessed-inference milestone 2; these tests keep building the
      -- anchor-free one so the certificate queries are pinned in isolation.
      typed = either (\e -> error ("type inference failed: " ++ show e)) fst (addTypeInfo p0)
  in (typed, progToFCData Set.empty typed)
  where
    parse s = either (\e -> error ("parse failed: " ++ show e)) id (tryParseProgram "test" s)

universeE :: Expr -> [Expr]
universeE e = e : concatMap universeE (getSubExprs e)

allNodes :: Program -> [Expr]
allNodes prog = concatMap (universeE . snd) (functions prog)

-- The chain name of the function on the left of the first Apply — exactly the
-- handle 'IRCompiler' passes to the certificate / 'toInvExpr'.
applyLeftCN :: Program -> ChainName
applyLeftCN prog = head [ chainName (getTypeInfo l) | Expr _ (Apply l _) <- allNodes prog ]

constNodeCN :: Program -> ChainName
constNodeCN prog = head [ chainName (getTypeInfo c) | c@(Expr _ (Constant _)) <- allNodes prog ]

forwardChainingCertTests :: TestTree
forwardChainingCertTests = testGroup "ForwardChaining certificate"
  [ testCase "invertible probabilistic-bound lambda is witnessed" $
      let (prog, fc) = prepTypedFC "main=(\\x -> x + 5.0)(Uniform)"
      in assertBool "\\x -> x + 5.0 should invert in x"
           (isInvertibleLambda fc (adts prog) (applyLeftCN prog))
  , testCase "many-to-one comparison body is not witnessed" $
      -- `x > 0.5` is many-to-one onto {T,F}; no inversion path exists, so the
      -- certificate must report False (this is the program that otherwise
      -- crashes codegen in toInvExpr's mergeExpr).
      let (prog, fc) = prepTypedFC "main=(\\x -> x > 0.5)(Uniform)"
      in assertBool "\\x -> x > 0.5 must not invert in x"
           (not (isInvertibleLambda fc (adts prog) (applyLeftCN prog)))
  , testCase "a non-lambda chain name is not invertible" $
      let (prog, fc) = prepTypedFC "main=(\\x -> x + 5.0)(Uniform)"
      in assertBool "a Constant node is not an invertible lambda"
           (not (isInvertibleLambda fc (adts prog) (constNodeCN prog)))
  ]

-- The lambda that binds @v@ — a let binding's handle (the parser rewrites
-- @let v = e in b@ to @Apply (Lambda v b) e@).
letLambdaCN :: String -> Program -> ChainName
letLambdaCN v prog =
  head [ chainName (getTypeInfo l) | l@(Expr _ (Lambda n _)) <- allNodes prog, n == v ]

declRootCN :: String -> Program -> ChainName
declRootCN fname prog = case lookup fname (functions prog) of
  Just e  -> chainName (getTypeInfo e)
  Nothing -> error ("no function " ++ fname)

-- | Witnessed-binding query (design modality-witnessed-inference, milestone 1).
-- Same FC machinery as the certificate above, but the chaining is seeded at the
-- DECLARATION'S observed result rather than the binding's own body. Pins the
-- design's discriminating programs; the modality engine consumes this verdict in
-- milestone 2. The residual-latent boundary (two fresh draws in one observed
-- slot) is deliberately NOT this query's concern — the marginalize floor
-- self-enforces it, so those cases assert only on the bound variable itself.
witnessedBindingTests :: TestTree
witnessedBindingTests = testGroup "ForwardChaining witnessed-binding query"
  [ testCase "additive witness: x is recovered from the observed tuple" $
      let (prog, fc) = prepTypedFC
            "main = draw x = Uniform in draw y = x + Uniform in (x, y)"
      in assertBool "x should be witnessed via fst"
           (isWitnessedLambda fc (adts prog) (declRootCN "main" prog) (letLambdaCN "x" prog))
  , testCase "multiplicative witness: x is recovered from the observed tuple" $
      let (prog, fc) = prepTypedFC
            "main = draw x = Uniform in draw y = x * Uniform in (x, y)"
      in assertBool "x should be witnessed via fst"
           (isWitnessedLambda fc (adts prog) (declRootCN "main" prog) (letLambdaCN "x" prog))
  , testCase "y-only: x is NOT witnessed (genuine convolution)" $
      -- The load-bearing discriminator (investigation
      -- fc-recovers-capability-marginalize-floors): observing only y = x + u2
      -- gives one equation for two fresh draws, so x must not be witnessed.
      let (prog, fc) = prepTypedFC
            "main = draw x = Uniform in draw y = x + Uniform in y"
      in assertBool "x must not be witnessed from y alone"
           (not (isWitnessedLambda fc (adts prog) (declRootCN "main" prog) (letLambdaCN "x" prog)))
  , testCase "y-only: the y-binding itself IS witnessed (why x is the discriminator)" $
      -- y equals the observation, so the y-binding is trivially recoverable in
      -- both programs — consulting it cannot separate the witness from the
      -- convolution. Pins why milestone 2 must key on the x-binding's verdict.
      let (prog, fc) = prepTypedFC
            "main = draw x = Uniform in draw y = x + Uniform in y"
      in assertBool "y is the observed value itself"
           (isWitnessedLambda fc (adts prog) (declRootCN "main" prog) (letLambdaCN "y" prog))
  , testCase "two residual latents: x itself is still witnessed (floor guards the rest)" $
      -- x is observed directly via fst, so THIS query answers True; keeping the
      -- program at Bottom is the marginalize floor's job (u2 + u3 in one slot),
      -- pinned in TestModalityInfer's permanent guards.
      let (prog, fc) = prepTypedFC
            "main = draw x = Uniform in (x, x + Uniform + Uniform)"
      in assertBool "x is observed directly"
           (isWitnessedLambda fc (adts prog) (declRootCN "main" prog) (letLambdaCN "x" prog))
  , testCase "let-chain: the observation reaches x through chained equivalences" $
      -- Confirms the per-let verdict suffices for the let-chains-feeding-output
      -- shape (milestone 1's open question): the observed tuple chains through
      -- z and y back to x.
      let (prog, fc) = prepTypedFC
            "main = draw x = Uniform in draw y = x + Uniform in draw z = 2.0 * y in (x, z)"
      in assertBool "x should be witnessed through the chain"
           (isWitnessedLambda fc (adts prog) (declRootCN "main" prog) (letLambdaCN "x" prog))
  , testCase "let under a many-to-one context: witnessed says False where the certificate says True" $
      -- The seeding difference that makes this query honest: the let's body
      -- (x + 1.0) would recover x if it were observed, but the enclosing (> 0.5)
      -- is many-to-one, so the declaration's observation witnesses nothing.
      let (prog, fc) = prepTypedFC
            "main = (draw x = Uniform in x + 1.0) > 0.5"
          lamCN = letLambdaCN "x" prog
      in do assertBool "own-body certificate claims invertibility"
              (isInvertibleLambda fc (adts prog) lamCN)
            assertBool "observation-seeded query must not"
              (not (isWitnessedLambda fc (adts prog) (declRootCN "main" prog) lamCN))
  ]

-- | Engine applicability as data (task engine-applicability-as-data,
-- law-carrying-modality M5): each probabilistic-application engine's
-- predicate returns its certificate, which the modality engine's let rule
-- records on the binding's applied lambda ('JBinding', in dispatch order) and
-- IRCompiler's dispatch reads. One positive and one negative shape per
-- predicate, the set-witness ones including the nested-let shapes of
-- set-witness-nested-let-classifier at their landed verdict; then the floor
-- a binding no engine applies to gets, and the plan closed form of the
-- comparison rule.
engineApplicabilityTests :: TestTree
engineApplicabilityTests = testGroup "Engine applicability (law-carrying-modality M5)"
  [ testCase "enumeration: a conditional body over an enumerable draw" $
      assertHas "enumeration" (engines "c" "main = draw c = (if Uniform < 0.5 then 1 else 2) in if c == 1 then 0.3 else 0.7")
  , testCase "enumeration: not over a body that is not conditional" $
      assertHasNot "enumeration" (engines "c" "main = draw c = (if Uniform < 0.5 then 1 else 2) in c + 1")
  , testCase "plan: a neural read's structured output" $
      assertHas "plan readPair" (engines "p" (readPairDecl ++ "main s = draw p = readPair s in fst p < snd p"))
  , testCase "plan: not a tuple of primitives" $
      assertHasNot "plan readPair" (engines "p" "main = draw p = (Normal, Normal) in fst p < snd p")
  , testCase "point inversion: an invertible body" $
      assertHas "point inversion (witnessed)" (engines "x" "main = draw x = Uniform in x + 1.0")
  , testCase "point inversion: not through a comparison" $
      assertBool "point inversion claimed" (not (any ("point inversion" `isPrefixOf`)
        (engines "x" "main = draw x = Uniform in if x > 0.5 then 1.0 else 0.0")))
  , testCase "affine: every use flows into one affine consumer" $
      assertHas "affine marginalisation" (engines "x" "main = draw x = Normal in x + Normal")
  , testCase "affine: not into two consumers" $
      assertHasNot "affine marginalisation" (engines "x" "main = draw x = Normal in (x + Normal, x + Normal)")
  , testCase "set-valued witnesses: a comparison against a deterministic bound" $
      assertHas "set-valued witnesses" (engines "x" "main = draw x = Normal in if x > 0.5 then 1.0 else 0.0")
  , testCase "set-valued witnesses: not through sqrt, outside the monotone table" $
      assertHasNot "set-valued witnesses" (engines "x" "main = draw x = Normal in if sqrt x > 0.5 then 1.0 else 0.0")
  , testCase "set-valued witnesses: a nested let reading x only in its right-hand side is inverted through" $
      case [ w | CertWorlds w <- certsOf "x" "main = draw x = Normal in draw y = x + 1.0 in if y > 0.0 then 1.0 else 0.0" ] of
        [WSThrough _ (Just WSTransport)] -> return ()
        ws -> assertFailure ("expected the inversion through y, got " ++ show ws)
  , testCase "set-valued witnesses: not with x in the nested let's body too" $
      assertHasNot "set-valued witnesses" (engines "x" "main = draw x = Normal in draw y = x + 1.0 in if y > x then 1.0 else 0.0")
  , testCase "set-valued witnesses: not with fresh randomness in the nested right-hand side (the affine collapse takes it)" $ do
      let es = engines "x" "main = draw x = Normal in draw y = x + Normal in if y > 0.0 then 1.0 else 0.0"
      assertHasNot "set-valued witnesses" es
      assertHas "affine marginalisation" es
  -- The value of a binding whose body compares its parameter is transported
  -- at an interval, so a value with only a point inverse is declined (task
  -- admitted-binding-refused-by-engine-construction): the IR construction
  -- refused it after the predicate had certified it.
  , testCase "set-valued witnesses: through fromRightPartial when the inner body pins the parameter" $
      assertHas "set-valued witnesses" (engines "m"
        "main = draw m = observe Normal (\\u -> u > 0.0) in case m of { Right v -> (draw w = v in right w); Left _ -> left () }")
  , testCase "set-valued witnesses: not through fromRightPartial when the inner body compares the parameter" $ do
      let src = "main = draw m = observe Normal (\\u -> u > 0.0) in case m of { Right v -> observe v (\\w -> w < 1.0); Left _ -> left () }"
      assertEqual "certificates" [] (engines "m" src)
      assertEqual "main" Bottom (mainPTypeOf src)
  , testCase "no engine: the binding is sample-only, and the function Bottom" $ do
      let src = "main = draw x = Normal in if sqrt x > 0.5 then x else 0.0 - x"
      assertEqual "certificates" [] (engines "x" src)
      assertEqual "main" Bottom (mainPTypeOf src)
  , testCase "in place: a binding read once, not under a function value" $ do
      let src = "main = draw x = Normal in if sqrt x > 0.5 then 1.0 else 0.0"
      assertEqual "certificates" ["in place"] (engines "x" src)
      assertHasNot "in place" (engines "x" "main = draw x = Normal in sqrt x > sqrt x")
  , testCase "in place: through a nested let, which runs once, unless a binder captures" $ do
      -- task comparison-of-two-witnessed-latents-finite-slot-mask-refused
      assertHas "in place" (engines "x" "main = draw x = Normal in (\\y -> sqrt x + y) 1.0 > 0.5")
      assertHas "in place" (engines "x" "main = draw x = Uniform in draw q = Uniform in (q, x < q)")
      -- the binding of x rebinds a name its argument reads, so the
      -- argument cannot be read by name at the read
      assertHasNot "in place" (engines "x" "main = draw a = Normal in draw x = a + Normal in (\\a -> sqrt x + a) 1.0 > 0.5")
  , testCase "in place: not for a read inside a lambda, which may run any number of times" $ do
      let src = "main = draw x = Normal in (\\f -> f 1.0 + f 2.0) (\\y -> sqrt x + y) > 0.5"
      assertHasNot "in place" (engines "x" src)
  , testCase "in place: the set-witness walk enters an inner binding read once" $ do
      let src = "main = draw x = Normal in draw z = 0.5 in x < z"
      assertHas "set-valued witnesses" (engines "x" src)
  , testCase "a deterministic binding needs no engine and records none" $
      assertEqual "" Nothing (map engineName <$> bindingJust "x" "main = draw x = 1.0 in x + Normal")
  , testCase "compare: two operands projecting from a plan read have the plan closed form" $
      assertEqual "" Integrate (mainPTypeOf (readPairDecl ++ "main s = draw p = readPair s in fst p < snd p"))
  , testCase "compare: a plan operand against a fresh Gaussian has none" $
      assertEqual "" Bottom (mainPTypeOf ("neural readObj :: (Symbol -> (Bool, Float))\n"
        ++ "main sym = draw o = readObj sym in if (snd o) > (2.0 + (Normal * 0.5)) then 1 else 0"))
  ]
  where
    readPairDecl = "neural readPair :: (Symbol -> (Float, Float))\n"
    typed src = case tryParseProgram "test" src of
      Left e -> error ("parse failed: " ++ show e)
      Right p -> case addRTypeInfo p of
        Left e -> error ("rtype failed: " ++ show e)
        Right rt -> either (\e -> error ("typing failed: " ++ show e)) id
                      (addModalityLaws (annotateProg (annotateEnumsProg rt)))
    bindingJust v src = let (prog, _, laws) = typed src
                        in case Map.lookup (letLambdaCN v prog) laws of
                             Just (Law _ (JBinding cs)) -> Just cs
                             _ -> Nothing
    certsOf v src = fromMaybe (error ("no engine certificate on the binding of " ++ v)) (bindingJust v src)
    engines v src = map engineName (certsOf v src)
    mainPTypeOf src = let (prog, _, _) = typed src in pType (getTypeInfo (fromMaybe (error "no main") (lookup "main" (functions prog))))
    assertHas e es = assertBool (show e ++ " not among " ++ show es) (e `elem` es)
    assertHasNot e es = assertBool (show e ++ " among " ++ show es) (e `notElem` es)

-- | Runtime ANY-refusal guard (design modality-witnessed-inference, §ANY —
-- the milestone-3 remainder). ANY in the slot that witnesses a let binding
-- means the binding is unobserved. When it is a sink (single occurrence, no
-- downstream randomness) the marginal is free — pinned in the letWitnessed*
-- .tst cases. Otherwise the marginal is a convolution the engine cannot
-- compute, and the compiled probability code must refuse with a diagnostic —
-- never crash on VAny arithmetic, never return a silent 1.0.
--
-- Since task per-mask-variants-by-pruning these shapes are first met by the
-- per-mask dispatcher, which hands a masked query to the variant compiled from
-- the masked program, or refuses it naming the mask. The let-fold guard is
-- then the fallback for a function with no variants: one over the
-- @--marginalSlots@ budget, a non-constructor root, a list tail. The first
-- group pins that fallback, on the same programs, at budget 0 (no function has
-- variants); the second pins what the dispatcher does with them by default.
anyRefusalTests :: TestTree
anyRefusalTests = testGroup "witnessed-inference ANY refusal"
  [ testGroup "the let-fold fallback (no variants: --marginalSlots 0)"
    [ testCase "ANY in the witnessing slot of the additive witness refuses, naming x" $
        expectMarginalRefusal noVariants
          "main = draw x = Uniform in draw y = x + Uniform in (x, y)"
          (VTuple VAny (VFloat 1.0)) "x"
    , testCase "ANY in the witnessing slot of the multiplicative witness refuses, naming x" $
        expectMarginalRefusal noVariants
          "main = draw x = Uniform in draw y = x * Uniform in (x, y)"
          (VTuple VAny (VFloat 0.25)) "x"
    , testCase "mid-chain ANY with an observed dependent slot refuses, naming y" $
        -- z = y + u3 is observed, so recovering u3 needs y's value: a genuine
        -- convolution. The guard must fire at the y-binding, not crash at the
        -- z-binding's inverse arithmetic.
        expectMarginalRefusal noVariants
          "main = draw x = Uniform in draw y = x + Uniform in draw z = y + Uniform in (x, (y, z))"
          (VTuple (VFloat 0.5) (VTuple VAny (VFloat 1.5))) "y"
    -- The four below are the cases where the wildcard is not the recovered
    -- witness itself but an OPERAND the inverse chain reads on its way to one.
    -- Testing "is the witness ANY" evaluates that chain, so each of these used to
    -- die in the interpreter's arithmetic or deconstruction with a raw type error
    -- (`Minus ... (VAny, VFloat 3.0)`, `Fst is not a tuple: VAny`) instead of the
    -- refusal -- task fc-inverse-refuses-on-any-input. 'readsAnyChain' is what
    -- makes them reach it.
    , testCase "ANY read by an over-determined slot's inverse arithmetic refuses, naming y" $
        -- Both inner slots recover y (and hence x); the merged path takes the
        -- first, whose Minus reads the wildcard slot.
        expectMarginalRefusal noVariants
          "main = draw x = Uniform in draw y = Uniform in (x, (x+y+3.0, x+y+2.0))"
          (VTuple (VFloat 0.3) (VTuple VAny (VFloat 2.7))) "y"
    , testCase "ANY in the summed slot refuses, naming x" $
        expectMarginalRefusal noVariants
          "main = draw x = Uniform in draw y = Uniform in (x+y, (x, y))"
          (VTuple VAny (VTuple (VFloat 0.4) (VFloat 0.5))) "x"
    , testCase "ANY over a shifted let's single-use binding is the marginal, not a refusal" $
        -- Refused (naming x) until fuzz-admission-oracle-bugs: x's one use is
        -- z's, and z's one use sits in the wildcard slot, so neither is
        -- constrained; the answer is the Uniform's density at 0.5 (dim 1). The
        -- wildcard witness of a single-use binding is answered by the body with
        -- the binding left random.
        expectMarginalAnswer noVariants
          "main = draw x = Uniform in draw z = x + 1.0 in (z, Uniform)"
          (VTuple VAny (VFloat 0.5)) 1.0 1
    , testCase "ANY reached through an Either arm's deconstruction refuses, naming x" $
        -- Here the wildcard is read by `fst`, not by arithmetic: fromLeft of
        -- `Left ANY` is ANY, and the tuple deconstruction that follows has no
        -- tuple to take apart.
        expectMarginalRefusal noVariants
          "main = draw x = Uniform in left (x, x + Uniform)"
          (VEither (Left VAny)) "x"
    , testCase "ANY in a slot reached through an alias refuses, naming x" $
        -- One syntactic occurrence of x, but through the alias y it reaches both
        -- slots. Re-inference (task reinfer-body-under-recovered-bindings) types
        -- y Deterministic once x is recovered, so the body has no random source
        -- left; the sink test must count x's uses through the binder, or the
        -- ANY-valued witness flows into `y + 1.0` (`Plus ... (VAny, VFloat 1.0)`).
        expectMarginalRefusal noVariants
          "main = draw x = Uniform in draw y = x in (y, y + 1.0)"
          (VTuple VAny (VFloat 1.5)) "x"
    , testCase "ANY in one field of a tuple read through an alias in a helper refuses, naming h" $
        -- A call at the root has no variants at any budget. Used to answer 1.0
        -- at dim 0, the Normal's density dropped (task
        -- alias-inside-whole-tuple-helper-marginal-drops-density).
        expectMarginalRefusal defaultCompilerConfig
          "h q = draw r = q in (fst r, snd r)\nmain = draw e = (Normal, Uniform) in h e"
          (VTuple (VFloat 0.3) VAny) "h"
    -- A helper's parameter integrates out to 1 where it is handed on to the
    -- unobserved slot alone (data-structures/helperParamBesideFreshDraw). In
    -- these another slot depends on it: the marginal is a convolution.
    , testCase "ANY in the slot of a helper's parameter that a sum reads too refuses, naming g" $
        expectMarginalRefusal defaultCompilerConfig
          "g x = (x, x + Uniform)\nmain = g Uniform"
          (VTuple VAny (VFloat 1.5)) "g"
    , testCase "ANY in the slot of a helper's parameter that a condition reads too refuses, naming g" $
        expectMarginalRefusal defaultCompilerConfig
          "g x = (x, if x < 0.5 then Uniform else 2.0)\nmain = g Uniform"
          (VTuple VAny (VFloat 0.3)) "g"
    ]
  -- The result of a call that is not made for an unobserved argument was
  -- flagged impossible, and whatever dropped impossible terms dropped the
  -- refusal with it: 0, at -O2 only (task
  -- cdf-of-call-with-trailing-argument-drops-other-slots).
  , testGroup "a CDF refusal survives what is around the call, at every level"
    [ testCase (src ++ " at -O" ++ show level) $ do
        msg <- expectRefusalBy runInteg defaultCompilerConfig { optimizerLevel = level } src sample
        assertBool ("expected the marginal-refusal diagnostic, got: " ++ msg) ("cannot compute marginal" `isInfixOf` msg)
    | (src, sample) <-
        let g args = "g " ++ args ++ " = ((x, y + 1.0), (a, Uniform < 0.4))\n"
            y = "draw y = (if Uniform < 0.4 then 2.0 else 3.0) in "
            atG = VTuple (VTuple VAny VAny) (VTuple (VFloat 2.0) (VBool True))
        in [ (g "x y a" ++ "main = draw b = Uniform in " ++ y ++ "g 1.0 b y", atG)
           , (g "x a y" ++ "main = draw b = Uniform in " ++ y ++ "g 1.0 y b", atG)
           , (g "x y a" ++ "main = " ++ y ++ "if Uniform < 0.5 then g 1.0 Uniform y else g 1.0 Normal y", atG)
           , (g "x y a" ++ "main = " ++ y ++ "(g 1.0 Uniform y, Uniform)", VTuple atG (VFloat 0.5))
           , ( "f y x = ((y * x, Uniform < 0.4), 1.0)\nmain = draw a = Normal in draw k = (if Uniform < 0.7 then 0 else 2) in f a (-2.0)"
             , VTuple (VTuple VAny (VBool False)) (VFloat 1.0)) ]
    , level <- [0, 2] ]
  -- A value read through a zero factor and in another place: the points on the
  -- support were reported impossible (task
  -- zero-coefficient-of-a-draw-makes-support-points-impossible).
  , testGroup "a zero factor that leaves a needed value undetermined is an error, at every level"
    [ testCase (src ++ " at -O" ++ show level) $ do
        msg <- expectRefusalBy runProb defaultCompilerConfig { optimizerLevel = level } src sample
        assertBool ("expected the zero-factor refusal, got: " ++ msg) ("product with a factor that is 0" `isInfixOf` msg)
    | (src, sample) <-
        [ ( "f a x1 x2 x3 = draw u1 = x1 + x2 + x3 in draw u2 = x2 + x3 in (u2 + a*x3, (u1, a*u1 + u2))\n"
            ++ "main = draw x1 = Normal in draw x2 = Normal in draw x3 = Normal in f 0.0 x1 x2 x3"
          , VTuple (VFloat 0.4) (VTuple (VFloat 0.8) (VFloat 0.4)) )
        , ( "main = draw k = (if Uniform < 0.4 then 2.0 else 3.0) in draw x = Uniform in draw y = Uniform in (k, (0.0 * y, x + y))"
          , VTuple (VFloat 2.0) (VTuple (VFloat 0.0) (VFloat 0.4)) )
        , ( "main = draw p = (Normal, Normal) in (fst p, fst p + 0.0 * snd p)"
          , VTuple (VFloat 0.4) (VFloat 0.4) ) ]
    , level <- [0, 2] ]
  , testGroup "the per-mask dispatcher (default budget)"
    [ testCase "W (ANY, 1.0): a convolution, refused naming the mask and the viable masks" $
        expectMaskRefusal
          "main = draw x = Uniform in draw y = x + Uniform in (x, y)"
          (VTuple VAny (VFloat 1.0)) "(ANY, _)" ["(_, _)", "(_, ANY)", "(ANY, ANY)"]
    , testCase "W's multiplicative twin (ANY, 0.25): refused naming the mask" $
        expectMaskRefusal
          "main = draw x = Uniform in draw y = x * Uniform in (x, y)"
          (VTuple VAny (VFloat 0.25)) "(ANY, _)" ["(_, _)", "(_, ANY)", "(ANY, ANY)"]
    , testCase "C (0.5, (ANY, 1.5)): a convolution, refused naming the mask" $
        expectMaskRefusal
          "main = draw x = Uniform in draw y = x + Uniform in draw z = y + Uniform in (x, (y, z))"
          (VTuple (VFloat 0.5) (VTuple VAny (VFloat 1.5))) "(_, ANY, _)" ["(_, _, _)", "(_, _, ANY)", "(_, ANY, ANY)", "(ANY, ANY, ANY)"]
    , testCase "O (ANY, (3.7, 2.7)): x+y is a convolution, refused naming the mask" $
        expectMaskRefusal
          "main = draw x = Uniform in draw y = Uniform in (x, (x+y+3.0, x+y+2.0))"
          (VTuple VAny (VTuple (VFloat 3.7) (VFloat 2.7))) "(ANY, _, _)" ["(_, _, _)", "(_, ANY, _)", "(_, _, ANY)", "(_, ANY, ANY)", "(ANY, ANY, ANY)"]
    , testCase "O (0.3, (ANY, 2.7)): y is re-witnessed from the last slot" $
        expectMarginalAnswer defaultCompilerConfig
          "main = draw x = Uniform in draw y = Uniform in (x, (x+y+3.0, x+y+2.0))"
          (VTuple (VFloat 0.3) (VTuple VAny (VFloat 2.7))) 1.0 2
    , testCase "N (ANY, (0.4, 0.5)): both latents witnessed by the remaining slots" $
        expectMarginalAnswer defaultCompilerConfig
          "main = draw x = Uniform in draw y = Uniform in (x+y, (x, y))"
          (VTuple VAny (VTuple (VFloat 0.4) (VFloat 0.5))) 1.0 2
    , testCase "S Left ANY: the payload's latents integrate out" $
        expectMarginalAnswer defaultCompilerConfig
          "main = draw x = Uniform in left (x, x + Uniform)"
          (VEither (Left VAny)) 1.0 0
    , testCase "the alias (ANY, 1.5): x is re-witnessed through y + 1.0" $
        expectMarginalAnswer defaultCompilerConfig
          "main = draw x = Uniform in draw y = x in (y, y + 1.0)"
          (VTuple VAny (VFloat 1.5)) 1.0 1
    ]
  ]
  where
    noVariants = defaultCompilerConfig { marginalSlots = 0 }

expectMarginalRefusal :: CompilerConfig -> String -> IRValue -> String -> IO ()
expectMarginalRefusal conf src sample varName = do
  msg <- expectRuntimeRefusal conf src sample
  assertBool ("expected the marginal-refusal diagnostic, got: " ++ msg)
    ("cannot compute marginal" `isInfixOf` msg)
  assertBool ("diagnostic should name the binding '" ++ varName ++ "', got: " ++ msg)
    (("'" ++ varName ++ "'") `isInfixOf` msg)

-- | The dispatcher's refusal: names the function, the query's mask, and every
-- mask the function does answer.
expectMaskRefusal :: String -> IRValue -> String -> [String] -> IO ()
expectMaskRefusal src sample mask viable = do
  msg <- expectRuntimeRefusal defaultCompilerConfig src sample
  assertBool ("expected the marginal-refusal diagnostic, got: " ++ msg)
    ("cannot compute marginal of 'main'" `isInfixOf` msg)
  assertBool ("diagnostic should name the mask " ++ mask ++ ", got: " ++ msg)
    (("at query mask " ++ mask ++ ":") `isInfixOf` msg)
  let answered = drop 1 (dropWhile (/= ':') (snd (breakOn "answers are" msg)))
  assertEqual "the viable masks named" (intercalate ", " viable ++ ".") (dropWhile (== ' ') answered)
  where
    breakOn pat str = case [ i | i <- [0 .. length str - length pat], pat `isPrefixOf` drop i str ] of
      (i : _) -> splitAt i str
      []      -> (str, "")

expectRuntimeRefusal :: CompilerConfig -> String -> IRValue -> IO String
expectRuntimeRefusal = expectRefusalBy runProb

expectRefusalBy :: (CompilerConfig -> Program -> [IRValue] -> IRValue -> Either CompilerError IRValue) -> CompilerConfig -> String -> IRValue -> IO String
expectRefusalBy run conf src sample = do
  let prog = either (\e -> error ("parse failed: " ++ show e)) id (tryParseProgram "test" src)
  r <- try (case run conf prog [] sample of
              Left cerr -> return (Left cerr)
              Right v   -> evaluate (length (show v)) >> return (Right v))
  case r of
    Left (ErrorCall msg) -> return msg
    Right (Left cerr) -> assertFailure ("expected runtime refusal, got compile error: " ++ show cerr)
    Right (Right v) -> assertFailure ("expected runtime refusal, got value: " ++ show v)

expectMarginalAnswer :: CompilerConfig -> String -> IRValue -> Double -> Int -> IO ()
expectMarginalAnswer conf src sample p0 d0 =
  case runProb conf (either (\e -> error ("parse failed: " ++ show e)) id (tryParseProgram "test" src)) [] sample of
    Right (VProbDim p d) -> do
      assertBool ("probability " ++ show p ++ ", expected " ++ show p0) (abs (p - p0) < 1e-9)
      assertEqual "dim" d0 d
    other -> assertFailure ("expected the marginal, got " ++ show other)

-- | Enum annotation must not offer enumeration for a MultiValue containing a
-- continuous (Real) leaf: enumerating it would walk only the discrete residue
-- (e.g. just the Left values of ([0,1] | Real)) and silently drop the
-- continuous probability mass. Since task
-- of-annotation-and-auto-derived-enumeration-divergence the read is still
-- tagged with the whole annotation -- a written clause is never discarded --
-- but a tag with a continuous leaf is a value shape, which nothing enumerates
-- (the 'enumerable' test below is IRCompiler's own 'isEnumerable'). An
-- accessor reaching a wholly discrete slot of it is enumerable as usual.
enumTagsOf :: String -> [MultiValue]
enumTagsOf src =
  let prog = either (\e -> error ("parse failed: " ++ show e)) id (tryParseProgram "test" src)
  in [mv | e <- allNodes (annotateEnumsProg prog), DiscreteValues mv <- tags (getTypeInfo e)]

-- | A node's tags, split into those with a continuous leaf and those
-- IRCompiler would enumerate.
enumerableSplit :: [MultiValue] -> ([MultiValue], [MultiValue])
enumerableSplit mvs = (filter multiValueContainsContinuous mvs, filter (not . multiValueContainsContinuous) mvs)

enumContinuousRefusalTests :: TestTree
enumContinuousRefusalTests = testGroup "enum annotation refuses continuous leaves"
  [ testCase "mixed Either ([0,1] | Real) is tagged whole, and not enumerable" $
      assertEqual "expected the whole annotation, nothing enumerable"
        ([MultiEither (MultiDiscretes [VInt 0, VInt 1]) MultiContinuous], [])
        (enumerableSplit (enumTagsOf "neural f :: (Symbol -> Either Int Float) of ([0, 1] | Real)\nmain sym = f sym\n"))
  , testCase "pure Real is tagged whole, and not enumerable" $
      assertEqual "expected the whole annotation, nothing enumerable" ([MultiContinuous], [])
        (enumerableSplit (enumTagsOf "neural f :: (Symbol -> Float) of Real\nmain sym = f sym\n"))
  , testCase "tuple with an auto-derived Float slot is tagged whole, and not enumerable" $
      -- '_' resolves to MultiContinuous for a Float slot: the tuple is not
      -- enumerated as its discrete residue.
      assertEqual "expected the whole annotation, nothing enumerable"
        ([MultiTuple (MultiDiscretes [VInt 0, VInt 1]) MultiContinuous], [])
        (enumerableSplit (enumTagsOf "neural f :: (Symbol -> (Int, Float)) of ([0, 1], _)\nmain sym = f sym\n"))
  , testCase "the discrete slot beside an auto-derived Float slot enumerates" $
      assertEqual "expected fst's slot to be the one enumerable tag" [MultiDiscretes [VInt 0, VInt 1]]
        (snd (enumerableSplit (enumTagsOf "neural f :: (Symbol -> (Int, Float)) of ([0, 1], _)\nmain sym = fst (f sym)\n")))
  , testCase "pure discrete enumeration is still tagged" $
      assertBool "expected DiscreteValues tags" (not (null
        (enumTagsOf "neural f :: (Symbol -> Int) of [0, 1, 2]\nmain sym = f sym\n")))
  , testCase "multiValueContainsContinuous finds nested leaves" $ do
      assertBool "tuple/Either nesting" (multiValueContainsContinuous
        (MultiTuple (MultiDiscretes [VInt 0]) (MultiEither (MultiDiscretes [VBool True]) MultiContinuous)))
      assertBool "ADT field" (multiValueContainsContinuous
        (MultiADT [("A", [MultiDiscretes [VInt 0]]), ("B", [MultiContinuous])]))
      assertBool "pure discrete composite is clean" (not (multiValueContainsContinuous
        (MultiTuple (MultiDiscretes [VInt 0]) (MultiADT [("A", [])]))))
  -- 'multiValueIsFinite' backs the dense-enumeration domain (design
  -- heterogeneous-batch-inference M3). It is deliberately *stricter* than
  -- @not . multiValueContainsContinuous@, and each row below is a case where
  -- the two answers differ -- which is the whole reason it exists rather than
  -- reusing the older predicate.
  , testCase "multiValueIsFinite is stricter than the continuity check" $ do
      assertBool "wholly discrete composite is finite" (multiValueIsFinite
        (MultiTuple (MultiDiscretes [VInt 0, VInt 1]) (MultiDiscretes [VBool True])))
      assertBool "nullary ADT constructor contributes one value" (multiValueIsFinite
        (MultiADT [("A", []), ("B", [MultiDiscretes [VInt 0]])]))
      -- An Either with one continuous arm: enumerating only the discrete arm
      -- would be a strict subset of the domain, so it is not a domain at all.
      assertBool "Either with a continuous arm is not finite" (not (multiValueIsFinite
        (MultiEither (MultiDiscretes [VInt 0]) MultiContinuous)))
      -- These two are *not* continuous, yet still have no usable enumeration:
      -- multiValueToValueList would error on the first and has no case for the
      -- second, so a caller wanting the values must be told no.
      assertBool "unresolved auto placeholder is not finite"
        (not (multiValueContainsContinuous MultiAuto) && not (multiValueIsFinite MultiAuto))
      assertBool "unresolved type reference is not finite"
        (not (multiValueContainsContinuous (MultiTypeRef "T"))
         && not (multiValueIsFinite (MultiTypeRef "T")))
      assertBool "empty enumeration is not finite" (not (multiValueIsFinite (MultiDiscretes [])))
  -- 'multiValueCardinality' is the budget gate's counter (task
  -- of-annotation-forces-dense-enumeration). Two properties are load-bearing:
  -- it agrees exactly with the list it refuses to build, and it answers
  -- 'Nothing' on precisely the values 'multiValueIsFinite' rejects -- so the
  -- gate can never wave a non-finite domain through on a bogus count.
  , testCase "multiValueCardinality counts without building the list" $ do
      let agrees mv = multiValueCardinality mv
                        @?= Just (toInteger (length (multiValueToValueList mv)))
      agrees (MultiDiscretes [VInt 0, VInt 1, VInt 2])
      agrees (MultiTuple (MultiDiscretes [VInt 0, VInt 1]) (MultiDiscretes [VBool True, VBool False]))
      agrees (MultiEither (MultiDiscretes [VInt 0, VInt 1]) (MultiDiscretes [VBool True]))
      agrees (MultiADT [("A", []), ("B", [MultiDiscretes [VInt 0, VInt 1], MultiDiscretes [VInt 7]])])
      -- Refused exactly where 'multiValueIsFinite' refuses: no count is better
      -- than a count of the discrete residue.
      mapM_ (\mv -> assertBool "non-finite has no cardinality"
                      (multiValueCardinality mv == Nothing && not (multiValueIsFinite mv)))
        [ MultiContinuous
        , MultiAuto
        , MultiTypeRef "T"
        , MultiDiscretes []
        , MultiEither (MultiDiscretes [VInt 0]) MultiContinuous
        , MultiADT [] ]
      -- The reason the counter exists: a depth-unrolled recursive ADT is a
      -- cross-product, so the count is astronomically larger than anything a
      -- caller would materialize -- and larger than 'Int' on a 32-bit word.
      -- Ten nested binary-branching levels of a ten-value leaf:
      let deep 0 = MultiADT [("End", [])]
          deep k = MultiADT [("End", []), ("Cons", [MultiDiscretes (map VInt [0 .. 9]), deep (k - 1 :: Int)])]
      multiValueCardinality (deep 10) @?= Just 11111111111
  -- 'enumeratedCount' is what the gate actually measures (task
  -- enumeration-budget-gate-misses-nested-application): the length of the list
  -- 'enumerateAppliedLambda' loops over, empty enumerations included. A value
  -- known to be `right ..` has an empty Left side; counting that as "no
  -- domain" made the gate decline a two-value domain and reroute it.
  , testCase "enumeratedCount measures exactly the enumerated list" $ do
      let agrees mv = enumeratedCount mv
                        @?= Just (toInteger (length (multiValueToValueList mv)))
      agrees (MultiEither (MultiDiscretes []) (MultiDiscretes [VInt 2, VInt 1]))
      agrees (MultiTuple (MultiDiscretes [VInt 0, VInt 1]) (MultiEither (MultiDiscretes [VBool True]) (MultiDiscretes [])))
      agrees (MultiADT [("A", []), ("B", [MultiDiscretes [VInt 0, VInt 1, VInt 2]])])
      let deep 0 = MultiADT [("End", [])]
          deep k = MultiADT [("End", []), ("Cons", [MultiDiscretes (map VInt [0 .. 9]), deep (k - 1 :: Int)])]
      agrees (deep 3)
      enumeratedCount (deep 10) @?= Just 11111111111
      enumeratedCount (MultiTuple (MultiDiscretes [VInt 0]) MultiContinuous) @?= Nothing
  ]

-- | Plan-guided lazy enumeration milestone 2 (design
-- plan-guided-lazy-enumeration): a recursive-specialization corpus program
-- under the topK and branch-counting compiler variants, checked against the
-- values pinned in its .tst. TopK wraps Expr-level IfThenElse inference arms,
-- which the plan engine bypasses (worlds carry their own guards and are
-- exact), so probabilities must be unchanged; branch counting counts one
-- branch per live world, so the count must be strictly positive and the
-- shifted result triple must still carry the same probability. Parametrized
-- over the program so the cheap depth-3 shape can be pinned in the fast
-- Internals group (planEnumThreadedTopKAndBC) while the pricier
-- multi-predicate differential twin (planEnumRecChain, 4 extra full
-- compiles) stays in slowInternalsTests.
planEnumTopKAndBCTest :: String -> String -> TestTree
planEnumTopKAndBCTest testName baseName = testCase testName $ do
  pplPath <- corpusPplPath baseName
  tstPath <- corpusTstPath baseName
  src <- readFile pplPath
  prog <- case tryParseProgram pplPath src of
    Left err -> assertFailure ("Parse error: " ++ show err)
    Right p  -> return p
  tstSrc <- readFile tstPath
  (_, _, _, tcs) <- case parseTestCasesFromString tstPath tstSrc of
    Left err -> assertFailure ("tst parse error: " ++ err)
    Right r  -> return r
  let probCases = [ (s, ps, expectationProb expct) | ProbTestCase _ s ps expct _ <- tcs ]
  assertBool (baseName ++ ".tst should contain prob cases") (not (null probCases))
  -- compile once per config, evaluate every pinned case against each
  -- At budget 0, so the plan engine answers: under the default budget these
  -- programs enumerate the scene densely, and a dense enumeration prunes on
  -- each world's read weight (task topk-ignores-neural-read-weight).
  let compiledWith conf = either (error . show) id (compile conf{materializationCardinality = 0} prog)
  let cDef  = compiledWith defaultCompilerConfig
  let cTopK = compiledWith defaultCompilerConfig{topKThreshold = Just 0.05}
  let cBC   = compiledWith defaultCompilerConfig{countBranches = True}
  let cBoth = compiledWith defaultCompilerConfig{topKThreshold = Just 0.05, countBranches = True}
  let evalWith c ps s = either (error . show) id (runProbC prog c ps s)
  mapM_ (\(s, ps, expected) -> do
          let (pDef, dimDef)      = probDimOf   (evalWith cDef ps s)
          let (pTopK, _)          = probDimOf   (evalWith cTopK ps s)
          let (pBC, dimBC, bc)    = probDimBCOf (evalWith cBC ps s)
          let (pBoth, _, bcBoth)  = probDimBCOf (evalWith cBoth ps s)
          assertBool ("default prob " ++ show pDef ++ " differs from .tst " ++ show expected)
            (abs (pDef - expected) < 1e-4)
          assertEqual "all-discrete plan worlds have dim 0" 0 dimDef
          assertEqual "topK must not change plan-world probabilities" pDef pTopK
          assertEqual "branch counting must not change the probability" pDef pBC
          assertEqual "bc variant dim" 0 dimBC
          assertBool ("branch count should be strictly positive, got " ++ show bc) (bc >= 1)
          assertEqual "topK+bc must not change the probability" pDef pBoth
          assertBool "topK+bc branch count should be strictly positive" (bcBoth >= 1))
        probCases

-- | Structural inversion of a *constructed* ADT observation (a body that builds
-- a value rather than choosing among a few), pinned against the materializing
-- enumeration path on the same program -- the `*Materialized` differential twin
-- idiom, written here rather than as a corpus pair because the query values are
-- ADT values, which `.tst` (via `pValue`) cannot spell.
--
-- `filterGreen` is the shape that motivated this: it returns a Scene it builds
-- from the observed one, so value enumeration declines it (its result set is the
-- whole depth-unrolled support) and the observation has to be pushed onto the
-- constructor's fields instead.
planEnumStructuralADTTests :: TestTree
planEnumStructuralADTTests = testGroup "planEnumStructuralADT"
  [ testCase "lazy structural inversion matches materialized enumeration" $ do
      lazyProg <- parseOrFailSrc (progSrc "")
      matProg  <- parseOrFailSrc (progSrc " of _")
      let cfg = defaultCompilerConfig
      let cLazy = either (error . show) id (compile cfg lazyProg)
      let cMat  = either (error . show) id (compile cfg matProg)
      forM_ queries $ \(label, q) -> do
        let (pLazy, dLazy) = probDimOf (either (error . show) id (runProbC lazyProg cLazy [sym] q))
        let (pMat,  dMat)  = probDimOf (either (error . show) id (runProbC matProg  cMat  [sym] q))
        assertBool (label ++ ": lazy " ++ show pLazy ++ " vs materialized " ++ show pMat)
          (abs (pLazy - pMat) < 1e-9)
        assertEqual (label ++ ": dim") dMat dLazy
  , testCase "every filtered-scene observation together carries all the mass" $ do
      -- The queries below are every Scene the filter can *output* at depth 2, so
      -- their probabilities must sum to 1. This is the check the differential
      -- cannot make on its own: two paths agreeing on a wrong normalisation
      -- would still agree.
      prog <- parseOrFailSrc (progSrc "")
      let c = either (error . show) id (compile defaultCompilerConfig prog)
      let ps = [ fst (probDimOf (either (error . show) id (runProbC prog c [sym] q))) | (_, q) <- queries ]
      assertBool ("outputs sum to " ++ show (sum ps) ++ ", expected 1") (abs (sum ps - 1) < 1e-9)
  ]
  where
    -- The `of` clause is the only difference: with it the program routes to
    -- materializing enumeration over the whole Scene support, without it to
    -- plan-guided lazy structural inversion.
    progSrc ofClause = unlines
      [ "data Color = Red | Green"
      , "data Object = Nil | Obj color::Color"
      , "data Scene = List hd::Object, tl::Scene | Empty depth 2"
      , "neural readScene :: (Symbol -> Scene)" ++ ofClause
      , "main symbol = draw scene = readScene symbol in filterGreen scene"
      -- Recurses to the end of the spine, replacing every non-green object with
      -- Nil. Deliberately total (the `isEmpty old` case comes first): the
      -- materializing oracle evaluates the filter at *every* scene in the
      -- support, so a filter that reads `tl old` before testing emptiness --
      -- as the program this feature came from does -- crashes there rather than
      -- yielding a comparison. See planEnumStructuralPartialTests for that case.
      , "filterGreen old = case old of"
      , "  { Empty -> Empty"
      , "  ; List o r -> case o of"
      , "    { Nil -> List Nil (filterGreen r)"
      , "    ; Obj c -> if isGreen c then List o (filterGreen r) else List Nil (filterGreen r) } }"
      ]
    -- Verbatim mock logits (mode 2), so both paths read one fixed distribution.
    sym = VTuple (VInt 2) (constructVList (map VFloat logits))
    -- 12 slots, exactly the plan the compiler prints as the read-logits network's required
    -- output layout; every softmax group sums to 1. The depth-pruned innermost Scene keeps
    -- only Empty, a lone constructor, so it has no flag slot (task
    -- plan-emits-vacuous-single-constructor-flags).
    logits = [ 0.6, 0.4          -- 0..1   Scene ctor flags: List|Empty
             , 0.3, 0.7          -- 2..3   List/f0 Object ctor flags: Nil|Obj
             , 0.25, 0.75        -- 4..5   List/f0/Obj/f0 Color: Red|Green
             , 0.55, 0.45        -- 6..7   List/f1 Scene ctor flags: List|Empty
             , 0.2, 0.8          -- 8..9   List/f1/List/f0 Object: Nil|Obj
             , 0.35, 0.65 ]      -- 10..11 List/f1/List/f0/Obj/f0 Color: Red|Green
    nil    = VADT "Nil" []
    obj c  = VADT "Obj" [VADT c []]
    empty  = VADT "Empty" []
    scene1 h = VADT "List" [h, empty]
    scene2 h t = VADT "List" [h, VADT "List" [t, empty]]
    queries =
      [ ("Empty",              empty)
      , ("[Nil]",              scene1 nil)
      , ("[Obj Green]",        scene1 (obj "Green"))
      , ("[Nil, Nil]",         scene2 nil nil)
      , ("[Nil, Obj Green]",   scene2 nil (obj "Green"))
      , ("[Obj Green, Nil]",   scene2 (obj "Green") nil)
      , ("[Obj Green, Obj Green]", scene2 (obj "Green") (obj "Green"))
      ]

-- | The shape this feature came from: a filter that reads @tl old@ before
-- testing emptiness, so it is undefined on an empty scene. It has no
-- materialized twin to check against (materialization evaluates the filter at
-- every scene in the support, including the empty one, and dies there), so what
-- is pinned instead is that the mass it does assign is exactly the probability
-- of the inputs on which it *is* defined -- i.e. the partiality costs the empty
-- input's mass and nothing else.
--
-- Compiled with budget 0, because this is the plan engine's partiality
-- semantics. The scene (13 values) is under the dense budget, and since every
-- read is tagged (task of-annotation-and-auto-derived-enumeration-divergence)
-- the default compile enumerates it densely, which evaluates the filter on
-- @Empty@ and crashes at run time -- as the explicit-`of` spelling already did.
-- Follow-up: docs task dense-enumeration-crashes-on-partial-body.
planEnumStructuralPartialTests :: TestTree
planEnumStructuralPartialTests = testGroup "planEnumStructuralPartial"
  [ testCase "partial filter's outputs carry exactly the defined inputs' mass" $ do
      -- The reads are the internal partial ones: source has no way left to write them.
      prog <- partialReads <$> parseOrFailSrc src
      let c = either (error . show) id (compile noMaterializationConfig prog)
      let ps = [ fst (probDimOf (either (error . show) id (runProbC prog c [sym] q))) | q <- queries ]
      -- pSceneIsList is logit slot 0: every defined input has a List at the root.
      assertBool ("outputs sum to " ++ show (sum ps) ++ ", expected " ++ show pSceneIsList)
        (abs (sum ps - pSceneIsList) < 1e-9)
      assertBool "every listed output should be reachable" (all (> 0) ps)
  ]
  where
    pSceneIsList = 0.6
    src = unlines
      [ "data Color = Red | Green"
      , "data Object = Nil | Obj color::Color"
      , "data Scene = List hd::Object, tl::Scene | Empty depth 2"
      , "neural readScene :: (Symbol -> Scene)"
      , "main symbol = draw scene = readScene symbol in filterGreen scene"
      , "filterGreen old = if isEmpty (tl old)"
      , "    then if isNil (hd old)"
      , "        then List Nil Empty"
      , "        else if isGreen (color (hd old))"
      , "            then List (hd old) Empty"
      , "            else List Nil Empty"
      , "    else if isNil (hd old)"
      , "        then List Nil (filterGreen (tl old))"
      , "        else if isGreen (color (hd old))"
      , "            then List (hd old) (filterGreen (tl old))"
      , "            else List Nil (filterGreen (tl old))"
      ]
    sym = VTuple (VInt 2) (constructVList (map VFloat
            [ 0.6, 0.4, 0.3, 0.7, 0.25, 0.75, 0.55, 0.45, 0.2, 0.8, 0.35, 0.65 ]))
    nil   = VADT "Nil" []
    green = VADT "Obj" [VADT "Green" []]
    empty = VADT "Empty" []
    -- Every scene the partial filter can output: a one-element result for a
    -- one-element input, a two-element one for a two-element input.
    queries = [ VADT "List" [h, empty] | h <- [nil, green] ]
           ++ [ VADT "List" [h, VADT "List" [t, empty]] | h <- [nil, green], t <- [nil, green] ]

-- | Structural inversion routes its match-worlds through the milestone-4 value
-- grouping ('planSpecializeTarget'). Without that, a structure-returning
-- recursion costs one world per constructor per level: measured on this program
-- the emitted IR grew ~6.5x per level (75 KB at depth 2 to 52 MB at depth 6),
-- against ~2.5x with grouping (66 KB to 1.7 MB) -- a 31x saving at depth 6 that
-- grows with depth.
--
-- This pins the base, not polynomiality: unlike the counting folds
-- 'test_planEnumM4Polynomial' covers, structural inversion is still exponential
-- here, because the caller crosses each level's grouped worlds with its own
-- branches. Depths kept low deliberately -- depth 6 alone takes ~25 s.
test_planEnumStructuralGrouped :: TestTree
test_planEnumStructuralGrouped = testCase "planEnumStructuralGrouped" $ do
  let prog d = unlines
        [ "data Color = Red | Green"
        , "data Object = Nil | Obj color::Color"
        , "data Scene = List hd::Object, tl::Scene | Empty depth " ++ show d
        , "neural readScene :: (Symbol -> Scene)"
        , "main symbol = draw scene = readScene symbol in filterGreen scene"
        , "filterGreen old = case old of"
        , "  { Empty -> Empty"
        , "  ; List o r -> case o of"
        , "    { Nil -> List Nil (filterGreen r)"
        , "    ; Obj c -> if isGreen c then List o (filterGreen r) else List Nil (filterGreen r) } }"
        ]
  let sizeAt :: Int -> IO Int
      sizeAt d = do
        p <- parseOrFailSrc (prog d)
        case compile defaultCompilerConfig p of
          Left e   -> assertFailure ("compile error at depth " ++ show d ++ ": " ++ show e)
          Right ir -> return (length (show ir))
  s3 <- sizeAt 3
  s5 <- sizeAt 5
  -- Ungrouped this ratio was ~17x (6.5 per level over two levels); grouped it is
  -- ~5x. A regression that switched grouping off would blow straight through 10.
  assertBool ("structural-inversion IR is growing at the ungrouped rate: s3=" ++ show s3
              ++ " s5=" ++ show s5 ++ " ratio=" ++ show (fromIntegral s5 / fromIntegral s3 :: Double))
    (s5 < 10 * s3)

parseOrFailSrc :: String -> IO Program
parseOrFailSrc src = case tryParseProgram "<inline>" src of
  Left err -> assertFailure ("Parse error: " ++ show err)
  Right p  -> return p

-- | Fast-group case: pins topK/branch-counting interaction on the cheapest
-- recursive-specialization shape (depth-3, single threaded-bool predicate),
-- so this behaviour class stays covered even though the pricier
-- multi-predicate chain moved to slowInternalsTests.
test_planEnumThreadedTopKAndBC :: TestTree
test_planEnumThreadedTopKAndBC = planEnumTopKAndBCTest "planEnumThreadedTopKAndBC" "planEnumRecThreaded"

test_planEnumRecTopKAndBC :: TestTree
test_planEnumRecTopKAndBC = planEnumTopKAndBCTest "planEnumRecTopKAndBC" "planEnumRecChain"

-- | Branch counting must not multiply the IR (fuzz-qc-compiler-bugs item 3).
--
-- A probability sum over an enumerated support needs two reductions over the
-- same loop body when @countBranches@ is on -- the probability and the branch
-- count. Read off an unshared body, each carries its own full copy of that
-- body; and since the body is the recursively-compiled sub-inference, at every
-- level of a nested enumerable chain that doubles what the level above copies,
-- which is exponential in the nesting depth. Measured before the single-loop
-- paired enum sum went in: 12.0 MB of shown IR at depth 6 against 0.72 MB
-- without branch counting (16.7x), 2x more per added level, and depth 8 did
-- not finish.
--
-- Pinned as a ratio against the same program's default compile at two depths,
-- because the failure mode is a per-level multiplier: any surviving
-- duplication shows up as a ratio that grows with depth, whichever level
-- reintroduces it. Same @length (show ir)@ node-count proxy the plan-enum
-- polynomial tests use.
--
-- The nesting is built as a Haskell 'Expr' rather than written as SPLL source
-- on purpose (it mirrors what the fuzz generator builds): SPLL-level recursion
-- compiles to a single shared 'IRApply' call, so a recursive @.ppl@ would not
-- exercise this inline-duplication class at all. Measured at -O0 for the same
-- reason -- the question is what the compiler emits, not what the optimizer
-- can claw back afterwards.
test_branchCountingDoesNotMultiplyIR :: TestTree
test_branchCountingDoesNotMultiplyIR = testCase "branchCountingDoesNotMultiplyIR" $ do
  -- Both operands of the outer plusI are enumerable and non-deterministic, so
  -- every level routes through the enumerated-sum path, and the right operand
  -- nests the next level inside an if.
  let nest :: Int -> Expr
      nest 0 = dice 3
      nest d = negIF (dice 5)
                 #<+># ifThenElse (bernoulli 0.4 #||# bernoulli 0.6) (dice 3) (nest (d - 1))
      prog d = Program [("main", nest d)] [] [] [] []
      sizeAt cb d =
        case compile defaultCompilerConfig{countBranches = cb, optimizerLevel = 0} (prog d) of
          Left e   -> assertFailure ("compile error at depth " ++ show d ++ ": " ++ show e)
          Right ir -> return (length (show ir))
  forM_ [4, 7] $ \d -> do
    plain <- sizeAt False d
    counted <- sizeAt True d
    let ratio = fromIntegral counted / fromIntegral plain :: Double
    assertBool ("branch counting multiplied the depth-" ++ show d ++ " IR: "
                ++ show plain ++ " -> " ++ show counted ++ " (" ++ show ratio ++ "x)")
      (counted < 2 * plain)

-- | Task chained-gaussian-trajectory-compile-exponential: two shapes whose
-- likelihood is a product (or a sum) of K Gaussians emitted -O0 IR that grew
-- by a constant factor per step, and the optimizer then spent exponential
-- time folding it back into a linear module.
--
--   * An observed trajectory, @draw s1 = .. in draw s2 = s1 + .. in (s1, (s2, ..))@:
--     each witnessed let's body factor was re-inlined into every field of the
--     result that read it, and each copy held the copies of every level below
--     (~6x per step; K=8 did not compile in three minutes).
--   * A flat sum of K Normals: the scale of @a + b@ is @sqrt(sa*sa + sb*sb)@,
--     which reads each operand's scale twice (2x per step).
--
-- Pinned as the growth of @length (show ir)@ when K doubles, at -O0 so that
-- it measures what the compiler emits rather than what the optimizer claws
-- back. After the fix the trajectory grows about quadratically (its
-- marginal-query checks re-test the observed slots at every level) and the
-- sum linearly; the bound of 8x per doubling admits cubic growth and fails on
-- any per-step multiplier above ~1.3.
test_gaussianChainIRNotExponential :: TestTree
test_gaussianChainIRNotExponential = testGroup "gaussianChainIRNotExponential"
  [ testCase "observed trajectory" $ assertDoublingBounded trajectory 3
  , testCase "flat sum of Normals" $ assertDoublingBounded flatSum 5
  ]
  where
    trajectory k = unlines $
      ["main thetas ="]
      ++ [ "  draw s" ++ show i ++ " = (" ++ prev i ++ " - (theta thetas @ 0)) + (Normal * (theta thetas @ 1)) in"
         | i <- [1 .. k] ]
      ++ ["  " ++ foldr1 (\a b -> "(" ++ a ++ ", " ++ b ++ ")") [ "s" ++ show i | i <- [1 .. k] ]]
    prev i = if i == 1 then "3.0" else "s" ++ show (i - 1 :: Int)
    flatSum k = "main thetas = " ++ foldr1 (\a b -> "(" ++ a ++ " + " ++ b ++ ")")
                  (replicate k "(Normal * (theta thetas @ 1))")
    sizeOf src = case tryParseProgram "gaussianChain" src of
      Left err -> assertFailure ("parse error: " ++ show err) >> return 0
      Right prog -> case compile defaultCompilerConfig{optimizerLevel = 0} prog of
        Left e   -> assertFailure ("compile error: " ++ show e) >> return 0
        Right ir -> return (length (show ir))
    assertDoublingBounded gen k = do
      small <- sizeOf (gen k)
      large <- sizeOf (gen (2 * k))
      let ratio = fromIntegral large / fromIntegral small :: Double
      assertBool ("-O0 IR grew " ++ show ratio ++ "x from K=" ++ show k ++ " to K=" ++ show (2 * k)
                  ++ " (" ++ show small ++ " -> " ++ show large ++ ")")
        (ratio < 8)

-- | Task draw-chain-compile-time-polynomial-in-chain-length: a K-step
-- Gaussian draw chain's likelihood has K factors, but its compile time grew
-- exponentially in K.
--
--   * The endpoint query: the modality engine's let rule decided each
--     binding off the body inferred under the binder's marginal latents, and
--     then, the joint affine engine applying, inferred the body again under
--     its joint ones, so every level of the chain inferred the one below it
--     twice (K=16 took 4.6 s, K=20 74 s at -O0; now K=80 takes 0.7 s).
--   * The pruned trajectory @(s1, (s2, ..))@: codegen re-infers the laws of
--     the spine's leaves under the recovered variables, and each
--     re-inference decided every binding on its way down from scratch,
--     solving forward chaining for each binding's point inverse each time
--     (K=14 took 14 s, K=20 over 120 s; now K=20 takes 0.8 s).
--
-- Pinned as a compile within an allocation cap at a length the old compiler
-- could not reach in minutes.
--
-- Task ir-optimizer-let-chain-scope-walks-cubic: the optimizer then took about
-- K^3 on the pruned trajectory, an extra fixed-point pass per step, each
-- walking every let's whole scope. It is linear now in the IR it is handed,
-- which itself grows about K^2.4 here (the guards that @--pruneAnyChecks@ then
-- drops, task unpruned-gaussian-trajectory-module-quadratic). Pinned as the
-- bytes the optimizer allocates per node of its input, which must not grow
-- with K: 2.6, 1.9 and 1.4 KB at these lengths, against 6.2, 6.9 and 8.8 before.
test_drawChainCompileTimePolynomial :: TestTree
test_drawChainCompileTimePolynomial = testGroup "drawChainCompileTimePolynomial"
  [ testCase "endpoint, K=40" $ compilesWithin defaultCompilerConfig (chain 40 endpoint)
  , testCase "pruned trajectory, K=16" $
      compilesWithin defaultCompilerConfig{pruneAnyChecks = True} (chain 16 trajectory)
  , testCase "pruned trajectory, the optimizer's cost per node" $ do
      verdict <- climb 0.1 [8, 16, 32] optimizerAllocPerNode
      case verdict of
        WithinBound _ -> return ()
        Exceeds why -> assertFailure ("the optimizer allocates more per input node on a longer pruned trajectory: " ++ why)
        Unmeasurable why -> assertFailure why
  ]
  where
    chain k body = unlines $
      ["main thetas ="]
      ++ [ "  draw s" ++ show i ++ " = (" ++ prev i ++ " - (theta thetas @ 0)) + (Normal * (theta thetas @ 1)) in"
         | i <- [1 .. k] ]
      ++ ["  " ++ body k]
    endpoint k = "s" ++ show (k :: Int)
    trajectory k = foldr1 (\a b -> "(" ++ a ++ ", " ++ b ++ ")") [ "s" ++ show i | i <- [1 .. k] ]
    prev i = if i == 1 then "3.0" else "s" ++ show (i - 1 :: Int)
    compilesWithin cfg src = case tryParseProgram "drawChain" src of
      Left err -> assertFailure ("parse error: " ++ show err)
      Right prog -> do
        result <- allocFirst (3 * 10 ^ (9 :: Int)) (evaluate (either (const 0) (length . show) (compile cfg prog)))
        case result of
          Left why -> assertFailure ("compiling the draw chain " ++ why)
          Right n -> assertBool "the draw chain did not compile" (n > 0)
    optimizerAllocPerNode k = do
      let cfg = defaultCompilerConfig{pruneAnyChecks = True}
      env <- case tryParseProgram "drawChain" (chain k trajectory) of
        Left err -> assertFailure ("parse error: " ++ show err) >> error "unreachable"
        Right prog -> either (\e -> assertFailure ("compile error: " ++ show e) >> error "unreachable") return
                        (compileUnoptimized cfg prog)
      nodes <- evaluate (irEnvNodeCount env)
      let cap = 4 * 10 ^ (9 :: Int) :: Integer
      result <- allocFirst cap $ do
        _ <- evaluate (irEnvNodeCount (optimizeIREnv (optimizerConfig cfg) Set.empty env))
        remaining <- getAllocationCounter
        return (cap - toInteger remaining)
      return (either Capped (\bytes -> Measured (fromInteger bytes / fromIntegral nodes)) result)

-- | Compiling the reads of a drawn list or object costs polynomially in their number
-- (task total-reads-compile-time). Every read of a value of several constructors
-- leaves cases of it (it was @Nil@, or an object; the slot is open, or not), and
-- the set-witness engine measured the drawn value once per combination of the
-- cases of all reads, compiled in place each time: five reads of one object took
-- minutes. The metric is the bytes the compile allocates; an exponential family
-- passes the bound between its last two points, or hits the cap. The number of
-- fields that are read is another matter (known issues @readsOf*Growth@).
test_totalReadsCompileTimePolynomial :: TestTree
test_totalReadsCompileTimePolynomial = testGroup "totalReadsCompileTimePolynomial"
  [ grows "k reads of one object" 3 [2, 4, 6, 8] oneBody $ \k ->
      objectDecls ++ "main = draw e = " ++ object ++ " in " ++ rightNested (replicate k "fromMaybe 7.0 (px e)") ++ "\n"
  , grows "k reads of an object's two fields" 4.5 [2, 4, 6, 8] oneBody $ \k ->
      objectDecls ++ "main = draw e = " ++ object ++ " in "
        ++ rightNested (take k (cycle ["px e", "col e", "fromMaybe 7.0 (px e)", "case col e of { Just c -> isRed c; Nothing -> False }"])) ++ "\n"
  , grows "k reads of a list" 4.5 [2, 4, 6, 8] oneBody $ \k ->
      "main = draw e = (if Uniform < 0.3 then [Normal] else [Normal, Normal]) in " ++ rightNested (take k (cycle ["head e", "tail e"])) ++ "\n"
  -- Each slot of the query is read off the one around it, and several times.
  , grows "k fields of a neural record, right-nested" 3 [4, 8, 16] oneBody $ \k ->
      record k ++ "main s = draw o = rd s in " ++ rightNested (reads_ "o" k) ++ "\n"
  , grows "k fields of a neural record, left-nested" 3 [4, 8, 16] oneBody $ \k ->
      record k ++ "main s = draw o = rd s in " ++ foldl1 (\a b -> "(" ++ a ++ ", " ++ b ++ ")") (reads_ "o" k) ++ "\n"
  , grows "k fields of a neural record in a list" 3 [4, 8, 16] oneBody $ \k ->
      record k ++ "main s = draw o = rd s in [" ++ intercalate ", " (reads_ "o" k) ++ "]\n"
  , grows "k fields each of two neural records" 3 [2, 4, 8] oneBody $ \k ->
      record k ++ "main s = draw a = rd s in draw b = rd s in " ++ rightNested (reads_ "a" k ++ reads_ "b" k) ++ "\n"
  ]
  where
    -- The variants per open slot ("SPLL.MaskVariants") are 2^k up to their budget.
    oneBody = defaultCompilerConfig { marginalSlots = 1 }
    objectDecls = "data C = Red | Green\ndata Obj = Nil | Obj col::C, px::Float\n"
    object = "(if Uniform < 0.3 then Nil else Obj (if Uniform < 0.4 then Red else Green) Normal)"
    rightNested = foldr1 (\a b -> "(" ++ a ++ ", " ++ b ++ ")")
    record k = "data S = S " ++ intercalate ", " [ "f" ++ show i ++ "::Float" | i <- [1 .. k] ] ++ "\nneural rd :: (Symbol -> S)\n"
    reads_ o k = [ "f" ++ show i ++ " " ++ o | i <- [1 .. k] ]
    grows :: String -> Double -> [Int] -> CompilerConfig -> (Int -> String) -> TestTree
    grows name bound sizes cfg source = testCase name $ do
      verdict <- climb bound sizes (compileAlloc cfg . source)
      case verdict of
        WithinBound _ -> return ()
        Exceeds why -> assertFailure ("compile allocation grows faster than k^" ++ show bound ++ ": " ++ why)
        Unmeasurable why -> assertFailure why
    compileAlloc cfg src = case tryParseProgram "totalReads" src of
      Left err -> assertFailure ("parse error: " ++ show err) >> error "unreachable"
      Right prog -> do
        let cap = 6 * 10 ^ (9 :: Int) :: Integer
        result <- allocFirst cap $ do
          n <- evaluate (either (const 0) (length . show) (compile cfg prog))
          remaining <- getAllocationCounter
          return (n, cap - toInteger remaining)
        case result of
          Left why -> return (Capped why)
          Right (0, _) -> assertFailure "the program did not compile" >> error "unreachable"
          Right (_, bytes) -> return (Measured (fromInteger bytes))

-- | The query of an open tail beside a read of another field and a match on the list
-- (corpus program @openTailBesideOtherField@). It is no row of that program because the
-- batched backend answers it impossible: the open tail is read as a value by the match
-- (known issue @openTailBesideLength@).
test_openTailBesideOtherFieldAnswers :: TestTree
test_openTailBesideOtherFieldAnswers = testCase "openTailBesideOtherFieldAnswers" $
  case tryParseProgram "openTail" src of
    Left err -> assertFailure ("parse error: " ++ show err)
    Right prog -> case runProb defaultCompilerConfig prog [] query of
      Right res@(VTuple (VFloat p) _) -> do
        assertBool ("expected 0.7, got " ++ show p) (abs (p - 0.7) < 1e-9)
        assertEqual "possible" (Just False) (resultImpossible res)
      other -> assertFailure ("expected a probability tuple, got: " ++ show other)
  where
    query = VTuple (VEither (Right VAny)) (VTuple (VBool False) (VInt 2))
    src = "data Obj = Nil | Obj px::Float\n"
       ++ "main = draw e = ([Normal, Uniform], if Uniform < 0.3 then Nil else Obj Normal) in "
       ++ "(tail (fst e), (isNil (snd e), case fst e of { [] -> 0; [_] -> 1; _ -> 2 }))\n"

-- | The corpus program @constructorTestBesideFieldOfPairedRecord@ with a @case@ for its
-- accessor. It is no corpus program because it crashes where the test is left open (known
-- issue @caseFieldBesideOpenConstructorTest@), which the mask sweeps ask.
test_caseFieldBesideConstructorTestAnswers :: TestTree
test_caseFieldBesideConstructorTestAnswers = testCase "caseFieldBesideConstructorTestAnswers" $ do
  prog <- either (\e -> assertFailure ("parse error: " ++ show e)) return (tryParseProgram "caseField" src)
  forM_ [ (VFloat 0.5, 2 :: Int), (VAny, 1) ] $ \(x, dim) ->
    case runProb defaultCompilerConfig prog [] (VTuple x (VTuple (VBool True) (VFloat 0.5))) of
      Right res -> do
        let (p, d) = probDimOf res
        assertBool ("expected 0.352065, got " ++ show p) (abs (p - 0.3520653267642995) < 1e-9)
        assertEqual "dim" dim d
      Left e -> assertFailure e
  where
    src = "data T = L a::Float, b::Float | M c::Float\n"
       ++ "main = draw e = (Uniform, L Normal Uniform) in draw r = e in "
       ++ "(fst r, (isL (snd e), case snd r of { L x _ -> x; M _ -> 0.0 }))\n"

-- | Task short-gaussian-trajectory-module-larger-than-long: a function with at
-- most @--marginalSlots@ correlated slots gets a probability variant per mask,
-- each compiled from the program with the masked slots unobserved. The
-- dispatcher calls one only after testing that every slot it leaves concrete
-- is not ANY, yet each variant re-guarded those slots, and every guard's ANY
-- arm was another copy of the inference with that slot unobserved too. So the
-- 15 variants of the 4-step Gaussian trajectory were 5.6x the size of the base
-- function's own dispatcher and body, as optimized IR (the -O2 module was 293
-- KB, against 53 KB at five steps, which has no variants).
-- 'MaskVariants.assumeObserved' folds those tests; the variants are now 2.1x
-- the base, about 5 KB of Python each. The bound of 3.5x fails on the old shape.
test_shortGaussianTrajectoryVariantsCompact :: TestTree
test_shortGaussianTrajectoryVariantsCompact = testCase "shortGaussianTrajectoryVariantsCompact" $
  case tryParseProgram "trajectory4" src of
    Left err -> assertFailure ("parse error: " ++ show err)
    Right prog -> case compile defaultCompilerConfig prog of
      Left e -> assertFailure ("compile error: " ++ show e)
      Right ir@(CheckedEnv (IREnv groups _ _)) -> do
        let probSize g = maybe 0 (length . show . fst) (probFun g)
            variants = [ g | g <- groups, maskVariantOf g == Just "main" ]
            base = probSize (lookupIREnv "main" ir)
            total = sum (map probSize variants)
            ratio = fromIntegral total / fromIntegral base :: Double
        assertEqual "variants of main" 15 (length variants)
        assertBool ("the 15 variants are " ++ show ratio ++ "x the base probability function ("
                    ++ show total ++ " vs " ++ show base ++ ")")
          (ratio < 3.5)
  where
    src = unlines $
      ["main thetas ="]
      ++ [ "  draw s" ++ show i ++ " = (" ++ prev i ++ " - (theta thetas @ 0)) + (Normal * (theta thetas @ 1)) in"
         | i <- [1 .. 4 :: Int] ]
      ++ ["  (s1, (s2, (s3, s4)))"]
    prev i = if i == 1 then "3.0" else "s" ++ show (i - 1)

-- | Task anyexcept-any-arm-compiled-instead-of-constant: a query of an InjF
-- whose inverse yields "any value except c" (here @==@) is measured as the
-- marginal minus the point. The marginal is the constant (1, dim 0) and must
-- not be compiled: it used to compile its operand a third time at the
-- wildcard sample, so a nest of @== True@ grew about 8.5x per level at -O0.
-- After the fix it is about 5x (the remaining factor is task
-- anyexcept-twin-point-compiled-twice; tighten the bound when that lands).
-- Pinned as the -O0 IR growth from depth 2 to depth 4: 55.6x before the fix,
-- 19.9x after; the bound of 30x fails on the old shape.
test_nestedEqualityChainAnyArmConstant :: TestTree
test_nestedEqualityChainAnyArmConstant = testCase "nestedEqualityChainAnyArmConstant" $ do
  small <- sizeOf 2
  large <- sizeOf 4
  let ratio = fromIntegral large / fromIntegral small :: Double
  assertBool ("-O0 IR grew " ++ show ratio ++ "x from d=2 to d=4 ("
              ++ show small ++ " -> " ++ show large ++ ")")
    (ratio < 30)
  where
    nest d = "main = " ++ iterate (\e -> "(" ++ e ++ " == True)") "(Uniform < 0.5)" !! d
    sizeOf :: Int -> IO Int
    sizeOf d = case tryParseProgram "eqChain" (nest d) of
      Left err -> assertFailure ("parse error: " ++ show err) >> return 0
      Right prog -> case compile defaultCompilerConfig{optimizerLevel = 0} prog of
        Left e   -> assertFailure ("compile error: " ++ show e) >> return 0
        Right ir -> return (length (show ir))

-- | Task slow-fuzz-seed-findings-2026-10-06 (SharedDrawInvariants seed
-- 825059 timed out on it): @draw x = Normal in if x < 0.0 then <inner> else
-- 2.0@, nested. The set-witness engine measures the x-free then-arm as a
-- factor at a 'WChoice' point, and that choice folded the arm's whole compile
-- into each of the four result fields; the condition's statically dead
-- polarity also kept its worlds, compiling every arm twice. The -O0 IR grew
-- ~9x per level (11 MB at depth 4), the -O2 compile ~4.5x. Pinned as the -O0
-- IR growth from depth 2 to depth 6: ~3x now (linear), ~6500x before; the
-- bound of 8x fails on the old shape.
test_setWitnessNestedDrawIfLinear :: TestTree
test_setWitnessNestedDrawIfLinear = testCase "setWitnessNestedDrawIfLinear" $ do
  small <- sizeOf 2
  large <- sizeOf 6
  let ratio = fromIntegral large / fromIntegral small :: Double
  assertBool ("-O0 IR grew " ++ show ratio ++ "x from depth 2 to depth 6 ("
              ++ show small ++ " -> " ++ show large ++ ")")
    (ratio < 8)
  where
    nest :: Int -> String
    nest 0 = "1.0"
    nest d = "draw x" ++ show d ++ " = Normal in if x" ++ show d ++ " < 0.0 then (" ++ nest (d - 1) ++ ") else 2.0"
    sizeOf :: Int -> IO Int
    sizeOf d = case tryParseProgram "nestedDrawIf" ("main = " ++ nest d) of
      Left err -> assertFailure ("parse error: " ++ show err) >> return 0
      Right prog -> case compile defaultCompilerConfig{optimizerLevel = 0} prog of
        Left e   -> assertFailure ("compile error: " ++ show e) >> return 0
        Right ir -> return (length (show ir))

-- | Task presult-unbound-block-copied-per-field (mechanism B of
-- structured-accessor-compile-blowup): a right-nested accessor over a mixture
-- of tuples, @fst (fst (if .. then ((if .., True), True) else ..))@. Every
-- deconstructing level is Any-safe, and 'anySafeShared' declined to share a
-- block that does not iterate, so each level copied its child's block --
-- which held the child's own copies -- into about three fields: the -O0 IR
-- grew ~7x per level (128 MB of Python and 7 s at -O2 for four levels).
-- 'Semiring.blockNests' now shares from the second nested level on. Pinned as
-- the -O0 IR growth from depth 1 to depth 3: ~3x now, ~48x before; the bound
-- of 8x fails on the old shape.
test_deepAccessorOverMixtureLinear :: TestTree
test_deepAccessorOverMixtureLinear = testCase "deepAccessorOverMixtureLinear" $ do
  small <- sizeOf 1
  large <- sizeOf 3
  let ratio = fromIntegral large / fromIntegral small :: Double
  assertBool ("-O0 IR grew " ++ show ratio ++ "x from depth 1 to depth 3 ("
              ++ show small ++ " -> " ++ show large ++ ")")
    (ratio < 8)
  where
    inner :: Int -> String
    inner 0 = "(if Uniform < 0.5 then 1 else 2)"
    inner d = "(if Uniform < 0.3 then (" ++ inner (d - 1) ++ ", True) else (" ++ zero (d - 1) ++ ", False))"
    zero :: Int -> String
    zero 0 = "0"
    zero d = "(" ++ zero (d - 1) ++ ", False)"
    src d = "main = " ++ concat (replicate d "fst (") ++ inner d ++ replicate d ')'
    sizeOf :: Int -> IO Int
    sizeOf d = case tryParseProgram "deepAccessor" (src d) of
      Left err -> assertFailure ("parse error: " ++ show err) >> return 0
      Right prog -> case compile defaultCompilerConfig{optimizerLevel = 0} prog of
        Left e   -> assertFailure ("compile error: " ++ show e) >> return 0
        Right ir -> return (length (show ir))

-- | Task if-mixture-binds-condition-probability-once: an @if@ whose condition
-- is a leaf compiles the condition at True once and derives its False weight
-- as the complement ('Semiring.complementPair'). The True weight's
-- probability was copied, unbound, into the complement's operand (@pB@) and
-- into the @condT@ binding, so the condition's CDF was built twice per copy
-- of the block. It is now bound once, as @condleafP@, and both read the
-- binding: in the -O0 probability IR of
-- @if Normal < 0.3 then Normal + 1.0 else Normal * 2.0@, whose only CDF is
-- the condition's, every CDF node is the whole value of a @condleafP@
-- binding. Before the fix they were the values of @pB@ and @condT@.
test_ifConditionProbabilityBoundOnce :: TestTree
test_ifConditionProbabilityBoundOnce = testCase "ifConditionProbabilityBoundOnce" $
  case tryParseProgram "ifCond" "main = if Normal < 0.3 then Normal + 1.0 else Normal * 2.0" of
    Left err -> assertFailure ("parse error: " ++ show err)
    Right prog -> case compile defaultCompilerConfig{optimizerLevel = 0} prog of
      Left e -> assertFailure ("compile error: " ++ show e)
      Right ir -> case probFun (lookupIREnv "main" ir) of
        Nothing -> assertFailure "main has no probability variant"
        Just (body, _) -> do
          let cdfs = length (filter isCdf (universe body))
              boundCdfs = [ n | IRLetIn n v _ <- universe body, isCdf v ]
          assertBool "no CDF in main's probability IR" (cdfs > 0)
          assertEqual ("CDF nodes that are not a binding's whole value (bound as " ++ show boundCdfs ++ ")")
            cdfs (length boundCdfs)
          assertBool ("a CDF is bound under a name other than condleafP: " ++ show boundCdfs)
            (all ("condleafP" `isInfixOf`) boundCdfs)
  where
    universe e = e : concatMap universe (getIRSubExprs e)
    isCdf (IRCumulative {}) = True
    isCdf _ = False

-- | 'IROptimizer.foldConstProjections' (task
-- presult-unbound-block-copied-per-field): a projection off a let-bound tuple
-- folds to the literal every arm puts there, and only then. This is what lets
-- a shared 'PResult' keep its statically-known dim and flag visible.
test_foldConstProjectionsOffSharedTuple :: TestTree
test_foldConstProjectionsOffSharedTuple = testCase "foldConstProjectionsOffSharedTuple" $ do
  let c = IRUnaryOp OpIsAny (IRVar "s")
      pack a b = IRConstruct TgTuple [a, b]
      bound = IRIf c (pack (IRConst (VInt 0)) (IRConst (VFloat 1.0)))
                     (IRLetIn "y" (IROp OpPlus (IRVar "s") (IRConst (VFloat 1.0)))
                        (pack (IRConst (VInt 0)) (IRVar "y")))
      -- The second field is read twice, so the binding stays a binding.
      body = IRConstruct TgTuple [ IRDestruct AcFst (IRVar "v")
                                 , IROp OpMult (IRDestruct AcSnd (IRVar "v")) (IRDestruct AcSnd (IRVar "v")) ]
      opt = postProcess defaultOptimizerConfig (IRLambda "s" (IRLetIn "v" bound body))
      mentionsFstV e = e == IRDestruct AcFst (IRVar "v") || any mentionsFstV (getIRSubExprs e)
      mentionsSndV e = e == IRDestruct AcSnd (IRVar "v") || any mentionsSndV (getIRSubExprs e)
  assertBool ("the agreed-constant field was not folded: " ++ show opt) (not (mentionsFstV opt))
  assertBool ("the disagreeing field was folded: " ++ show opt) (mentionsSndV opt)

-- | Task field-constructor-prune-guard-exponential-in-width: a user-ADT
-- constructor's field equation ORs each field's impossibility flag into an
-- accumulator that guards the later fields. An inline field's flag already
-- contains the accumulator, so left unbound the OR held it twice and a record
-- of N discrete fields copied the first flag 2^N times. Pinned as the -O0 IR
-- growth from N=6 to N=12 constant Int fields plus one random field: about
-- 75x before the accumulator was bound, about 2x (linear) after; the bound of
-- 8x admits cubic growth and fails on the old shape.
test_wideConstructorPruneGuardLinear :: TestTree
test_wideConstructorPruneGuardLinear = testCase "wideConstructorPruneGuardLinear" $ do
  small <- sizeOf 6
  large <- sizeOf 12
  let ratio = fromIntegral large / fromIntegral small :: Double
  assertBool ("-O0 IR grew " ++ show ratio ++ "x from N=6 to N=12 ("
              ++ show small ++ " -> " ++ show large ++ ")")
    (ratio < 8)
  where
    record n = unlines
      [ "data R = R " ++ concat [ "f" ++ show i ++ "::Int, " | i <- [1 .. n] ] ++ "g::Int"
      , ""
      , "main = R " ++ unwords (map show [1 .. n]) ++ " (if Uniform < 0.5 then 1 else 2)"
      ]
    sizeOf :: Int -> IO Int
    sizeOf n = case tryParseProgram "wideCtor" (record n) of
      Left err -> assertFailure ("parse error: " ++ show err) >> return 0
      Right prog -> case compile defaultCompilerConfig{optimizerLevel = 0} prog of
        Left e   -> assertFailure ("compile error: " ++ show e) >> return 0
        Right ir -> return (length (show ir))

-- | Task witness-fold-open-body-copied-per-field: the witnessed-let fold
-- answers a wildcard witness of a single-use binding with the body compiled
-- with the binding left random. Unpacked inline, that block was copied into
-- every result field, and it holds the next binding's fold, so K independent
-- single-use Normal draws packed into a tuple grew ~8x per binding. Bound once
-- it is ~3x (the rest is task witness-fold-wildcard-body-compiled-twice;
-- tighten the bound when that lands). Pinned as the -O0 IR growth from K=2 to
-- K=4 -- not K=3 to K=6, which the old shape takes minutes to compile, so a
-- regression would hang instead of failing: 64.7x before the fix, 10.6x
-- after (main's probability function alone), as measured when the fix landed.
--
-- Engine note (task witness-fold-pins-may-not-exercise-point-inversion, at
-- 37c1e4a): the Normal chain compiles by joint affine marginalisation up to
-- three slots, so at K=2 nothing is point-inverted and at K=4 only the
-- outermost binding is (its ratio is 8.8x, and 8.2x with the open-body share
-- reverted: this row no longer discriminates the fix). The Uniform row is
-- point inversion throughout (14.0x; 15.4x with the share reverted); its
-- bound of 20 guards the fold against growth, not the one fix. The corpus
-- duplication-census pins are what fail on the revert (40 rows).
test_witnessFoldOpenBodyShared :: TestTree
test_witnessFoldOpenBodyShared = testGroup "witnessFoldOpenBodyShared"
  [ testCase "Normal (affine, then point inversion at K=4)" $ check "Normal"
  , testCase "Uniform (point inversion throughout)" $ check "Uniform"
  ]
  where
    check d = do
      small <- sizeOf d 2
      large <- sizeOf d 4
      let ratio = fromIntegral large / fromIntegral small :: Double
      assertBool ("-O0 IR grew " ++ show ratio ++ "x from K=2 to K=4 ("
                  ++ show small ++ " -> " ++ show large ++ ")")
        (ratio < 20)
    indep d k = "main = " ++ concat [ "draw x" ++ show i ++ " = " ++ d ++ " in " | i <- [1 .. k] ]
              ++ foldr1 (\a b -> "(" ++ a ++ ", " ++ b ++ ")") [ "x" ++ show i | i <- [1 .. k] ]
    sizeOf :: String -> Int -> IO Int
    sizeOf d k = case tryParseProgram "indepTuple" (indep d k) of
      Left err -> assertFailure ("parse error: " ++ show err) >> return 0
      -- Main's own probability function only: the per-mask variant groups
      -- switch off past K = 4 and would confound a whole-module total.
      Right prog -> case compile defaultCompilerConfig{optimizerLevel = 0} prog of
        Left e   -> assertFailure ("compile error: " ++ show e) >> return 0
        Right ir -> return (length (show (probFun (lookupIREnv "main" ir))))

-- | Task recursive-list-prob-missed-cse: probability-mode compilation of a
-- self-recursive list (@main = if Uniform > p then [] else X : main@, the
-- README's own "Recursive lists" example) must cost work LINEAR in the query
-- list's length, not exponential.
--
-- Unlike 'test_branchCountingDoesNotMultiplyIR' just above -- whose own
-- comment notes that SPLL-level recursion compiles to a single shared
-- 'IRApply' call site, so it deliberately builds its nested-nonrecursive
-- 'Expr' by hand to exercise inline duplication -- the bug this pins lived
-- one level down: the recursive call site itself was never duplicated, but
-- the field-constructor equation for the list's Cons cell read the tail
-- field's (prob, dim, branch count, impossibility) result several times
-- (2-3x observed), each read re-triggering 'anySafeShared's decision to
-- SHARE that read afresh, without any guard of its own protecting it from
-- the caller's later applicability check. That multiplies once per list
-- element, giving the ~11-20x-per-element blowup the task doc measured
-- (Python: 0.0004s / 0.0071s / 0.1346s / 2.7250s at lengths 1-4), and
-- reproduces identically against the interpreter (measured while writing
-- this test: a clean ~3x-per-element blowup, 0.010s at length 3 to 23.4s at
-- length 10, on this exact program).
--
-- This is timed rather than sized. 'test_branchCountingDoesNotMultiplyIR'
-- and the plan-enum polynomial tests above pin their bugs against
-- @length (show ir)@ because those bugs unroll a bounded structure at
-- compile time, so a regression shows up as bigger IR. This bug is
-- different: the recursive function is compiled exactly ONCE regardless of
-- query length (genuine self-recursion, not compile-time unrolling), and
-- 'branchCount' -- the other structural instrument this suite uses -- is
-- *also* the wrong tool here (tried first; verified empirically): it counts
-- logical leaf resolutions, which stayed perfectly linear (2n+1) even on the
-- unpatched, exponentially-slow code, because every duplicate copy of the
-- tail field computes the *same* final count. The duplication was pure
-- wasted re-evaluation at runtime, invisible to any static count -- so wall
-- time is the only signal that actually distinguishes the two.
--
-- A linear implementation answers the length-18 query in low milliseconds;
-- the measured ~3x/element interpreter blowup above would need roughly
-- 3^8 =~ 6500x longer than length-10's 23s to reach length-18, so the
-- generous budget below still fails promptly on a regression.
test_recursiveListMissedCSE :: TestTree
test_recursiveListMissedCSE = testCase "recursiveListMissedCSE" $ do
  let src = unlines
        [ "data Sym = A"
        , "rec = if Uniform < 0.5 then [] else A : rec"
        , "main = rec"
        ]
  prog <- case tryParseProgram "recursiveListMissedCSE" src of
    Left err -> assertFailure ("parse error: " ++ show err)
    Right p  -> return p
  let compiled = either (\e -> error ("compile error: " ++ show e)) id (compile defaultCompilerConfig prog)
  let n = 18 :: Int
  let queryOfLength = VList (iterate (ListCont (VADT "A" [])) EmptyList !! n)
  let expected = 0.5 ^^ (n + 1) -- p(stop) * p(not stop)^n
  -- Force the (prob, dim) fields inside the timeout so it measures the
  -- recursive evaluation rather than returning instantly with an
  -- unevaluated thunk.
  result <- timeout (5 * 1000000) (evaluate (probDimOf' (runProbC prog compiled [] queryOfLength)))
  case result of
    Nothing -> assertFailure
      ("probability query on a " ++ show n ++ "-element recursive-list sample did not \
       \finish within 5s -- this is exactly the exponential missed-CSE blowup task \
       \recursive-list-prob-missed-cse fixed (a correct, linear implementation answers \
       \this in low milliseconds)")
    Just (p, _) ->
      assertBool ("probability " ++ show p ++ " does not match the expected " ++ show expected)
        (abs (p - expected) < 1e-9)
  where
    probDimOf' (Left e)  = error ("prob query error: " ++ show e)
    probDimOf' (Right v) = let (p, d) = probDimOf v in p `seq` d `seq` (p, d)

-- | Task mixture-combination-rules-compile-hang: a deterministic-times-
-- PLogNormal 'mult' whose deterministic side evaluates negative used to hang
-- the compiler forever instead of merely compiling slowly.
--
-- 'toIRLogNormalParams'\'s mult clause derives the scaled expression's
-- closed-form (mu, sigma) as @mu + log(det)@, which assumes @det > 0@ (only
-- a positive scale keeps a LogNormal's support positive) but is reached
-- regardless of sign -- nothing upstream checks it. With a negative @det@,
-- constant-folding that @log@ at optimization time produces a NaN literal
-- ('IROptimizer.forceUnaryOp'). Unlike Infinity (where @Infinity == Infinity@
-- holds), @NaN == NaN@ is 'False' for every IEEE float, so embedding that NaN
-- as an 'IRConst' poisoned 'IROptimizer.postProcessStats'\'s own fixed-point
-- termination check (@e' /= e@ never turned 'False' again): the loop never
-- converged, and the per-iteration tally list it accumulates while retrying
-- grew without bound -- confirmed by measurement (not merely inferred from
-- the mechanism) to actually be an unbounded memory leak, not a spin: RSS
-- climbed past 5GB within 40s on this exact expression before being killed,
-- rather than settling at a bounded "just slow" plateau.
--
-- Found by 'prop_Fuzz_MixtureFollowsCombinationRules' (falsifying seed
-- 433163, quickcheck-replay unstable per this module's own standing caveat)
-- and minimized by hand from that draw's negative-scale mult/exp arm:
-- @(-5.19 + -(5.95 * 7.84)) * exp(-(Normal * 9.01))@, i.e. a negative
-- deterministic constant times a LogNormal-shaped expression. The fix
-- ('SPLL.IROptimizer.isNaNResult') makes every constant-folding call site
-- that invokes 'forceOp'/'forceUnaryOp' decline to fold when the result
-- would be NaN, leaving the operation symbolic instead (still evaluated at
-- runtime by the interpreter/backends' own IEEE-conforming semantics) --
-- so the tree the fixpoint check compares never contains a NaN literal to
-- begin with.
test_mixtureNegativeLogNormalScaleCompiles :: TestTree
test_mixtureNegativeLogNormalScaleCompiles = testCase "mixtureNegativeLogNormalScaleCompiles" $ do
  let negativeScale = constF (-5.189575131567416)
                         #+# negF (constF 5.950341749659227 #*# constF 7.837027585890002)
      logNormalArm = expF (negF (normal #*# constF 9.011136056794598))
      expr = negativeScale #*# logNormalArm
      prog = Program [("main", expr)] [] [] [] []
  result <- timeout (10 * 1000000) (evaluate (length (show (compile defaultCompilerConfig prog))))
  case result of
    Nothing -> assertFailure
      "compiling a negative-deterministic-scale * PLogNormal 'mult' did not finish \
      \within 10s -- this is the NaN-poisons-the-optimizer-fixpoint non-termination \
      \bug task mixture-combination-rules-compile-hang fixed"
    Just n -> assertBool ("unexpectedly empty compiled IR (" ++ show n ++ " chars)") (n > 0)

-- | A constant that folds to NaN compiles (docs-repo task
-- nan-constant-hangs-enum-annotation-fixpoint). Its 'DiscreteValues' tag
-- holds @VFloat NaN@, and 'annotateEnumsProg' iterated its tag environment
-- with a @(==)@ convergence test, which never holds once a NaN is in it, so
-- the compile ran (and allocated) forever before the first stage dump.
-- 'Utils.reflexiveEq' is the fix. The shapes: the task's @0.0 / 0.0@,
-- @Infinity - Infinity@, and the Slow fuzz draw's
-- @mult 0.0 (recip 0.0)@ (prop_Fuzz_MixtureFollowsCombinationRules,
-- replay 117031) as a mixture arm.
test_nanConstantCompiles :: TestTree
test_nanConstantCompiles = testGroup "NaN-valued constant compiles"
  [ testCase "reflexiveEq is reflexive on NaN and still tells values apart" $ do
      let nan = 0 / 0 :: Double
      assertBool "[NaN] /= [NaN] under reflexiveEq" (reflexiveEq [nan] [nan])
      assertBool "[0] == [1] under reflexiveEq" (not (reflexiveEq [0, nan] [1, nan :: Double]))
  , compiles "0.0 / 0.0" (constF 0 #/# constF 0)
  , compiles "Infinity - Infinity" (constF inf #+# negF (constF inf))
  , compiles "mixture arm mult 0.0 (recip 0.0)"
      (ifThenElse (uniform #<# constF 0.5) (constF 0 #*# recipF (constF 0)) (constF 1))
  ]
  where
    inf = 1 / 0
    compiles name expr = testCase name $ do
      let prog = Program [("main", expr)] [] [] [] []
      annotated <- timeout (10 * 1000000) (evaluate (length (show (annotateEnumsProg prog))))
      assertBool "annotateEnumsProg did not finish within 10s (NaN-poisoned fixpoint)" (isJust annotated)
      compiled <- timeout (10 * 1000000) (evaluate (length (show (compile defaultCompilerConfig prog))))
      assertBool "compile did not finish within 10s" (isJust compiled)

-- | A right-nested tuple of @n@ independent coin flips compiles and answers
-- in milliseconds (docs-repo task tuple-probability-exponential-in-arity).
-- At a33f351 the six-slot tuple was OOM-killed at 3GB after 48s while the
-- same slots as a list compiled in 45ms; the cause was
-- 'valueListToMultiValue' keeping one copy of each component per tuple, so
-- every nesting level multiplied the enumerated domain by its duplicates
-- (fixed in 88a5e99). 'valueSetTests' pins that mechanism directly; this
-- pins the symptom end to end, so any other per-level compounding that
-- brings the wall back fails here too. Eight slots is two past the old wall
-- and still milliseconds today, so the budget is generous without being
-- vacuous; the timeout also keeps a regression from turning into an
-- unbounded memory hog in the suite.
-- | Counting red objects over a ten-slot product scene of 25-value objects
-- (@Nil | Obj Shape Color@, 1 + 3*8) compiles and answers in well under a
-- second, and agrees with the per-object-read spelling and a closed-form
-- Poisson-binomial oracle (docs-repo task
-- enum-tag-accessor-walks-product-domain). At 035ee5b a field accessor's
-- @DiscreteValues@ tag was found by listing the operand's value list (the
-- 25^10 product, last field fastest) until the field's 25 values turned up,
-- so @o1 sc@ alone took ~25^9 steps: this program OOM-ed at 6 GB after 517 s,
-- and five slots took 154 s. Accessor tags are now read structurally off the
-- operand's @MultiADT@ ('SPLL.Analysis.structuralTag', 7bca66d). Ten slots
-- under a 20 s budget is generous without being vacuous.
--
-- Every count k in [0..10] is queried. The scene spelling's probability
-- query used to nest one split loop per slot, so its cost grew like C(10, k)
-- (k = 5 took ~5 s in the interpreter, against 0.2 s for the per-object
-- spelling; docs-repo task scene-count-query-binomial-in-count). The count
-- now compiles to a tabulated chain (task
-- product-scene-discrete-count-enumerates-slot-patterns), and all 33 rows
-- below take about 4 s, so a middle count going binomial again shows here.
--
-- Not a corpus entry: the batched-eligibility probe compiles every corpus
-- program in batched mode while the test tree is built, and the batched
-- compiler still OOMs on this scene from five slots (docs-repo task
-- batched-compile-ooms-on-wide-product-scene).
-- | The pieces of the wide product-scene programs: an @Object@ of 25 values
-- (@Nil | Obj shape color@), and an @n@-slot @Scene@ of them read by one
-- network, whose @main@ counts the red objects.
wideSceneObjDomain, wideScenePrelude, wideSceneIsR :: String
wideSceneObjDomain = "{Nil | Obj {Cube | Sphere | Cylinder} {Red | Blue | Green | Yellow | Grey | Brown | Cyan | Purple}}"
wideScenePrelude = unlines
  [ "data Color = Red | Blue | Green | Yellow | Grey | Brown | Cyan | Purple"
  , "data Shape = Cube | Sphere | Cylinder"
  , "data Object = Nil | Obj shape::Shape, color::Color" ]
wideSceneIsR = "isR o = case o of { Obj _ c -> if isRed c then 1 else 0; Nil -> 0 }"

wideProductSceneSrc :: Int -> String
wideProductSceneSrc n = wideScenePrelude ++ unlines
  [ "data Scene = Scene " ++ intercalate ", " [ "o" ++ show i ++ "::Object" | i <- [1 .. n] ]
  , "neural extract :: (Symbol -> Scene) of {Scene" ++ concatMap (const (' ' : wideSceneObjDomain)) [1 .. n] ++ "}"
  , wideSceneIsR
  , "main sym = draw sc = extract sym in " ++ intercalate " ++ " [ "isR (o" ++ show i ++ " sc)" | i <- [1 .. n] ] ]

-- | Run an action under an allocation cap of this many bytes, with a
-- wall-clock backstop at 100 MB/s of it. 'Left' says which limit stopped it;
-- a backstop trip is reported as not having allocated its way there.
allocFirst :: Integer -> IO a -> IO (Either String a)
allocFirst bytes act = do
  r <- try $ timeout (fromInteger (bytes `div` 100)) $ flip finally disableAllocationLimit $ do
    setAllocationCounter (fromInteger bytes)
    enableAllocationLimit
    act
  return $ case r of
    Left AllocationLimitExceeded -> Left ("exceeded its " ++ show (bytes `div` 1000000) ++ " MB allocation cap")
    Right Nothing -> Left "hit the wall-clock backstop without reaching the allocation cap (did not allocate its way there)"
    Right (Just x) -> Right x

test_wideProductSceneAccessorCompilesFast :: TestTree
test_wideProductSceneAccessorCompilesFast = testCase "wideProductSceneAccessorCompilesFast" $ do
  let n = 10 :: Int
      slots = [1 .. n]
      objDomain = wideSceneObjDomain
      prelude = wideScenePrelude
      isR = wideSceneIsR
      sceneSrc = wideProductSceneSrc n
      perObjSrc = prelude ++ unlines
        [ "neural readObj :: (Symbol -> Object) of " ++ objDomain
        , isR
        , "main " ++ unwords [ "s" ++ show i | i <- slots ] ++ " = "
            ++ intercalate " ++ " [ "isR (readObj s" ++ show i ++ ")" | i <- slots ] ]
      pObj = [0.8, 0.5, 0.9, 0.3, 0.6, 0.7, 0.4, 1.0, 0.2, 0.55] :: [Double]
      pRed = [0.25, 0.6, 0.1, 0.5, 0.4, 0.3, 0.75, 0.2, 0.9, 0.45] :: [Double]
      -- Logit layout per slot: [Nil, Obj, Cube, Sphere, Cylinder, Red, Blue..Purple].
      objLogits po pr = [1 - po, po, 0.2, 0.3, 0.5, pr] ++ replicate 7 ((1 - pr) / 7)
      perSlot = zipWith objLogits pObj pRed
      envelope xs = VTuple (VInt 2) (VList (foldr (ListCont . VFloat) EmptyList xs))
      oracle = foldl (\dist q -> zipWith (+) (map (* (1 - q)) dist ++ [0]) (0 : map (* q) dist))
                     [1] (zipWith (*) pObj pRed)
      counts = [0 .. n]
      answers oLvl src args = do
        prog <- case tryParseProgram "wideProductSceneAccessorCompilesFast" src of
          Left err -> assertFailure ("parse error: " ++ show err) >> error "unreachable"
          Right p  -> return p
        let compiled = either (\e -> error ("compile error: " ++ show e)) id (compile defaultCompilerConfig { optimizerLevel = oLvl } prog)
        -- The allocation cap decides (task perf-pin-caps-allocation-first):
        -- allocation does not move with machine load, wall time does. The
        -- timeout is only a backstop (the cap at 100 MB/s). Measured: 1.7 GB
        -- at -O2, 9.6 GB at -O0 (3.5 s for the three queries together).
        result <- allocFirst (if oLvl == 0 then 20 * 10 ^ (9 :: Int) else 4 * 10 ^ (9 :: Int)) (evaluate (forceAll [ probDimOf' (runProbC prog compiled args (VInt k)) | k <- counts ]))
        either (\why -> assertFailure ("compiling and querying the " ++ show n ++ "-slot scene count at -O" ++ show oLvl
                              ++ " " ++ why ++ " -- the accessor-tag wall of task \
                              \enum-tag-accessor-walks-product-domain (or, at -O0, the interpreter wall of \
                              \task unoptimized-interpreter-exponential-in-scene-slots) is back") >> error "unreachable")
              return result
  scene <- answers 2 sceneSrc [envelope (concat perSlot)]
  perObj <- answers 2 perObjSrc (map envelope perSlot)
  -- The scene spelling again at -O0, where neither CSE nor the let-inliner
  -- runs (task unoptimized-interpreter-exponential-in-scene-slots: filed as
  -- ~5x per slot, hours at ten; about 0.25 s per row when re-measured).
  sceneO0 <- answers 0 sceneSrc [envelope (concat perSlot)]
  forM_ (zip3 counts (map (oracle !!) counts) (zip3 scene perObj sceneO0)) $ \(k, expected, ((ps, ds), (po, dob), (p0, d0))) -> do
    assertBool ("scene spelling: P(count = " ++ show k ++ ") = " ++ show ps ++ ", oracle " ++ show expected)
      (abs (ps - expected) < 1e-9)
    assertBool ("scene spelling at -O0: P(count = " ++ show k ++ ") = " ++ show p0 ++ ", oracle " ++ show expected)
      (abs (p0 - expected) < 1e-9)
    assertEqual "scene dimension at -O0" 0 d0
    assertBool ("per-object spelling: P(count = " ++ show k ++ ") = " ++ show po ++ ", oracle " ++ show expected)
      (abs (po - expected) < 1e-9)
    assertEqual "scene dimension" 0 ds
    assertEqual "per-object dimension" 0 dob
  where
    forceAll xs = foldr (\(p, d) acc -> p `seq` d `seq` acc) xs xs
    probDimOf' (Left e)  = error ("prob query error: " ++ show e)
    probDimOf' (Right v) = probDimOf v

-- | The batched backend on the same ten-slot scene (task
-- batched-compile-ooms-on-wide-product-scene). The dense-mode @DOMAIN@
-- constant listed a group's whole value domain, which for a @Scene@-valued
-- group is 25^10 values, so the compile ran out of memory where scalar takes
-- 0.1s. Now a domain past 'denseDomainCap' gets no dense methods: the compile
-- finishes, and no emitted @DOMAIN@ lists a @Scene@.
test_wideProductSceneBatchedCompilesFast :: TestTree
test_wideProductSceneBatchedCompilesFast = testCase "wideProductSceneBatchedCompilesFast" $ do
  prog <- case tryParseProgram "wideProductSceneBatchedCompilesFast" (wideProductSceneSrc 10) of
    Left err -> assertFailure ("parse error: " ++ show err) >> error "unreachable"
    Right p  -> return p
  let conf = defaultCompilerConfig { batched = True }
      emitted = compile conf prog >>= generateFunctionsBatched True
  result <- timeout (20 * 1000000) (evaluate (either (const 0) (length . concat) emitted `seq` emitted))
  case result of
    Nothing -> assertFailure "the batched compile of the 10-slot scene did not finish within 20s"
    Just (Left err) -> assertFailure ("the batched compile of the 10-slot scene was refused: " ++ err)
    Just (Right ls) ->
      assertBool "an emitted DOMAIN constant lists the Scene domain"
        (not (any (\l -> "DOMAIN = [" `isInfixOf` l && "Scene(" `isInfixOf` l) (concatMap lines ls)))

-- | A topK compile of the n-slot scene count answers p(0) with polynomial
-- growth in n, and the ten-slot program answers it exactly at a cutoff that
-- prunes nothing (task topk-compiled-scene-count-query-exponential-in-slots).
-- The enumerable-InjF loop read pLeft twice under topK (the cutoff test and the
-- product), so its bindings stayed in front of the @isPossible@ guard and every
-- split descended into the left operand, possible or not; on the left-nested
-- count that compounded into a product of the split domains. p(0) at k=0.3
-- took 0.8 s at 5 slots, 4.7 s at 6 and 34 s at 7, where topK-off stays near
-- 0.1 s; the ten-slot query never finished. The metric is the bytes the query
-- allocates on this thread (compile excluded), which parallel tests do not
-- disturb: about 7x per slot before the fix, a local log-log slope near 1
-- after. A point past the allocation cap counts as the wall being back.
test_wideProductSceneTopKQueryPolynomial :: TestTree
test_wideProductSceneTopKQueryPolynomial = testCase "wideProductSceneTopKQueryPolynomial" $ do
  -- The climb starts at 3 slots: since an enumerated read's weight enters
  -- acc_prob (task topk-ignores-neural-read-weight) the two-slot query prunes
  -- on it and allocates half what it did (7.8 MB against 15.6 MB), while
  -- 3..7 slots allocate as before; the drop at 2 alone read as a slope of 3.2.
  verdict <- climb 2.5 [3, 4, 5, 6, 7] (\n -> queryAlloc n 0.3)
  case verdict of
    WithinBound _ -> return ()
    Exceeds why -> assertFailure ("the topK p(0) query on the n-slot scene count grows faster than n^2.5 \
                                  \in the bytes it allocates (task \
                                  \topk-compiled-scene-count-query-exponential-in-slots): " ++ why)
    Unmeasurable why -> assertFailure why
  exact <- answer 10 Nothing
  pruned <- answer 10 (Just 1e-9)
  assertBool ("ten-slot p(0) at cutoff 1e-9 is " ++ show pruned ++ ", topK-off " ++ show exact)
    (abs (fst pruned - fst exact) < 1e-12 && snd pruned == snd exact)
  where
    cap = 4 * 10 ^ (9 :: Int) :: Integer
    compiled n thr = do
      prog <- either (\e -> assertFailure ("parse error: " ++ show e) >> error "unreachable") return
                (tryParseProgram "wideProductSceneTopKQueryPolynomial" (wideProductSceneSrc n))
      env <- either (\e -> assertFailure ("compile error: " ++ show e) >> error "unreachable") return
               (compile defaultCompilerConfig { topKThreshold = thr } prog)
      _ <- evaluate (length (show env))
      return (prog, env)
    query prog env n = either (\e -> error ("prob query error: " ++ show e)) probDimOf
                         (runProbC prog env [wideSceneLogits n] (VInt 0))
    queryAlloc n thr = do
      (prog, env) <- compiled n (Just thr)
      r <- try $ flip finally disableAllocationLimit $ do
        setAllocationCounter (fromInteger cap)
        enableAllocationLimit
        (p, d) <- evaluate (query prog env n)
        _ <- evaluate (p + fromIntegral d)
        remaining <- getAllocationCounter
        return (cap - toInteger remaining)
      return $ case r of
        Left AllocationLimitExceeded -> Capped (show cap ++ " bytes allocated")
        Right bytes -> Measured (fromInteger bytes)
    answer n thr = do
      (prog, env) <- compiled n thr
      res <- timeout (20 * 1000000) (evaluate (query prog env n))
      maybe (assertFailure ("the ten-slot p(0) query did not answer within 20 s (topK " ++ show thr ++ ")")
               >> error "unreachable")
            (\(p, d) -> p `seq` d `seq` return (p, d)) res

-- | Compiling a program costs about linearly in its applications of a
-- top-level helper (task noisy-operator-fold-compile-time-wall). Forward
-- chaining and the modality engine each scanned the whole program per
-- application: the witnessed-binding verdict solved the clause set afresh at
-- every call (and the rescan solver was itself quadratic), the per-invocation
-- copy rescanned every clause group per visited node, and the chain-name
-- tables were association lists. A left max fold over N digit reads, each
-- step reading @toF d_i@ twice, grew as about N^2.3 to N^2.8 in the bytes the
-- generate-only compile allocates (25 s at N = 64); it is about N^1.3 to
-- N^1.6 now. The experiment's noisy operator fold (whose @define@s copy each
-- step's operand, so the program itself doubles per step) went from no
-- compile within an hour at N = 4 to 8 s.
test_helperApplicationsCompileLinear :: TestTree
test_helperApplicationsCompileLinear = testCase "helperApplicationsCompileLinear" $ do
  verdict <- climb 2.0 [8, 16, 32] (compileAllocPoint "helperApplicationsCompileLinear" conf src)
  case verdict of
    WithinBound _ -> return ()
    Exceeds why -> assertFailure ("the generate-only compile of an N-step max fold of toF digit reads \
                                  \grows faster than N^2 in the bytes it allocates (task \
                                  \noisy-operator-fold-compile-time-wall): " ++ why)
    Unmeasurable why -> assertFailure why
  where
    src n = unlines
      [ "neural readMNist :: (Symbol -> Int) of [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]"
      , "toF v = if v == 0 then 0.0 else if v == 1 then 1.0 else if v == 2 then 2.0 else 3.0"
      , "main " ++ unwords [ "x" ++ show i | i <- [1 .. n] ]
          ++ " = draw d1 = readMNist x1 in draw s1 = toF d1 in "
          ++ concat [ "draw d" ++ show i ++ " = readMNist x" ++ show i ++ " in draw s" ++ show i
                      ++ " = if toF d" ++ show i ++ " > s" ++ show (i - 1) ++ " then toF d" ++ show i
                      ++ " else s" ++ show (i - 1) ++ " in " | i <- [2 .. n] ]
          ++ "s" ++ show n ++ " + Normal" ]
    conf = defaultCompilerConfig { noProbability = True, noIntegrate = True }

-- | A Markov chain over N marks spelled with one literal recursive call per
-- (prev, next) pair, its branch conditions comparing Uniform against a Float
-- parameter, was known-issues/markovBranchRandomRateCompileGrowth (docs task
-- markov-branch-random-rate-compile-exponential): 0.2 / 1.3 / 10 GB
-- allocated at N = 2 / 3 / 4 (slopes 4.6, 7.0), 34 s at N = 4. The per-call
-- forward-chaining scans that task noisy-operator-fold-compile-time-wall
-- removed were its cost: 0.17 / 0.55 / 1.5 GB now (slopes 2.9, 3.5), 1.4 s.
-- The program has N^2 call sites, so this is still about quadratic in its
-- size; the bound admits that and fails on the old growth.
test_markovBranchRandomRateCompilePolynomial :: TestTree
test_markovBranchRandomRateCompilePolynomial = testCase "markovBranchRandomRateCompilePolynomial" $ do
  verdict <- climb 4.0 [2, 3, 4] (compileAllocPoint "markovBranchRandomRateCompilePolynomial" defaultCompilerConfig src)
  case verdict of
    WithinBound _ -> return ()
    Exceeds why -> assertFailure ("the N-mark Markov branch chain's compile grows faster than N^4 in the \
                                  \bytes it allocates (task markov-branch-random-rate-compile-exponential): " ++ why)
    Unmeasurable why -> assertFailure why
  where
    src n = unlines
      [ "genSeq prev p = if Uniform < 0.1 then [] else "
          ++ concat [ "if prev == " ++ show k ++ " then (" ++ arms n ++ ") else " | k <- [1 .. n - 1] ]
          ++ "(" ++ arms n ++ ")"
      , "main p = genSeq 1 p" ]
    arms n = concat [ "if Uniform < p then (Normal, " ++ show j ++ ") : genSeq " ++ show j ++ " p else "
                    | j <- [1 .. n - 1 :: Int] ]
             ++ "(Normal, " ++ show n ++ ") : genSeq " ++ show n ++ " p"

-- | A record of answers over one split neural read, in N groups that share no
-- field, was known-issues/recordSharedFieldGroupsGrowth (docs task
-- answer-record-shared-fields-enumerated-jointly): every field read by two
-- slots stayed above the whole constructor and the stack enumerated them
-- jointly, 14 / 21 / 39 / 102 / 380 KB of Python at N = 2..6 (slopes 1.0,
-- 2.2, 4.3, 7.2), and N = 7 ran past 6 GB. IRCompiler's @drawStack@ now takes
-- the product over the groups: about 8 KB per group (slopes about 1). The
-- bound admits quadratic growth and fails on the old shape. From N = 2 the
-- record is over the --marginalSlots budget in N classes of three slots, so
-- it also gets 8 per-class mask factors per group (task
-- any-slots-keep-fields-shared-in-answer-group): 81 / 134 / 197 / 269 / 350
-- KB at N = 2..6. Each factor reads only its class's two fields; before the
-- unread-field split in 'SPLL.DrawSinking' it enumerated the whole record,
-- and the size grew as 2^(2N).
test_recordSharedFieldGroupsCodeSizePolynomial :: TestTree
test_recordSharedFieldGroupsCodeSizePolynomial = testCase "recordSharedFieldGroupsCodeSizePolynomial" $ do
  verdict <- climb 2.0 [2, 3, 4, 5, 6] point
  case verdict of
    WithinBound _ -> return ()
    Exceeds why -> assertFailure ("the emitted Python of N disjoint answer groups over one neural read \
                                  \grows faster than N^2 (task answer-record-shared-fields-enumerated-jointly): " ++ why)
    Unmeasurable why -> assertFailure why
  where
    conf = defaultCompilerConfig { noIntegrate = True }
    point n = do
      prog <- either (\e -> assertFailure ("parse error: " ++ show e) >> error "unreachable") return
                (tryParseProgram "recordSharedFieldGroups" (src n))
      env <- either (\e -> assertFailure ("compile error: " ++ show e) >> error "unreachable") return
               (compile conf prog)
      size <- evaluate (length (concat (SPLL.CodeGenPyTorch.generateFunctions True env)))
      return (Measured (fromIntegral size))
    src n = unlines
      [ "data Face = Face " ++ intercalate ", " [ "a" ++ show i ++ "::Bool, b" ++ show i ++ "::Bool" | i <- [1 .. n :: Int] ]
      , "data Ans = Ans " ++ intercalate ", " [ concat ["p", show i, "::Bool, q", show i, "::Bool, r", show i, "::Bool"] | i <- [1 .. n] ]
      , "neural see :: (Symbol -> Face)"
      , "main img = draw f = see img in Ans" ++ concat [ concat [" (a", show i, " f) (b", show i, " f) (a", show i, " f && b", show i, " f)"] | i <- [1 .. n] ] ]

-- | A 3x3 grid of 10-way reads whose rows and columns must be all different
-- (docs task grid-constraint-network-enumerated-jointly) compiled to nine
-- nested loops, one per read: about 10^9 terms per call, more than ten
-- minutes. Its clauses share the reads in a cycle, so IRCompiler now sums the
-- reads out by variable elimination ('ConstraintNet'): tables over at most
-- four reads, each built by one more loop. The loop nest of the probability
-- body is the static trace of the difference: 9 deep before, 5 now.
test_gridConstraintNetEliminated :: TestTree
test_gridConstraintNetEliminated = testCase "gridConstraintNetEliminated" $ do
  prog <- either (\e -> assertFailure ("parse error: " ++ show e) >> error "unreachable") return
            (tryParseProgram "gridConstraintNet" src)
  env <- either (\e -> assertFailure ("compile error: " ++ show e) >> error "unreachable") return
           (compile defaultCompilerConfig prog)
  (probExpr, _) <- maybe (assertFailure "compiled main has no probability variant" >> error "unreachable")
                     return (probFun (lookupIREnv "main" env))
  let depth = loopDepth probExpr
  assertBool ("the probability body of the 3x3 all-different grid nests " ++ show depth
              ++ " loops; variable elimination needs at most 6, the joint enumeration 9") (depth <= 6)
  where
    loopDepth :: IRExpr -> Int
    loopDepth (IRBuiltin BMap [IRLambda _ b, t]) = max (1 + loopDepth b) (loopDepth t)
    loopDepth e = maximum (0 : map loopDepth (getIRSubExprs e))
    src = unlines
      [ "neural cell :: (Symbol -> Int) of [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]"
      , "diff3 u v w = not (u == v) && not (u == w) && not (v == w)"
      , "main a b c d e f g h i ="
      , "  draw x1 = cell a in draw x2 = cell b in draw x3 = cell c in"
      , "  draw x4 = cell d in draw x5 = cell e in draw x6 = cell f in"
      , "  draw x7 = cell g in draw x8 = cell h in draw x9 = cell i in"
      , "  diff3 x1 x2 x3 && diff3 x4 x5 x6 && diff3 x7 x8 x9 &&"
      , "  diff3 x1 x4 x7 && diff3 x2 x5 x8 && diff3 x3 x6 x9" ]

-- | A list literal of N field reads of one neural read, @[x1 f, .., xN f]@,
-- was known-issues/listOfFieldReadsCompileGrowth (docs task
-- list-of-field-reads-compile-exponential): Analysis listed every cell's
-- domain, 2^N lists at the outermost, and the compile took 0.2 / 0.9 / 4.1 s
-- at N = 10 / 12 / 14, with the emitted module linear. A list cell whose
-- domain exceeds Analysis's @listDomainBound@ (10^4) is now left untagged, so
-- past N = 13 the cost stops growing. The knob sits past the bound, where the
-- old shape grows ~4x per two elements (slope about 10) and the fixed one is
-- flat; the bound admits linear growth.
test_listOfFieldReadsCompileFlat :: TestTree
test_listOfFieldReadsCompileFlat = testCase "listOfFieldReadsCompileFlat" $ do
  verdict <- climb 1.5 [14, 16, 20] (compileAllocPoint "listOfFieldReadsCompileFlat" conf src)
  case verdict of
    WithinBound _ -> return ()
    Exceeds why -> assertFailure ("compiling a list literal of N field reads of one neural read \
                                  \grows faster than N (task list-of-field-reads-compile-exponential): " ++ why)
    Unmeasurable why -> assertFailure why
  where
    conf = defaultCompilerConfig { noIntegrate = True }
    src n = unlines
      [ "data Face = Face " ++ intercalate ", " [ "x" ++ show i ++ "::Bool" | i <- [1 .. n :: Int] ]
      , "neural see :: (Symbol -> Face)"
      , "main img = draw f = see img in [" ++ intercalate ", " [ "x" ++ show i ++ " f" | i <- [1 .. n] ] ++ "]" ]

-- | The per-value veto @(t, not (t == c))@ over two V-value neural reads (docs
-- task per-value-neural-equality-unrolled-sum, formerly the known-issues pin
-- perValueGivenEqualityUnrolledSum): with @t@ known, the plan engine measured
-- P(c == t) and P(not (c == t)) as a V-term sum of one-hot reads
-- @raw[k] if k == t else 0.0@, so the per-value posterior's given step cost
-- O(V) per value, O(V^2) per token (0.28 s over V = 2000 values). They are one
-- indexed read @raw[t]@ and its complement now ('PLeafEq'). Every compiled
-- body, at -O2 and -O0, must hold no such term; the values are checked by
-- test/cases/neural/perValueVetoIndexedRead.
test_perValueVetoIndexedRead :: TestTree
test_perValueVetoIndexedRead = testGroup "perValueVetoIndexedRead"
  [ check "-O2" defaultCompilerConfig
  , check "-O0" defaultCompilerConfig { optimizerLevel = 0 }
  ]
  where
    check lbl conf = testCase lbl $ do
      prog <- either (\e -> assertFailure ("parse error: " ++ show e) >> error "unreachable") return
                (tryParseProgram "perValueVetoIndexedRead" src)
      CheckedEnv (IREnv groups _ _) <- either (\e -> assertFailure ("compile error: " ++ show e) >> error "unreachable") return
                            (compile conf prog)
      let bodies = [ (groupName g, b) | g <- groups, Just (b, _) <- [probFun g, integFun g] ]
          offenders = [ (n, c) | (n, b) <- bodies, let c = oneHot b, c > 0 ]
      assertBool "the program has probability bodies" (not (null bodies))
      assertEqual "one-hot terms (raw[k] if k == x else 0.0) per body" [] offenders
    oneHot e = (if isOneHot e then 1 else 0) + sum (map oneHot (getIRSubExprs e)) :: Int
    isOneHot e = case e of
      IRIf c (IRBuiltin BListIndex [_, IRConst (VInt _)]) (IRConst (VFloat 0.0)) -> keyTest c
      _ -> False
    keyTest c = case c of
      IRUnaryOp OpNot c' -> keyTest c'
      IROp OpEq (IRConst (VInt _)) _ -> True
      IROp OpEq _ (IRConst (VInt _)) -> True
      _ -> False
    dom = "[" ++ intercalate ", " (map show [0 .. 99 :: Int]) ++ "]"
    src = unlines
      [ "neural lm :: (Symbol -> Int) of " ++ dom
      , "neural lmAnti :: (Symbol -> Int) of " ++ dom
      , "main ctx ctxC ="
      , "  draw t = lm ctx in"
      , "  draw c = lmAnti ctxC in"
      , "  (t, not (t == c))"
      , "posterior :: Symbol -> Symbol -> (Enumerated Int, Bool)"
      , "posterior = main" ]

-- | The per-value veto spelled as an @if@ beside a guard pair, @if t == c then
-- False else (dashGuard t) && (parenGuard t)@ (docs task
-- per-value-veto-guard-pair-exceeds-python-paren-depth; corpus
-- neural/perValueVetoGuardPair): the @if@ makes the anti-model read
-- enumerable, and the sum over @c@ was one V-term loop per value of @t@,
-- O(V^2) for the per-value vector. The body reads @c@ only through @t == c@,
-- so the sum is two terms now ('pointAgreementShape'): no loop over a wide
-- domain sits inside another loop, in @main@'s point query or in the
-- per-value @posterior@. The control is branch counting, which declines the
-- rewrite and keeps the nested loop the predicate must see.
test_perValueVetoGuardPairTwoTerms :: TestTree
test_perValueVetoGuardPairTwoTerms = testCase "perValueVetoGuardPairTwoTerms" $ do
  prog <- loadCorpusProgram "perValueVetoGuardPair"
  irEnv <- either (\e -> assertFailure ("compile error: " ++ show e) >> error "unreachable") return
             (compile defaultCompilerConfig prog)
  ctlEnv <- either (\e -> assertFailure ("compile error: " ++ show e) >> error "unreachable") return
              (compile defaultCompilerConfig { countBranches = True } prog)
  let body env fn = maybe (assertFailure (fn ++ " has no probability variant") >> error "unreachable")
                          (return . fst) (probFun (lookupIREnv fn env))
  -- main's point query enumerates t, posterior loops over t's domain; each
  -- summed over c in every iteration.
  forM_ ["main", "posterior"] $ \fn -> do
    fused <- body irEnv fn
    assertBool (fn ++ ": a loop over the anti-model's domain per value of t") (not (wideLoopInsideLoop fused))
  ctl <- body ctlEnv "posterior"
  assertBool "posterior, branch-counting control: the nested loop is kept" (wideLoopInsideLoop ctl)
  where
    wideLoopInsideLoop e = case e of
      IRBuiltin BMap [IRLambda _ body, dom] -> wideLoop body || wideLoopInsideLoop dom
      _ -> any wideLoopInsideLoop (getIRSubExprs e)
    wideLoop e = case e of
      IRBuiltin BMap [_, IRBuiltin (BTensor _) vals] | length vals >= 100 -> True
      _ -> any wideLoop (getIRSubExprs e)

-- | A bare neural Int read over an explicit V-value domain, @neural lm ::
-- (Symbol -> Int) of [1, .., V]@ with @main ctx = lm ctx@, was
-- known-issues/neuralIntReadDomainCompileGrowth (docs task
-- neural-int-read-compile-quadratic-in-domain): the emitted module is linear
-- in V, but the compile allocated ~V^2 (6.2 GB at V = 4000; V = 50257 did not
-- finish in 20 min). Five walks were each quadratic down the V-deep index
-- chain or writeLogits cons: 'firstAnyExceptIR' and 'propagateRefusals'
-- collecting subterms by 'concatMap', the Python backend's per-level
-- @else: if@ to @elif@ scan, 'fitPlanToSupport''s 'elem' subset test, and
-- both text backends' String concatenation (a constant list's cons spine,
-- and every Julia expression). Python at -O2 and -O0 (where the index chain
-- stays an @indexOf@ over a V-element constant list) and Julia, each at
-- slope about 1 now, 2 before; the bound admits linear growth.
test_neuralIntReadDomainCompileLinear :: TestTree
test_neuralIntReadDomainCompileLinear = testGroup "neuralIntReadDomainCompileLinear"
  [ check "python" defaultCompilerConfig (SPLL.CodeGenPyTorch.generateFunctions True)
  , check "python -O0" defaultCompilerConfig { optimizerLevel = 0 } (SPLL.CodeGenPyTorch.generateFunctions True)
  , check "julia" defaultCompilerConfig SPLL.CodeGenJulia.generateFunctions
  ]
  where
    check lbl conf codegen = testCase lbl $ do
      verdict <- climb 1.5 [500, 1000, 2000] (compileAllocPointWith codegen "neuralIntReadDomainCompileLinear" conf src)
      case verdict of
        WithinBound _ -> return ()
        Exceeds why -> assertFailure ("compiling a bare neural Int read grows faster than its domain \
                                      \(task neural-int-read-compile-quadratic-in-domain): " ++ why)
        Unmeasurable why -> assertFailure why
    src v = unlines
      [ "neural lm :: (Symbol -> Int) of [" ++ intercalate ", " (map show [1 .. v :: Int]) ++ "]"
      , "main ctx = lm ctx" ]

-- | The bytes a compile of the program @src n@ and its Python codegen
-- allocate on this thread, under a 4 GB cap, as a 'climb' point.
compileAllocPoint :: String -> CompilerConfig -> (Int -> String) -> Int -> IO Point
compileAllocPoint = compileAllocPointWith (SPLL.CodeGenPyTorch.generateFunctions True)

-- | 'compileAllocPoint' with the given backend's codegen in place of Python's.
compileAllocPointWith :: (CheckedIR -> [String]) -> String -> CompilerConfig -> (Int -> String) -> Int -> IO Point
compileAllocPointWith codegen name conf src n = do
  prog <- either (\e -> assertFailure ("parse error: " ++ show e) >> error "unreachable") return
            (tryParseProgram name (src n))
  r <- try $ flip finally disableAllocationLimit $ do
    setAllocationCounter (fromInteger cap)
    enableAllocationLimit
    env <- either (\e -> assertFailure ("compile error: " ++ show e) >> error "unreachable") return
             (compile conf prog)
    _ <- evaluate (length (concat (codegen env)))
    remaining <- getAllocationCounter
    return (cap - toInteger remaining)
  return $ case r of
    Left AllocationLimitExceeded -> Capped (show cap ++ " bytes allocated")
    Right bytes -> Measured (fromInteger bytes)
  where
    cap = 4 * 10 ^ (9 :: Int) :: Integer

-- | A count over an n-field product scene of all-discrete objects answers a
-- point query in polynomial time (task
-- product-scene-discrete-count-enumerates-slot-patterns). Draw sinking splits
-- the draw per field, and every summand reads the entry's symbol parameter;
-- the decomposability gate counted that parameter as a shared latent, so no
-- level of the @+@ chain was tabulated and the query enumerated the C(n, k)
-- slot-hit patterns (p(n/2) cost 0.002 s at n = 2 and 1.13 s at 12, ~4x per
-- two slots, in emitted Python). The metric is the bytes one interpreted
-- p(n/2) allocates on this thread (compile excluded); a slope over 2.5, or a
-- point past the cap, is the slot-pattern enumeration being back. The n = 10
-- answer is checked against the Poisson-binomial DP.
test_productSceneDiscreteCountPolynomial :: TestTree
test_productSceneDiscreteCountPolynomial = testCase "productSceneDiscreteCountPolynomial" $ do
  verdict <- climb 2.5 [2, 4, 6, 8, 10] queryAlloc
  case verdict of
    WithinBound _ -> return ()
    Exceeds why -> assertFailure ("p(n/2) on the n-slot discrete product-scene count grows faster than \
                                  \n^2.5 in the bytes it allocates: " ++ why)
    Unmeasurable why -> assertFailure why
  (prog, env) <- compiled 10
  let (p, d) = query prog env 10
      oracle = foldl (\dist q -> zipWith (+) (map (* (1 - q)) dist ++ [0]) (0 : map (* q) dist))
                     [1] (take 10 (zipWith (*) pObj pRed)) !! 5
  assertBool ("n = 10: p(5) = " ++ show p ++ ", Poisson-binomial " ++ show oracle) (abs (p - oracle) < 1e-12)
  assertEqual "n = 10 dimension" 0 d
  where
    cap = 4 * 10 ^ (9 :: Int) :: Integer
    pObj = [0.8, 0.5, 0.9, 0.3, 0.6, 0.7, 0.4, 1.0, 0.2, 0.55] :: [Double]
    pRed = [0.25, 0.6, 0.1, 0.5, 0.4, 0.3, 0.75, 0.2, 0.9, 0.45] :: [Double]
    src :: Int -> String
    src n = unlines
      [ "data Color = Red | Blue"
      , "data Object = Nil | Obj color::Color"
      , "data Scene = Scene " ++ intercalate ", " [ "o" ++ show i ++ "::Object" | i <- [1 .. n] ]
      , "neural readScene :: (Symbol -> Scene)"
      , "hit o = case o of { Nil -> 0; Obj c -> if isRed c then 1 else 0 }"
      , "main s = draw sc = readScene s in " ++ intercalate " + " [ "hit (o" ++ show i ++ " sc)" | i <- [1 .. n] ] ]
    -- Per slot: [Nil, Obj, Red, Blue].
    logits n = VTuple (VInt 2) (VList (foldr (ListCont . VFloat) EmptyList
                 (concat (take n (zipWith (\po pr -> [1 - po, po, pr, 1 - pr]) pObj pRed)))))
    compiled n = do
      prog <- either (\e -> assertFailure ("parse error: " ++ show e) >> error "unreachable") return
                (tryParseProgram "productSceneDiscreteCountPolynomial" (src n))
      env <- either (\e -> assertFailure ("compile error: " ++ show e) >> error "unreachable") return
               (compile defaultCompilerConfig prog)
      _ <- evaluate (length (show env))
      return (prog, env)
    query prog env n = either (\e -> error ("prob query error: " ++ show e)) probDimOf
                         (runProbC prog env [logits n] (VInt (n `div` 2)))
    queryAlloc n = do
      (prog, env) <- compiled n
      r <- try $ flip finally disableAllocationLimit $ do
        setAllocationCounter (fromInteger cap)
        enableAllocationLimit
        (p, d) <- evaluate (query prog env n)
        _ <- evaluate (p + fromIntegral d)
        remaining <- getAllocationCounter
        return (cap - toInteger remaining)
      return $ case r of
        Left AllocationLimitExceeded -> Capped (show cap ++ " bytes allocated")
        Right bytes -> Measured (fromInteger bytes)

-- | A Gaussian observation of a product of K digit reads costs one term per
-- digit cell (task noisy-observation-mixes-over-result-value-domain). The
-- mixed enumerate-and-shift equation looped over the product's value domain
-- (37 values at K = 2, 101 at K = 3) and re-enumerated the digits inside each
-- value, so adding a read multiplied the query by ~100 (0.06 s to 7.4 s of
-- emitted Python from K = 2 to 3); summed per cell it multiplies by ~10, the
-- read's domain. The metric is the bytes one interpreted query allocates on
-- this thread (compile excluded); a step over 2.5x the domain size, or a point
-- past the cap, is the value axis being back. The K = 3 answer is checked
-- against the brute-force sum.
test_noisyProductOfReadsPerCell :: TestTree
test_noisyProductOfReadsPerCell = testCase "noisyProductOfReadsPerCell" $ do
  points <- mapM (\k -> (,) k <$> queryAlloc k) [1, 2, 3 :: Int]
  let measured = [ (k, b) | (k, Right b) <- points ]
      capped = [ k | (k, Left _) <- points ]
      ratios = zipWith (\(_, b1) (k2, b2) -> (k2, fromInteger b2 / fromInteger b1 :: Double)) measured (drop 1 measured)
      table = intercalate ", " [ show k ++ " -> " ++ either id show b | (k, b) <- points ]
  assertBool ("a query hit the allocation cap at K = " ++ show capped ++ " (" ++ table ++ ")") (null capped)
  forM_ ratios $ \(k, r) ->
    assertBool ("adding read " ++ show k ++ " multiplied the query's allocation by " ++ show r
                ++ ", more than 2.5x the 10-value domain: the value-domain mixture is back (" ++ table ++ ")")
      (r <= 25)
  (prog, env) <- compiled 3
  let (p, d) = query prog env 3
      oracle = sum [ product (zipWith (!!) probs [x, y, z])
                       * normalPdf ((y0 - fromIntegral (x * y * z)) / 0.5) / 0.5
                   | x <- [0 .. 9], y <- [0 .. 9], z <- [0 .. 9 :: Int] ]
  assertBool ("K = 3: p = " ++ show p ++ ", brute force " ++ show oracle) (abs (p - oracle) < 1e-12 * max 1 oracle)
  assertEqual "K = 3 dimension" 1 d
  where
    y0 = 20.3 :: Double
    cap = 4 * 10 ^ (9 :: Int) :: Integer
    probs = [ [ fromIntegral (1 + (i * 7 + j * 3) `mod` 5) / 30 | j <- [0 .. 9 :: Int] ] | i <- [0 .. 2 :: Int] ]
    normalPdf u = exp (-0.5 * u * u) / sqrt (2 * pi)
    src :: Int -> String
    src k = unlines
      [ "neural readMNist :: (Symbol -> Int) of [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]"
      , "toF v = " ++ concatMap (\i -> "if v == " ++ show i ++ " then " ++ show i ++ ".0 else ") [0 .. 8 :: Int] ++ "9.0"
      , "main " ++ unwords [ "a" ++ show i | i <- [1 .. k] ] ++ " = "
          ++ concatMap (\i -> "draw x" ++ show i ++ " = readMNist a" ++ show i ++ " in ") [1 .. k]
          ++ intercalate " * " [ "(toF x" ++ show i ++ ")" | i <- [1 .. k] ] ++ " + Normal * 0.5"
      ]
    compiled k = do
      prog <- either (\e -> assertFailure ("parse error: " ++ show e) >> error "unreachable") return
                (tryParseProgram "noisyProductOfReadsPerCell" (src k))
      env <- either (\e -> assertFailure ("compile error: " ++ show e) >> error "unreachable") return
               (compile defaultCompilerConfig prog)
      _ <- evaluate (length (show env))
      return (prog, env)
    -- Each read's probabilities sum to 1: 1+2+3+4+5 twice over, /30.
    logits k = [ VTuple (VInt 2) (VList (foldr (ListCont . VFloat) EmptyList ps)) | ps <- take k probs ]
    query prog env k = either (\e -> error ("prob query error: " ++ show e)) probDimOf
                         (runProbC prog env (logits k) (VFloat y0))
    queryAlloc k = do
      (prog, env) <- compiled k
      r <- try $ flip finally disableAllocationLimit $ do
        setAllocationCounter (fromInteger cap)
        enableAllocationLimit
        (p, d) <- evaluate (query prog env k)
        _ <- evaluate (p + fromIntegral d)
        remaining <- getAllocationCounter
        return (cap - toInteger remaining)
      return $ case r of
        Left AllocationLimitExceeded -> Left (show cap ++ " bytes (cap)")
        Right bytes -> Right bytes

-- | Network logits for 'wideProductSceneSrc' @n@: the per-slot layout and
-- probabilities of 'test_wideProductSceneAccessorCompilesFast', as one
-- envelope for the scene network.
wideSceneLogits :: Int -> IRValue
wideSceneLogits n = VTuple (VInt 2) (VList (foldr (ListCont . VFloat) EmptyList (concat (take n perSlot))))
  where
    perSlot = zipWith objLogits [0.8, 0.5, 0.9, 0.3, 0.6, 0.7, 0.4, 1.0, 0.2, 0.55]
                                [0.25, 0.6, 0.1, 0.5, 0.4, 0.3, 0.75, 0.2, 0.9, 0.45]
    objLogits po pr = [1 - po, po, 0.2, 0.3, 0.5, pr] ++ replicate 7 ((1 - pr) / 7)

test_wideTupleCompilesFast :: TestTree
test_wideTupleCompilesFast = testCase "wideTupleCompilesFast" $ do
  let n = 8 :: Int
      src = "main = " ++ foldr1 (\a b -> "(" ++ a ++ ", " ++ b ++ ")") (replicate n "Uniform < 0.5")
      query = foldr1 VTuple (replicate n (VBool True))
      expected = 0.5 ^^ n
  prog <- case tryParseProgram "wideTupleCompilesFast" src of
    Left err -> assertFailure ("parse error: " ++ show err)
    Right p  -> return p
  let compiled = either (\e -> error ("compile error: " ++ show e)) id (compile defaultCompilerConfig prog)
  result <- timeout (10 * 1000000) (evaluate (probDimOf' (runProbC prog compiled [] query)))
  case result of
    Nothing -> assertFailure
      ("compiling and querying a " ++ show n ++ "-slot tuple of coin flips did not finish \
       \within 10s -- the exponential-in-arity wall of task \
       \tuple-probability-exponential-in-arity is back")
    Just (p, d) -> do
      assertBool ("probability " ++ show p ++ " does not match " ++ show expected)
        (abs (p - expected) < 1e-12)
      assertEqual "dimension" 0 d
  where
    probDimOf' (Left e)  = error ("prob query error: " ++ show e)
    probDimOf' (Right v) = let (p, d) = probDimOf v in p `seq` d `seq` (p, d)

-- | Milestone-4 value-grouped DP acceptance: a counting fold compared against
-- a deterministic bound compiles to polynomially-sized IR. At milestone 2 the
-- fold enumerated 2^depth (value, world) pairs, so the IR grew exponentially;
-- the value DP collapses same-count worlds into one measured mass per count,
-- keeping the IR O(depth^2). We measure IR size as the length of the shown IR
-- (the same node-count proxy the orthant-refusal test uses) at depth 10 and
-- depth 30: a 2^depth blow-up would put depth 30 astronomically above depth 10
-- (ratio ~2^20), whereas the DP keeps the ratio a small polynomial factor. The
-- test completing at all also proves depth 30 does not hang or OOM.
test_planEnumM4Polynomial :: TestTree
test_planEnumM4Polynomial = testCase "planEnumM4Polynomial" $ do
  let prog d = unlines
        [ "data Color = Red | Green | Blue"
        , "data Object = NoObj | Obj color::Color"
        , "data Scene = Empty | SCons obj::Object, rest::Scene depth " ++ show d
        , "neural readScene :: (Symbol -> Scene)"
        , "numRed s = case s of { Empty -> 0.0; SCons o r -> (case o of { Obj c -> if isRed c then 1.0 else 0.0; NoObj -> 0.0 }) + numRed r }"
        , "main sym = draw scene = readScene sym in if numRed scene > 1.5 then 1 else 0"
        ]
  let sizeAt :: Int -> IO Int
      sizeAt d = case tryParseProgram "m4" (prog d) of
        Left e  -> assertFailure ("parse error at depth " ++ show d ++ ": " ++ show e)
        -- Budget 0: the plan engine's growth is what is pinned (see test_planFoldDisjunctionPolynomial).
        Right p -> case compile noMaterializationConfig p of
          Left e   -> assertFailure ("compile error at depth " ++ show d ++ ": " ++ show e)
          Right ir -> return (length (show ir))
  s10 <- sizeAt 10
  s30 <- sizeAt 30
  assertBool ("depth-30 counting-fold IR is not polynomially bounded (2^depth would give a ~10^6 ratio): s10="
              ++ show s10 ++ " s30=" ++ show s30 ++ " ratio=" ++ show (fromIntegral s30 / fromIntegral s10 :: Double))
    (s30 < 30 * s10)

-- | N nested ifs, each conditioned on a noisy read of one enumerated latent
-- (@if (if Uniform < 0.1 then not b else b) then .. else False@), at
-- materialization budget 0, where the dense arm is declined and the
-- set-witness engine inverts the body (task
-- budget-zero-exponential-in-nested-enum-ifs). Each level crossed its
-- condition's worlds with its arm's, so the world list doubled per level over
-- a Boolean @b@ with two distinct sets: 4x per level in compile time, N = 8
-- took over a minute. 'groupWorlds' merges same-set worlds by mixing their
-- factors, and the chain is linear. Pinned as the -O0 IR growth from N = 3 to
-- N = 6: under 5x now, about 27x before.
test_setWitnessNoisyIfChainPolynomial :: TestTree
test_setWitnessNoisyIfChainPolynomial = testCase "setWitnessNoisyIfChainPolynomial" $ do
  let prog n =
        let cond = "(if Uniform < 0.1 then (not b) else b)"
            chain = iterate (\e -> "(if " ++ cond ++ " then " ++ e ++ " else False)") "True" !! n
        in "main = draw b = Uniform < 0.5 in " ++ chain
      cfg = noMaterializationConfig { optimizerLevel = 0, noIntegrate = True }
      sizeAt :: Int -> IO Int
      sizeAt n = case tryParseProgram "noisyIfChain" (prog n) of
        Left e  -> assertFailure ("parse error at N = " ++ show n ++ ": " ++ show e)
        Right p -> case compile cfg p of
          Left e   -> assertFailure ("compile error at N = " ++ show n ++ ": " ++ show e)
          Right ir -> return (length (show ir))
  s3 <- sizeAt 3
  s6 <- sizeAt 6
  assertBool ("budget-0 noisy if chain IR is not polynomially bounded (2^N worlds gave ~27x): s3="
              ++ show s3 ++ " s6=" ++ show s6 ++ " ratio=" ++ show (fromIntegral s6 / fromIntegral s3 :: Double))
    (s6 < 5 * s3)

-- | A flat `+` chain counting over the fields of a PRODUCT scene (task
-- plan-flat-sum-over-product-exponential). Each summand reads a disjoint field,
-- so the value grouping stays on for all of them and the count is a
-- Poisson-binomial DP. It used to be turned off by the mere presence of a
-- second reader of the scene, and the traversal enumerated one world per joint
-- outcome -- 3^N: 70 KB of Python at N = 4, 8.7 GB of compiler RSS at N = 8.
-- The pair (4, 7) is chosen to fail in seconds (~27x) rather than OOM if that
-- regresses; grouped, the growth is well under 2x.
test_planFlatSumOverProductPolynomial :: TestTree
test_planFlatSumOverProductPolynomial = testCase "planFlatSumOverProductPolynomial" $ do
  let prog n = unlines
        [ "data Object = NoObj | Obj x::Float"
        , "data Scene = Scene " ++ intercalate ", " [ "o" ++ show i ++ "::Object" | i <- [1 .. n :: Int] ]
        , "neural readScene :: (Symbol -> Scene)"
        , "g o = case o of { NoObj -> 0; Obj p -> if p > 0.5 then 1 else 0 }"
        , "main s = draw sc = readScene s in " ++ intercalate " + " [ "g (o" ++ show i ++ " sc)" | i <- [1 .. n] ]
        ]
  let sizeAt :: Int -> IO Int
      sizeAt n = case tryParseProgram "flatsum" (prog n) of
        Left e  -> assertFailure ("parse error at N = " ++ show n ++ ": " ++ show e)
        -- Budget 0: the plan engine's growth is what is pinned (see test_planFoldDisjunctionPolynomial).
        Right p -> case compile noMaterializationConfig p of
          Left e   -> assertFailure ("compile error at N = " ++ show n ++ ": " ++ show e)
          Right ir -> return (length (show ir))
  s4 <- sizeAt 4
  s7 <- sizeAt 7
  assertBool ("N=7 flat-sum IR is growing at the ungrouped (3^N) rate: s4="
              ++ show s4 ++ " s7=" ++ show s7 ++ " ratio=" ++ show (fromIntegral s7 / fromIntegral s4 :: Double))
    (s7 < 3 * s4)

-- | A count over the slots of a product scene as the GUARD of a scene-valued
-- edit (task scene-count-conditional-edit-exponential): "if at least two
-- objects are metal, make every metal object rubber". Each branch observes
-- every slot, so before the fix the branch worlds clashed with the count's
-- value groups, the traversal reran ungrouped, and the module grew ~4x per
-- slot (2.0 MB at N = 6, 2 GB OOM at 10). The branch observation is now kept
-- factored per slot and absorbed into that slot's summand before the count is
-- grouped -- a DP over (slot, count so far), O(N^2) in size. A point
-- observation of the bare scene (the else branch) is likewise summed per slot
-- instead of crossed (2^N worlds before). Ungrouped, (4, 7) is ~40x; grouped
-- it is under 2x.
test_sceneCountConditionalEditPolynomial :: TestTree
test_sceneCountConditionalEditPolynomial = testCase "sceneCountConditionalEditPolynomial" $ do
  let prog n = unlines
        [ "data Mat = Rubber | Metal"
        , "data Size = Small | Large"
        , "data Object = Nil | Obj mat::Mat, size::Size"
        , "data Scene = Scene " ++ intercalate ", " [ "o" ++ show i ++ "::Object" | i <- [1 .. n :: Int] ]
        , "neural readScene :: (Symbol -> Scene)"
        , "metal o = case o of { Obj m _ -> if isMetal m then 1 else 0; Nil -> 0 }"
        , "soften o = case o of { Obj m z -> if isMetal m then Obj Rubber z else o; Nil -> o }"
        , "main sym = draw sc = readScene sym in if (" ++ intercalate " + " [ "metal (o" ++ show i ++ " sc)" | i <- [1 .. n] ]
            ++ ") > 1 then Scene" ++ concat [ " (soften (o" ++ show i ++ " sc))" | i <- [1 .. n] ] ++ " else sc"
        ]
  let sizeAt :: Int -> IO Int
      sizeAt n = case tryParseProgram "countedit" (prog n) of
        Left e  -> assertFailure ("parse error at N = " ++ show n ++ ": " ++ show e)
        -- Budget 0: the plan engine's growth is what is pinned (see test_planFoldDisjunctionPolynomial).
        Right p -> case compile noMaterializationConfig p of
          Left e   -> assertFailure ("compile error at N = " ++ show n ++ ": " ++ show e)
          Right ir -> return (length (show ir))
  s4 <- sizeAt 4
  s7 <- sizeAt 7
  assertBool ("N=7 count-guarded scene edit IR is growing exponentially: s4="
              ++ show s4 ++ " s7=" ++ show s7 ++ " ratio=" ++ show (fromIntegral s7 / fromIntegral s4 :: Double))
    (s7 < 3 * s4)

-- | 'test_sceneCountConditionalEditPolynomial' with a per-object step that
-- composes two helpers, @step o = shrink (soften o)@ (task
-- count-conditional-composed-helper-edit-loses-probability). @shrink@'s
-- argument is an object-valued helper result, which the plan engine could not
-- enumerate ("unsupported node in plan value enumeration: InjF Obj"), so main
-- had no probability at budget 0 and the default compile fell back to dense
-- enumeration of the whole scene (OOM at 4 CLEVR slots). The call is now
-- split on the object's values. Pins that main has a probability function and
-- that its size stays polynomial in the slot count.
test_sceneCountComposedHelperEditPolynomial :: TestTree
test_sceneCountComposedHelperEditPolynomial = testCase "sceneCountComposedHelperEditPolynomial" $ do
  let prog n = unlines
        [ "data Shape = Cube | Sphere"
        , "data Size = Small | Large"
        , "data Mat = Rubber | Metal"
        , "data Object = Nil | Obj shape::Shape, size::Size, mat::Mat"
        , "data Scene = Scene " ++ intercalate ", " [ "o" ++ show i ++ "::Object" | i <- [1 .. n :: Int] ]
        , "neural readScene :: (Symbol -> Scene)"
        , "withSize s o = case o of { Obj h _ m -> Obj h s m; Nil -> Nil }"
        , "withMat m o = case o of { Obj h z _ -> Obj h z m; Nil -> Nil }"
        , "isMetalObj o = case o of { Obj _ _ m -> isMetal m; Nil -> False }"
        , "metal o = if isMetalObj o then 1 else 0"
        , "soften o = case o of { Obj _ z _ -> if isMetalObj o then (if isLarge z then withMat Rubber o else o) else o; Nil -> o }"
        , "shrink o = case o of { Obj h z _ -> if isSphere h then (if isLarge z then withSize Small o else o) else o; Nil -> o }"
        , "step o = shrink (soften o)"
        , "main sym = draw sc = readScene sym in if (" ++ intercalate " + " [ "metal (o" ++ show i ++ " sc)" | i <- [1 .. n] ]
            ++ ") > 1 then Scene" ++ concat [ " (step (o" ++ show i ++ " sc))" | i <- [1 .. n] ] ++ " else sc"
        ]
  let sizeAt :: Int -> IO Int
      sizeAt n = case tryParseProgram "composededit" (prog n) of
        Left e  -> assertFailure ("parse error at N = " ++ show n ++ ": " ++ show e)
        -- Budget 0: the plan engine's growth is what is pinned (see test_planFoldDisjunctionPolynomial).
        Right p -> case compile noMaterializationConfig p of
          Left e   -> assertFailure ("compile error at N = " ++ show n ++ ": " ++ show e)
          Right ir -> case probFun (lookupIREnv "main" ir) of
            Nothing -> assertFailure ("main has no probability function at N = " ++ show n)
            Just _  -> return (length (show ir))
  s4 <- sizeAt 4
  s7 <- sizeAt 7
  assertBool ("N=7 composed-helper count-guarded scene edit IR is growing exponentially: s4="
              ++ show s4 ++ " s7=" ++ show s7 ++ " ratio=" ++ show (fromIntegral s7 / fromIntegral s4 :: Double))
    (s7 < 3 * s4)

-- | A pattern of N elements on a drawn list reads the list 2N times, and the set-witness
-- engine puts the reads' witnesses together pairwise. The unoptimized code grew ~4x per
-- element, and the compile with it, until the merge folded the wildcard tests that the
-- witnesses' form decides (tasks drawn-list-pattern-code-exponential-in-length,
-- no-partial-functions-total-adt-accessors). It is now below N^4.
test_drawnListPatternPolynomial :: TestTree
test_drawnListPatternPolynomial = testCase "drawnListPatternPolynomial" $ do
  let prog n = "main = draw xs = [" ++ intercalate ", " (replicate n "Normal") ++ "] in case xs of { ["
        ++ intercalate ", " [ "x" ++ show i | i <- [1 .. n] ] ++ "] -> x1; _ -> 0.0 }"
      sizeAt :: Int -> IO Int
      sizeAt n = do
        p <- parseOrFailSrc (prog n)
        env <- either (\e -> assertFailure ("compile error at N = " ++ show n ++ ": " ++ show e)) return
                 (compile defaultCompilerConfig { optimizerLevel = 0, noIntegrate = True } p)
        return (length (concat (SPLL.CodeGenPyTorch.generateFunctions True env)))
  s2 <- sizeAt 2
  s4 <- sizeAt 4
  assertBool ("the code of a list pattern grows exponentially: s2=" ++ show s2 ++ " s4=" ++ show s4) (s4 < 16 * s2)

-- | A drawn 2-slot scene of CLEVR objects, @1 + 12c@ values each (c colours),
-- under the cross-slot conditional edit of
-- @neural/crossSlotConditionalSceneEditExceedsParserNesting@. The dense path
-- summed over the scene domain as one literal list of its @(1 + 12c)^2@
-- constants, once per enumerating variant: 276 / 783 / 2760 KB of Python at
-- 25 / 49 / 97 values per object (slopes 1.6, 1.8 in the object width), 93% of
-- it the literal (task product-domain-enumerated-as-literal-cross-product, was
-- known-issues/sceneProductDomainEmittedAsLiteral). 'SPLL.Semiring.enumReduceNode'
-- now sums a wide product domain factor by factor, so the domain text is
-- O(|object|), not O(|object|^2). The bound admits linear growth in the object
-- width and fails on the quadratic literal.
test_sceneProductDomainCodeSizeLinear :: TestTree
test_sceneProductDomainCodeSizeLinear = testCase "sceneProductDomainCodeSizeLinear" $ do
  verdict <- climb 1.25 [25, 49, 97] point
  case verdict of
    WithinBound _ -> return ()
    Exceeds why -> assertFailure ("the emitted Python of a drawn 2-slot scene grows faster than linearly in \
                                  \the object width: the scene domain is emitted as its literal cross \
                                  \product again (task product-domain-enumerated-as-literal-cross-product): " ++ why)
    Unmeasurable why -> assertFailure why
  where
    point values = do
      let colours = (values - 1) `div` 12
      prog <- either (\e -> assertFailure ("parse error: " ++ show e) >> error "unreachable") return
                (tryParseProgram "sceneProductDomain" (src colours))
      env <- either (\e -> assertFailure ("compile error: " ++ show e) >> error "unreachable") return
               (compile defaultCompilerConfig prog)
      size <- evaluate (length (concat (SPLL.CodeGenPyTorch.generateFunctions True env)))
      return (Measured (fromIntegral size))
    src c = unlines
      [ "data Shape = Cube | Sphere | Cylinder"
      , "data Size = Small | Large"
      , "data Color = " ++ intercalate " | " [ "C" ++ show i | i <- [1 .. c :: Int] ]
      , "data Material = Rubber | Metal"
      , "data Object = Nil | Obj shape::Shape, size::Size, color::Color, material::Material"
      , "data Scene = Scene ob1::Object, ob2::Object"
      , "neural extractCLEVR :: (Symbol -> Scene)"
      , "main sym = draw sc = extractCLEVR sym in (Scene (ob1 sc) (case ob1 sc of { Obj _ _ _ m -> if isMetal m \
        \then (case ob2 sc of { Obj s z c _ -> Obj s z c Rubber; Nil -> ob2 sc }) \
        \else ob2 sc; Nil -> ob2 sc }))" ]

-- | The same drawn 2-slot scene: the inner draw's measure, tabulated ahead of
-- its loop inside the enumeration over the first object
-- ('SPLL.IRCompiler.Enumerate.drawMeasureTable'), was one let-bound network
-- readout per object value (97) and a 97-deep if-chain at the read, 158 KB
-- of scalar Python. It is now one readout mapped over the domain and read by
-- index ('SPLL.IRCompiler.Materialize.GatherTable'), 121 KB (task
-- materialized-object-marginal-read-per-value). The readout calls are
-- counted: 99 before, 3 after.
test_objectMeasureTableReadByGather :: TestTree
test_objectMeasureTableReadByGather = testCase "objectMeasureTableReadByGather" $ do
  prog <- either (\e -> assertFailure ("parse error: " ++ show e) >> error "unreachable") return
            (tryParseProgram "objectMeasureGather" src)
  env <- either (\e -> assertFailure ("compile error: " ++ show e) >> error "unreachable") return
           (compile defaultCompilerConfig prog)
  let py = concat (SPLL.CodeGenPyTorch.generateFunctions True env)
      readouts = countOcc "extractCLEVR_auto.forward(" py
  assertBool ("the drawn object's measure is read per value again: " ++ show readouts
              ++ " network readouts in the emitted Python (3 when tabulated by gather)")
    (readouts <= 10)
  where
    countOcc pat str = length (filter (isPrefixOf pat) (tails str))
    src = unlines
      [ "data Shape = Cube | Sphere | Cylinder"
      , "data Size = Small | Large"
      , "data Color = Red | Blue | Green | Yellow | Grey | Brown | Cyan | Purple"
      , "data Material = Rubber | Metal"
      , "data Object = Nil | Obj shape::Shape, size::Size, color::Color, material::Material"
      , "data Scene = Scene ob1::Object, ob2::Object"
      , "neural extractCLEVR :: (Symbol -> Scene)"
      , "main sym = draw sc = extractCLEVR sym in (Scene (ob1 sc) (case ob1 sc of { Obj _ _ _ m -> if isMetal m \
        \then (case ob2 sc of { Obj s z c _ -> Obj s z c Rubber; Nil -> ob2 sc }) \
        \else ob2 sc; Nil -> ob2 sc }))" ]

-- | 'test_sceneCountConditionalEditPolynomial' with the count threaded
-- through a saturating accumulator, @bump (bump 0 (o1 sc)) (o2 sc) .. > 1@
-- (task saturating-count-conditional-edit-exponential). There are no separate
-- summands to absorb the branch observation into, so each slot's conjuncts
-- clashed with the accumulator's groups and the traversal reran ungrouped; and
-- the accumulator's let-bound @c > 1@ did not fold, so its values never
-- grouped at all (705 KB of Python at N = 2, 13 MB at 3). Now the conjuncts are
-- absorbed into the call reading their slot, per accumulator value: linear,
-- ~37 KB per slot. The pair (4, 7) fails in seconds if that regresses.
test_sceneSaturatingCountEditPolynomial :: TestTree
test_sceneSaturatingCountEditPolynomial = testCase "sceneSaturatingCountEditPolynomial" $ do
  let prog n = unlines
        [ "data Mat = Rubber | Metal"
        , "data Size = Small | Large"
        , "data Object = Nil | Obj mat::Mat, size::Size"
        , "data Scene = Scene " ++ intercalate ", " [ "o" ++ show i ++ "::Object" | i <- [1 .. n :: Int] ]
        , "neural readScene :: (Symbol -> Scene)"
        , "isMetalObj o = case o of { Obj m _ -> isMetal m; Nil -> False }"
        , "bump c o = if isMetalObj o then (if c > 1 then 2 else c + 1) else c"
        , "soften o = case o of { Obj m z -> if isMetal m then Obj Rubber z else o; Nil -> o }"
        , "main sym = draw sc = readScene sym in if ("
            ++ foldl (\acc i -> "bump (" ++ acc ++ ") (o" ++ show i ++ " sc)") "0" [1 .. n]
            ++ ") > 1 then Scene" ++ concat [ " (soften (o" ++ show i ++ " sc))" | i <- [1 .. n] ] ++ " else sc"
        ]
  let sizeAt :: Int -> IO Int
      sizeAt n = case tryParseProgram "saturatingedit" (prog n) of
        Left e  -> assertFailure ("parse error at N = " ++ show n ++ ": " ++ show e)
        -- Budget 0: the plan engine's growth is what is pinned (see test_planFoldDisjunctionPolynomial).
        Right p -> case compile noMaterializationConfig p of
          Left e   -> assertFailure ("compile error at N = " ++ show n ++ ": " ++ show e)
          Right ir -> return (length (show ir))
  s4 <- sizeAt 4
  s7 <- sizeAt 7
  assertBool ("N=7 saturating-count-guarded scene edit IR is growing exponentially: s4="
              ++ show s4 ++ " s7=" ++ show s7 ++ " ratio=" ++ show (fromIntegral s7 / fromIntegral s4 :: Double))
    (s7 < 3 * s4)

-- | A count fold over a recursive scene whose summand tests one field under
-- two branches of another field's test (task
-- count-fold-field-tested-in-two-branches-exponential), in both spellings: a
-- nested if, whose else branch's value group baked @color@ under the outer
-- @isBlue (color o)@ test, and Bool helpers summed by @+@, where @isA@'s
-- False group baked the @color@ that @isT@ reads. Either clash reran the
-- whole traversal ungrouped, ~6x per level (1.1 MB of Python at depth 4, a
-- timeout at 5). Now only the colliding branch or operand is ungrouped, and
-- the fold is linear (~1.3x from 2 to 4). The pair (2, 4) fails in seconds if
-- that regresses.
test_countFoldFieldTestedInTwoBranchesPolynomial :: TestTree
test_countFoldFieldTestedInTwoBranchesPolynomial = testCase "countFoldFieldTestedInTwoBranchesPolynomial" $ do
  let nested n = unlines
        [ "data Color = Red | Blue | Green"
        , "data XB = X0 | X1 | X2 | X3"
        , "data Object = Nil | Obj color::Color, xb::XB"
        , "data Scene = Empty | SCons obj::Object, rest::Scene depth " ++ show (n :: Int)
        , "neural readScene :: (Symbol -> Scene)"
        , "hit o = case o of { Nil -> 0; Obj c x -> if isBlue c then (if isX2 x then 1 else 0) else (if isRed c then (if isX0 x then 1 else 0) else 0) }"
        , "num s = case s of { Empty -> 0; SCons o r -> hit o + num r }"
        , "main sym = draw sc = readScene sym in num sc"
        ]
      helpers n = unlines
        [ "data Color = Red | Blue | Green"
        , "data Shape = Cube | Sphere"
        , "data Object = Nil | Obj color::Color, shape::Shape"
        , "data Scene = Empty | SCons obj::Object, rest::Scene depth " ++ show (n :: Int)
        , "neural readScene :: (Symbol -> Scene)"
        , "isA o = case o of { Obj c s -> if isBlue c then isCube s else False; Nil -> False }"
        , "isT o = case o of { Obj c _ -> isRed c; Nil -> False }"
        , "hit o = if isNil o then 0 else (if isA o then 1 else 0) + (if isT o then 1 else 0)"
        , "num s = case s of { Empty -> 0; SCons o r -> hit o + num r }"
        , "main sym = draw sc = readScene sym in num sc"
        ]
  let sizeAt :: String -> (Int -> String) -> Int -> IO Int
      sizeAt name prog n = case tryParseProgram name (prog n) of
        Left e  -> assertFailure ("parse error (" ++ name ++ ") at depth " ++ show n ++ ": " ++ show e)
        -- Budget 0: the plan engine's growth is what is pinned (see test_planFoldDisjunctionPolynomial).
        Right p -> case compile noMaterializationConfig p of
          Left e   -> assertFailure ("compile error (" ++ name ++ ") at depth " ++ show n ++ ": " ++ show e)
          Right ir -> return (length (show ir))
  forM_ [("nested", nested), ("helpers", helpers)] $ \(name, prog) -> do
    s2 <- sizeAt name prog 2
    s4 <- sizeAt name prog 4
    assertBool ("depth-4 count fold (" ++ name ++ ") is growing at the ungrouped rate: s2="
                ++ show s2 ++ " s4=" ++ show s4 ++ " ratio=" ++ show (fromIntegral s4 / fromIntegral s2 :: Double))
      (s4 < 2 * s2)

-- | A per-slot edit rebuilding an N-slot product scene whose objects carry a
-- Float leaf (task scene-float-passthrough-edit-exponential). Every field of
-- the rebuilt Scene has several worlds, some with a point density, which the
-- value DP cannot merge, so the constructor's cross product of field worlds
-- was c^N: 73 KB of Python at N = 3, 643 KB at N = 5, N = 6 over 60 s.
-- 'planFieldProduct' measures each field once (~1.3x from 3 to 5). The pair
-- (3, 5) fails in seconds (~9x) if that regresses.
test_planSceneFloatPassthroughPolynomial :: TestTree
test_planSceneFloatPassthroughPolynomial = testCase "planSceneFloatPassthroughPolynomial" $ do
  let prog n = unlines
        [ "data Color = Red | Green"
        , "data Object = Nil | Obj color::Color, px::Float"
        , "data Scene = Scene " ++ intercalate ", " [ "o" ++ show i ++ "::Object" | i <- [1 .. n :: Int] ]
        , "neural readScene :: (Symbol -> Scene)"
        , "recolor o = case o of { Obj c x -> if isRed c then Obj Green x else o; Nil -> o }"
        , "main sym = draw sc = readScene sym in Scene" ++ concat [ " (recolor (o" ++ show i ++ " sc))" | i <- [1 .. n] ]
        ]
  let sizeAt :: Int -> IO Int
      sizeAt n = case tryParseProgram "scenepassthrough" (prog n) of
        Left e  -> assertFailure ("parse error at N = " ++ show n ++ ": " ++ show e)
        Right p -> case compile noMaterializationConfig p of
          Left e   -> assertFailure ("compile error at N = " ++ show n ++ ": " ++ show e)
          Right ir -> return (length (show ir))
  s3 <- sizeAt 3
  s5 <- sizeAt 5
  assertBool ("N=5 scene rebuild IR is growing at the cross-product (c^N) rate: s3="
              ++ show s3 ++ " s5=" ++ show s5 ++ " ratio=" ++ show (fromIntegral s5 / fromIntegral s3 :: Double))
    (s5 < 2 * s3)

-- | The same value-grouped DP acceptance, on the BOOL path ('planGroupBool').
-- A recursive Bool predicate reaches its recursive call through one disjoint
-- world per @Object@ constructor (here: @obj@ is @NoObj@, or it is @Obj@ with a
-- non-Red colour), so before grouping the polarity world sets multiplied by
-- the constructor count at every level -- measured at 2.0x per level for a
-- 2-constructor Object and 3.0x for a 3-constructor one. Grouping collapses
-- each polarity into one summed mass per level, restoring the distributive
-- law. Same size proxy and same depth pair as 'test_planEnumM4Polynomial'.
--
-- Note this predicate is deliberately the Bool twin of the M4 counting fold
-- above: same data declarations, same per-level branch structure, but the
-- result is a Bool rather than a counted value, so it routes through
-- 'planInvertBool'/'planSpecializeBool' instead of 'planEnumValues'.
--
-- The depth pair is 8/12 rather than M4's 10/30 ON PURPOSE. Measured on this
-- program, the ungrouped Bool path costs 57 s and 36 MB of emitted code at
-- depth 12 and exceeds a 6 GB cap at depth 16 -- so at M4's depth 30 a
-- regression would OOM-kill the whole test process (it did, when this test
-- was first written that way) and take every other test's result with it.
-- At 8/12 a regression instead fails red in about a minute. The margin is
-- still wide: measured emitted-code ratio is 1.44x grouped against 23x
-- ungrouped, so the 6x threshold has ~4x headroom on both sides.
test_planEnumBoolCtorPolynomial :: TestTree
test_planEnumBoolCtorPolynomial = testCase "planEnumBoolCtorPolynomial" $ do
  let prog d = unlines
        [ "data Color = Red | Green | Blue"
        , "data Object = NoObj | Obj color::Color"
        , "data Scene = Empty | SCons obj::Object, rest::Scene depth " ++ show d
        , "neural readScene :: (Symbol -> Scene)"
        , "existsRed s = case s of { Empty -> False; SCons o r -> case o of { Obj c -> if isRed c then True else existsRed r; NoObj -> existsRed r } }"
        , "main sym = draw scene = readScene sym in if existsRed scene then 1 else 0"
        ]
  let sizeAt :: Int -> IO Int
      sizeAt d = case tryParseProgram "boolctor" (prog d) of
        Left e  -> assertFailure ("parse error at depth " ++ show d ++ ": " ++ show e)
        -- Budget 0: the plan engine's growth is what is pinned (see test_planFoldDisjunctionPolynomial).
        Right p -> case compile noMaterializationConfig p of
          Left e   -> assertFailure ("compile error at depth " ++ show d ++ ": " ++ show e)
          Right ir -> return (length (show ir))
  s8  <- sizeAt 8
  s12 <- sizeAt 12
  assertBool ("depth-12 recursive Bool-predicate IR is not polynomially bounded (ungrouped c^depth measures ~23x here, grouped ~1.4x): s8="
              ++ show s8 ++ " s12=" ++ show s12 ++ " ratio=" ++ show (fromIntegral s12 / fromIntegral s8 :: Double))
    (s12 < 6 * s8)

-- | The value-grouped DP on a fold that threads a deterministic ACCUMULATOR
-- through its recursive call (task m4-grouping-for-value-reading-folds, the
-- isbn_checksum shape @w*(dig ds) + checksumSum (w+1) (rest ds)@). The call
-- site binds @w + 1.0@ to a fresh @spec_arg@ variable, so every per-level value
-- below the first reads that variable; the grouping must see through it to the
-- constant it holds ('psDetConsts'), or no level merges and the fold is
-- exponential. Measured on this size proxy: ungrouped 14.3x (20 s, and
-- 2.9 GB RSS for the depth-8 compile), grouped 3.0x (1 s), so the 6x
-- threshold has ~2x headroom on both sides. Depths kept at 4/8 so a
-- regression fails red in ~20 s rather than exhausting memory.
test_planEnumAccumulatorFoldPolynomial :: TestTree
test_planEnumAccumulatorFoldPolynomial = testCase "planEnumAccumulatorFoldPolynomial" $ do
  let prog d = unlines
        [ "data Color = Red | Green | Blue"
        , "data Object = NoObj | Obj color::Color"
        , "data Scene = Empty | SCons obj::Object, rest::Scene depth " ++ show d
        , "neural readScene :: (Symbol -> Scene)"
        , "weightedRed w s = case s of { Empty -> 0.0; SCons o r -> (case o of { Obj c -> if isRed c then w else 0.0; NoObj -> 0.0 }) + weightedRed (w + 1.0) r }"
        , "main sym = draw scene = readScene sym in if weightedRed 1.0 scene > 2.5 then 1 else 0"
        ]
  let sizeAt :: Int -> IO Int
      sizeAt d = case tryParseProgram "accfold" (prog d) of
        Left e  -> assertFailure ("parse error at depth " ++ show d ++ ": " ++ show e)
        -- Budget 0: the plan engine's growth is what is pinned (see test_planFoldDisjunctionPolynomial).
        Right p -> case compile noMaterializationConfig p of
          Left e   -> assertFailure ("compile error at depth " ++ show d ++ ": " ++ show e)
          Right ir -> return (length (show ir))
  s4 <- sizeAt 4
  s8 <- sizeAt 8
  assertBool ("depth-8 accumulator-fold IR is growing at the ungrouped rate (ungrouped ~14x, grouped ~3x): s4="
              ++ show s4 ++ " s8=" ++ show s8 ++ " ratio=" ++ show (fromIntegral s8 / fromIntegral s4 :: Double))
    (s8 < 6 * s4)

-- | A deterministic helper applied to a plan-path fold result (task
-- plan-fold-result-through-helper-crashes): the plan traversal case-splits the
-- call on the argument's enumerated values. Differential against the dense
-- path at depth 3 (1111 lists) or 2 -- within the default budget, so the
-- default config enumerates densely while cardinality 0 forces the plan path.
-- The depth-4 corpus programs @planHelperOnFoldResult*@ pin oracle values for
-- the single-reader shapes; the two below that read the scene twice are here
-- because two readers switch value grouping off, and at depth 4 the plan path
-- then enumerates one world per list (as large as the dense module -- the
-- known multi-reader limit, plan-multi-reader-value-grouping):
--
-- * @shared@: the helper ALSO reads the scene through a plan slice, so the
--   split's value worlds and the helper's own worlds constrain the same
--   leaves -- the intersection must dedup them rather than multiply masses.
-- * @twoSplits@: two plan-dependent arguments, split jointly (cross product).
--
-- Both run at depth 2: ungrouped, their depth-3 plan compiles take 72 s
-- (shared) and 443 s (twoSplits, whose cross product is quadratic in the
-- ~1111 worlds per argument), against ~1 s at depth 2.
test_planHelperOnFoldResultMatchesDense :: TestTree
test_planHelperOnFoldResultMatchesDense = testCase "planHelperOnFoldResultMatchesDense" $ do
  let header d =
        [ "data DigitList = DEnd | DCons dig::Int, rest::DigitList depth " ++ show d
        , "neural readDigits :: (Symbol -> DigitList) of " ++ show d ++ "x.{DEnd | DCons [0,1,2,3,4,5,6,7,8,9] x}"
        , "checksumSum w ds = case ds of { DEnd -> 0; DCons d r -> w*d + checksumSum (w + 1) r }"
        , "digitSum ds = case ds of { DEnd -> 0; DCons d r -> d + digitSum r }"
        , "isValid s = if (s == 0) || (s == 10) then 1 else 0"
        , "isValidB s = (s == 0) || (s == 10)"
        ]
      shapes :: [(String, Int, String)]
      shapes =
        [ ("value",     3, "main sym = draw ds = readDigits sym in isValid (checksumSum 1 ds)")
        , ("bool",      3, "main sym = draw ds = readDigits sym in if isValidB (checksumSum 1 ds) then 1 else 0")
        , ("cmp",       3, "main sym = draw ds = readDigits sym in if isValid (checksumSum 1 ds) > 0 then 1 else 0")
        , ("shared",    2, "agree ds s = case ds of { DCons d _ -> if d == s then 1 else 0; DEnd -> 0 }\nmain sym = draw ds = readDigits sym in agree ds (checksumSum 1 ds)")
        , ("twoSplits", 2, "same a b = if a == b then 1 else 0\nmain sym = draw ds = readDigits sym in same (checksumSum 1 ds) (digitSum ds + 5)")
        ]
      -- per level: DEnd/DCons flags, then the ten digit slots
      logits = [ 0.1818, 0.8182, 0.1356, 0.1525, 0.0678, 0.0508, 0.1525, 0.1356, 0.0508, 0.0339, 0.1356, 0.0849
               , 0.1429, 0.8571, 0.2143, 0.0238, 0.1667, 0.1905, 0.0714, 0.0238, 0.2143, 0.0476, 0.0238, 0.0238
               , 0.125, 0.875, 0.0185, 0.1481, 0.1111, 0.1481, 0.0741, 0.1667, 0.0741, 0.0926, 0.1481, 0.0186 ]
      nn d = VTuple (VInt 2) (constructVList (map VFloat (take (12 * d) logits)))
  forM_ shapes $ \(name, depth, body) -> do
    prog <- case tryParseProgram name (unlines (header depth ++ [body])) of
      Left e  -> assertFailure ("parse error in " ++ name ++ ": " ++ show e)
      Right p -> return p
    case (compile defaultCompilerConfig prog, compile noMaterializationConfig prog) of
      (Right denseIR, Right planIR) ->
        assertBool (name ++ ": the cardinality-0 compile must take a different (plan) path")
          (show denseIR /= show planIR)
      (d, p) -> assertFailure (name ++ ": compile failed: dense " ++ either show (const "ok") d
                               ++ ", plan " ++ either show (const "ok") p)
    ps <- forM [0, 1] $ \q -> do
      dense <- probUnder defaultCompilerConfig prog [nn depth] (VInt q)
      plan  <- probUnder noMaterializationConfig prog [nn depth] (VInt q)
      assertBool (name ++ " p(" ++ show q ++ "): plan " ++ show plan ++ " /= dense " ++ show dense)
        (abs (plan - dense) < 1.0e-9)
      return plan
    assertBool (name ++ ": p(0) + p(1) = " ++ show (sum ps) ++ ", not 1") (abs (sum ps - 1) < 1.0e-9)

-- | Task plan-fold-disjunction-of-comparisons-blowup: a fold result spelled
-- (or substituted) more than once under one node is enumerated once and the
-- node traversed per value ('planShareSplit'). Plan path (cardinality 0) vs
-- dense, over: the inline disjunction and its bound-once spelling (the ticket's
-- two repros); the doubled fold under a comparison (the split in value
-- enumeration, not in inversion); the shared value both passed to a helper and
-- compared directly; and a shared value beside another reader of the digit
-- leaves, which clashes and must still be answered exactly by the ungrouped
-- rerun.
test_planSharedFoldValueMatchesDense :: TestTree
test_planSharedFoldValueMatchesDense = testCase "planSharedFoldValueMatchesDense" $ do
  let header d =
        [ "data DigitList = DEnd | DCons dig::Int, rest::DigitList depth " ++ show d
        , "neural readDigits :: (Symbol -> DigitList) of " ++ show d ++ "x.{DEnd | DCons [0,1,2,3,4,5,6,7,8,9] x}"
        , "checksumSum w ds = case ds of { DEnd -> 0; DCons d r -> w*d + checksumSum (w + 1) r }"
        , "digitSum ds = case ds of { DEnd -> 0; DCons d r -> d + digitSum r }"
        , "isValidB s = (s == 0) || (s == 10)"
        ]
      shapes :: [(String, Int, String)]
      shapes =
        [ ("inlineOr",  3, "main sym = draw ds = readDigits sym in if ((checksumSum 1 ds) == 0) || ((checksumSum 1 ds) == 10) then 1 else 0")
        , ("boundOnce", 3, "main sym = draw ds = readDigits sym in draw s = checksumSum 1 ds in if (s == 0) || (s == 10) then 1 else 0")
        , ("doubled",   3, "main sym = draw ds = readDigits sym in if (checksumSum 1 ds) + (checksumSum 1 ds) > 20 then 1 else 0")
        , ("viaHelper", 3, "main sym = draw ds = readDigits sym in if isValidB (digitSum ds) || ((digitSum ds) > 12) then 1 else 0")
        , ("clashing",  2, "headOr ds = case ds of { DCons d _ -> d; DEnd -> 0 }\nmain sym = draw ds = readDigits sym in if ((checksumSum 1 ds) == 0) || ((checksumSum 1 ds) == headOr ds) then 1 else 0")
        ]
      logits = [ 0.1818, 0.8182, 0.1356, 0.1525, 0.0678, 0.0508, 0.1525, 0.1356, 0.0508, 0.0339, 0.1356, 0.0849
               , 0.1429, 0.8571, 0.2143, 0.0238, 0.1667, 0.1905, 0.0714, 0.0238, 0.2143, 0.0476, 0.0238, 0.0238
               , 0.125, 0.875, 0.0185, 0.1481, 0.1111, 0.1481, 0.0741, 0.1667, 0.0741, 0.0926, 0.1481, 0.0186 ]
      nn d = VTuple (VInt 2) (constructVList (map VFloat (take (12 * d) logits)))
  forM_ shapes $ \(name, depth, body) -> do
    prog <- case tryParseProgram name (unlines (header depth ++ [body])) of
      Left e  -> assertFailure ("parse error in " ++ name ++ ": " ++ show e)
      Right p -> return p
    case (compile defaultCompilerConfig prog, compile noMaterializationConfig prog) of
      (Right denseIR, Right planIR) ->
        assertBool (name ++ ": the cardinality-0 compile must take a different (plan) path")
          (show denseIR /= show planIR)
      (d, p) -> assertFailure (name ++ ": compile failed: dense " ++ either show (const "ok") d
                               ++ ", plan " ++ either show (const "ok") p)
    ps <- forM [0, 1] $ \q -> do
      dense <- probUnder defaultCompilerConfig prog [nn depth] (VInt q)
      plan  <- probUnder noMaterializationConfig prog [nn depth] (VInt q)
      assertBool (name ++ " p(" ++ show q ++ "): plan " ++ show plan ++ " /= dense " ++ show dense)
        (abs (plan - dense) < 1.0e-9)
      return plan
    assertBool (name ++ ": p(0) + p(1) = " ++ show (sum ps) ++ ", not 1") (abs (sum ps - 1) < 1.0e-9)

-- | Growth check for the shared fold value (task
-- plan-fold-disjunction-of-comparisons-blowup): a disjunction of two
-- comparisons of the same accumulator fold must stay on the grouped DP. With
-- each comparison enumerating the fold separately the two copies clash on the
-- baked leaves and the traversal reruns ungrouped, growing at the per-path
-- rate: the emitted module grew ~3x per level before the fix (depth 3 -> 5:
-- 40 KB -> 268 KB, 6 s; depth 6 took 45 s) and ~1.25x after it. Depths are
-- kept small so a regression fails in seconds rather than hanging the suite.
test_planFoldDisjunctionPolynomial :: TestTree
test_planFoldDisjunctionPolynomial = testCase "planFoldDisjunctionPolynomial" $ do
  let prog d = unlines
        [ "data Color = Red | Green | Blue"
        , "data Object = NoObj | Obj color::Color"
        , "data Scene = Empty | SCons obj::Object, rest::Scene depth " ++ show d
        , "neural readScene :: (Symbol -> Scene)"
        , "weightedRed w s = case s of { Empty -> 0.0; SCons o r -> (case o of { Obj c -> if isRed c then w else 0.0; NoObj -> 0.0 }) + weightedRed (w + 1.0) r }"
        , "main sym = draw scene = readScene sym in if ((weightedRed 1.0 scene) == 0.0) || ((weightedRed 1.0 scene) == 3.0) then 1 else 0"
        ]
  let sizeAt :: Int -> IO Int
      sizeAt d = case tryParseProgram "foldor" (prog d) of
        Left e  -> assertFailure ("parse error at depth " ++ show d ++ ": " ++ show e)
        -- Budget 0: what is pinned is the plan engine's growth, and these
        -- scenes (85 and 1365 values) are under the dense-enumeration budget,
        -- which every read reaches since it is always tagged (task
        -- of-annotation-and-auto-derived-enumeration-divergence).
        Right p -> case compile noMaterializationConfig p of
          Left e   -> assertFailure ("compile error at depth " ++ show d ++ ": " ++ show e)
          Right ir -> return (length (show ir))
  s3 <- sizeAt 3
  s5 <- sizeAt 5
  assertBool ("depth-5 fold-disjunction IR is growing at the ungrouped rate: s3="
              ++ show s3 ++ " s5=" ++ show s5 ++ " ratio=" ++ show (fromIntegral s5 / fromIntegral s3 :: Double))
    (s5 < 3 * s3)

-- | The accumulator-fold growth check again, with the accumulator updated by
-- SUBTRACTION (task plan-fold-subtraction-accumulator-blowup): @4.0 - w@
-- alternates 1,3,1,3 (the EAN weight pattern). Source @a - b@ desugars to
-- @plus a (neg b)@, so the spec_arg only folds to its known constant when
-- 'foldConstIn' covers 'OpNeg'; without that no level below the first groups
-- and the fold is exponential (the Int version at depth 4 exhausted 2 GB).
-- Ratio thresholds as for 'test_planEnumAccumulatorFoldPolynomial'.
test_planEnumSubtractionAccumulatorFoldPolynomial :: TestTree
test_planEnumSubtractionAccumulatorFoldPolynomial = testCase "planEnumSubtractionAccumulatorFoldPolynomial" $ do
  let prog d = unlines
        [ "data Color = Red | Green | Blue"
        , "data Object = NoObj | Obj color::Color"
        , "data Scene = Empty | SCons obj::Object, rest::Scene depth " ++ show d
        , "neural readScene :: (Symbol -> Scene)"
        , "weightedRed w s = case s of { Empty -> 0.0; SCons o r -> (case o of { Obj c -> if isRed c then w else 0.0; NoObj -> 0.0 }) + weightedRed (4.0 - w) r }"
        , "main sym = draw scene = readScene sym in if weightedRed 1.0 scene > 2.5 then 1 else 0"
        ]
  let sizeAt :: Int -> IO Int
      sizeAt d = case tryParseProgram "subaccfold" (prog d) of
        Left e  -> assertFailure ("parse error at depth " ++ show d ++ ": " ++ show e)
        -- Budget 0: the plan engine's growth is what is pinned (see test_planFoldDisjunctionPolynomial).
        Right p -> case compile noMaterializationConfig p of
          Left e   -> assertFailure ("compile error at depth " ++ show d ++ ": " ++ show e)
          Right ir -> return (length (show ir))
  s4 <- sizeAt 4
  s8 <- sizeAt 8
  assertBool ("depth-8 subtraction-accumulator-fold IR is growing at the ungrouped rate: s4="
              ++ show s4 ++ " s8=" ++ show s8 ++ " ratio=" ++ show (fromIntegral s8 / fromIntegral s4 :: Double))
    (s8 < 6 * s4)

-- | Fused joint-state DP acceptance. Two predicates over one scene are
-- exponential (two readers turn 'psMerge' off); folding them into ONE
-- traversal that threads a joint automaton state through deterministic
-- arguments restores the single reader, and the grouping DP then collapses
-- each level to one world per reachable state.
--
-- This is the shape 'foldConstIn' was extended for: the @==@ InjF emits its
-- operands as let-bindings (@let a = 0 in let b = 1 in a == b@), so with a
-- constant-only fold the state test was undecidable, every (value, world) pair
-- was unmergeable, and this program OOM-ed by depth 8. Measured before/after
-- at depth 6: 10.6 MB -> 226 KB.
test_planEnumFusedJointStatePolynomial :: TestTree
test_planEnumFusedJointStatePolynomial = testCase "planEnumFusedJointStatePolynomial" $ do
  let prog d = unlines
        [ "data Color = Red | Green | Blue"
        , "data Size = Small | Large"
        , "data Object = Nil | Obj color::Color, size::Size"
        , "data Scene = Empty | SCons obj::Object, rest::Scene depth " ++ show d
        , "neural readScene :: (Symbol -> Scene)"
        , "go s red lg = case s of"
        , "  { Empty -> if red then 1 else (if lg == 1 then 2 else 0)"
        , "  ; SCons o r -> case o of"
        , "    { Nil -> go r red lg"
        , "    ; Obj c z -> if isRed c"
        , "      then (if isLarge z"
        , "              then (if lg == 0 then go r True 1 else go r True 2)"
        , "              else go r True lg)"
        , "      else (if isLarge z"
        , "              then (if lg == 0 then go r red 1 else go r red 2)"
        , "              else go r red lg) } }"
        , "main sym = draw scene = readScene sym in go scene False 0"
        ]
  let sizeAt :: Int -> IO Int
      sizeAt d = case tryParseProgram "joint" (prog d) of
        Left e  -> assertFailure ("parse error at depth " ++ show d ++ ": " ++ show e)
        -- Budget 0: the plan engine's growth is what is pinned (see test_planFoldDisjunctionPolynomial).
        Right p -> case compile noMaterializationConfig p of
          Left e   -> assertFailure ("compile error at depth " ++ show d ++ ": " ++ show e)
          Right ir -> return (length (show ir))
  s4 <- sizeAt 4
  s8 <- sizeAt 8
  assertBool ("depth-8 fused joint-state IR is not polynomially bounded (unmergeable pairs OOM-ed here before foldConstIn): s4="
              ++ show s4 ++ " s8=" ++ show s8 ++ " ratio=" ++ show (fromIntegral s8 / fromIntegral s4 :: Double))
    (s8 < 6 * s4)

-- | Milestone-3 refusal rule, kept precise: a world that couples a continuous
-- plan leaf pairwise and also bounds it, or couples it twice, is a correlated
-- orthant probability -- quadrature the language excludes by design. The plan
-- engine must decline at compile time with the orthant diagnostic (surfaced
-- through the set-witness refusal) rather than emit wrong code.
planOverCouplingRefusalTests :: TestTree
planOverCouplingRefusalTests = testGroup "plan-guided M3 over-coupling refusal"
  [ testCase "coupled leaf additionally bounded refuses with the orthant diagnostic" $
      expectOrthantRefusal
        "neural readPair :: (Symbol -> (Float, Float))\nmain sym = draw p = readPair sym in if fst p > snd p then (if fst p > 0.5 then 2 else 1) else 0\n"
  , testCase "leaf coupled twice refuses with the orthant diagnostic" $
      expectOrthantRefusal
        "neural readTri :: (Symbol -> (Float, (Float, Float)))\nmain sym = draw p = readTri sym in if fst p > fst (snd p) then (if fst p > snd (snd p) then 2 else 1) else 0\n"
  ]

-- | The plan factorization's independence guard (task
-- plan-free-stochastic-subtree-not-factorized). 'planFactorFree' may only
-- multiply a plan-free subtree's probability into a world when that subtree
-- shares no random source with the other factors of the same world. Fresh
-- distribution leaves and top-level calls are per-occurrence draws, so the
-- only shared source reachable from the traversal is a variable bound by an
-- enclosing (eager, single-draw) 'let'. This is the check that spots one.
--
-- Tested white-box because the hazard has no end-to-end spelling today: every
-- enclosing random binding that would put such a variable in scope is refused
-- by the outer engine before the plan traversal runs (verified for the
-- let/if, let/tuple, and stochastic-function-argument spellings). That makes
-- the guard belt-and-braces rather than load-bearing -- which is exactly why
-- it needs a test of its own, since no corpus program would notice it
-- breaking.
planFactorExternalsTests :: TestTree
planFactorExternalsTests = testGroup "plan factorization independence guard"
  [ testCase "an enclosing random let-bound variable is flagged" $
      assertEqual "z is a shared draw" ["z"]
        (planFactorExternals scope [] (cmp (vr "z" Integrate)))
  , testCase "a deterministic local (a parameter, a recovered witness) is not" $ do
      assertEqual "theta is a value" []
        (planFactorExternals scope [] (cmp (vr "theta" Deterministic)))
      -- a witness recovered by an enclosing body-factor fold is retyped
      -- Deterministic; excluded on the name as well, belt and braces
      assertEqual "recovered z is conditioned on, not shared" []
        (planFactorExternals scope ["z"] (cmp (vr "z" Integrate)))
  , testCase "a top-level stochastic function is not (each call draws fresh)" $
      assertEqual "g is re-invoked per occurrence" []
        (planFactorExternals scope [] (cmp (vr "g" Integrate)))
  , testCase "a distribution leaf is not (absent from the ambient scope)" $
      assertEqual "Normal is a fresh draw per occurrence" []
        (planFactorExternals scope [] (cmp (vr "Normal" Integrate)))
  , testCase "a variable bound inside the subtree is not flagged" $
      -- 'w' is not in the ambient scope: the sub-compile is a single
      -- toIRInference call that models its sharing itself
      assertEqual "internal binding is the sub-compile's business" []
        (planFactorExternals scope [] (cmp (vr "w" Integrate)))
  , testCase "a parameter read's theta-tree source is not (theta ts @ 0 is Deterministic)" $ do
      -- ModalityInfer leaves the source of ThetaI/Subtree unannotated, so the
      -- parameter 'ts' carries a non-Deterministic pType there (task
      -- theta-coinflip-over-plan-path-scene-no-probability)
      assertEqual "theta ts @ 0 reads no shared draw" []
        (planFactorExternals scope [] (cmp (ti Deterministic `wrap` ThetaI (vr "ts" Integrate) 0)))
      assertEqual "subtree ts 0 reads no shared draw" []
        (planFactorExternals scope [] (ti Deterministic `wrap` ThetaI (ti Deterministic `wrap` Subtree (vr "ts" Integrate) 0) 1))
  , testCase "every offending variable is reported, deduplicated" $
      assertEqual "both shared draws named once each" ["z", "y"]
        (planFactorExternals scope [] (ti Integrate `wrap` InjF (Named "plus")
          [cmp (vr "z" Integrate), cmp (vr "y" Integrate), cmp (vr "z" Integrate)]))
  ]
  where
    -- ambient scope: two enclosing local bindings, one deterministic
    -- parameter, one top-level function. 'Normal'/'w' are deliberately absent.
    scope = [ ("z", (TFloat, False)), ("y", (TFloat, False))
            , ("theta", (TFloat, False)), ("g", (TFloat, True))
            , ("ts", (TThetaTree, False)) ]
    ti p = makeTypeInfo { pType = p }
    wrap t n = Expr t n
    vr n p = Expr (ti p) (Var n)
    -- the shape the guard actually sees: a comparison, not a bare Var
    cmp e = ti Integrate `wrap` InjF (Named "gt") [e, ti Deterministic `wrap` Constant (VFloat 0)]

-- | The refusal is recorded on main's absent probability variant (task
-- static-refusals-become-absent-variants), no longer thrown.
expectOrthantRefusal :: String -> IO ()
expectOrthantRefusal src = do
  let prog = either (\e -> error ("parse failed: " ++ show e)) id (tryParseProgram "test" src)
  expectVariantRefused "main" "prob" "orthant" (compile defaultCompilerConfig prog)

-- | Task tuple-cdf-through-draw-ignores-other-slots: integrate mode recovers a
-- draw-bound value from one slot, and a binding read more than once correlates
-- that slot with the others, so their joint CDF is no product of per-slot
-- factors. The single witness answered @cdf((0.5, 1.2))@ of @(v, v + 1.0)@ as
-- 0.5 (correct: 0.2); the integrate variant is now refused instead, while the
-- probability variant keeps working. The independent (read-once) shapes are
-- answered, pinned by @let-bindings/tupleCdfThrough*@ in the corpus.
tupleCdfCorrelatedRefusedTests :: TestTree
tupleCdfCorrelatedRefusedTests = testGroup "tuple cdf through a draw read more than once is refused" $
  [ testCase src $ do
      let prog = either (\e -> error ("parse failed: " ++ show e)) id (tryParseProgram "test" src)
      let compiled = compile defaultCompilerConfig prog
      expectVariantRefused "main" "integ" "read more than once" compiled
      case compiled of
        Right (CheckedEnv (IREnv gs _ _)) ->
          assertBool "the probability variant is not refused"
            (null [ () | g <- gs, groupName g == "main", Just _ <- [lookup "prob" (refusedVariants g)] ])
        Left _ -> return ()
  | src <- [ "main = draw v = Uniform in (v, v + 1.0)"
           , "main = draw v = Uniform in (v, v)"
           -- The same through a named callee (task
           -- tuple-cdf-through-named-callee-measures-only-witnessed-slot): the
           -- refusal precedes the callee's integrate-function fold.
           , "f x = (x, x + 1.0)\nmain = f Uniform"
           -- With a deterministic argument after the random one, the call at
           -- the random argument still awaits it, and its CDF was the witnessed
           -- slot's alone (task helper-param-scaled-side-operand-no-probability).
           -- Read once by the call, and there by a computed draw read twice (0
           -- at (0.4, 0.3) for Phi(-0.35), task helper-param-scaled-side-operand-no-probability).
           , "f x = draw u = x + 0.5 in (u, 2.0 * u)\nmain = draw x = Normal in f x"
           -- By a function drawn around the binding.
           , "main = draw f = (\\r -> (exp r, r)) in draw v = Normal in f v"
           , "f x a = (x, a * x)\nmain = f Uniform 0.7"
           , "f a x b = draw u = x in (a * u, b * u)\nmain = f 0.7 Normal 2.0" ]
  ] ++
  [ testCase src $ do
      let prog = either (\e -> error ("parse failed: " ++ show e)) id (tryParseProgram "test" src)
      expectVariantRefused "main" "integ" "binding more than one random argument" (compile defaultCompilerConfig prog)
  -- The last random argument is read at most once, but another one reaches two slots.
  -- Arguments in slots of their own are answered (corpus
  -- higher-order/cdfHelperTwoRandomTrailingArgument).
  | src <- [ "f x y a = (a * x, x + y)\nmain = f Normal Normal 0.7"
           -- An unread last argument leaves the other one drawn once (task
           -- unread-last-argument-makes-two-draws-of-an-argument-read-twice).
           , "f x y = (x, x)\nmain = f Normal Uniform"
           , "f x y z a = draw u = x + y in ((u + y, a * u), z)\nmain = f Normal Normal Normal 0.7" ]
  ]

-- | Count occurrences of @IRVar name@ in an expression.
countIRVar :: String -> IRExpr -> Int
countIRVar name (IRVar n) | n == name = 1
countIRVar name e = sum (map (countIRVar name) (getIRSubExprs e))

-- The optimizer must treat a nullary generator reference (IRVar "..._gen",
-- effectful) differently from a pure local reference. These white-box tests pin
-- the single `isPure` mechanism (task ir-effectful-var-purity) at both duplicating
-- sites: optimizeLetIns (inlining) and CSE (sharing).
optimizerPurityTests :: TestTree
optimizerPurityTests = testGroup "optimizer purity (ir-effectful-var-purity)"
  -- isPure classifies a generator reference and a sample as effectful, a plain
  -- local as pure.
  [ testCase "isPure classifies effectful vs pure references" $ do
      assertBool "coin_gen is effectful" (not (isPure (IRVar "coin_gen")))
      assertBool "nn_auto_gen is effectful" (not (isPure (IRVar "nn_auto_gen")))
      assertBool "IRSample is effectful" (not (isPure (IRSample IRNormal)))
      assertBool "plain local is pure" (isPure (IRVar "d"))
      assertBool "op over locals is pure" (isPure (IROp OpPlus (IRVar "d") (IRConst (VFloat 1))))
      assertBool "op containing a generator ref is effectful"
        (not (isPure (IROp OpPlus (IRVar "coin_gen") (IRConst (VFloat 1)))))
  -- A let binding a generator reference must NOT be inlined into its two uses:
  -- that would re-draw the sample. The let survives and coin_gen still occurs once.
  , testCase "optimizeLetIns keeps a multi-use generator binding shared" $ do
      let expr = IRLetIn "d" (IRVar "coin_gen")
                   (IROp OpPlus (IRVar "d") (IRVar "d"))
          opt  = postProcess defaultOptimizerConfig expr
      assertEqual "coin_gen sampled exactly once" 1 (countIRVar "coin_gen" opt)
  -- A pure bare-variable binding, by contrast, is copy-propagated into both uses
  -- (the binding disappears) -- the behaviour the old IRConst-only rule blocked.
  , testCase "optimizeLetIns copy-propagates a pure variable binding" $ do
      let expr = IRLetIn "d" (IRVar "x")
                   (IROp OpPlus (IRVar "d") (IRVar "x"))
          opt  = postProcess defaultOptimizerConfig expr
      assertEqual "d fully inlined" 0 (countIRVar "d" opt)
      assertEqual "x appears at both uses" 2 (countIRVar "x" opt)
  -- CSE must NOT collapse two occurrences of an expression built from a generator
  -- reference into one shared binding: that would fuse two independent draws.
  , testCase "CSE does not share a repeated generator-referencing subexpression" $ do
      let sub  = IROp OpMult (IRVar "coin_gen") (IRConst (VFloat 2))
          expr = IROp OpPlus sub sub
          opt  = postProcess defaultOptimizerConfig expr
      assertEqual "both draws survive" 2 (countIRVar "coin_gen" opt)
  -- ...whereas a repeated pure subexpression is shared as usual (one binding, one
  -- occurrence of each pure leaf), confirming the refusal above is specific to
  -- effectfulness, not a blanket disabling of CSE.
  , testCase "CSE still shares a repeated pure subexpression" $ do
      let sub  = IROp OpMult (IRVar "x") (IRConst (VFloat 2))
          expr = IROp OpPlus sub sub
          opt  = postProcess defaultOptimizerConfig expr
      assertEqual "x read once through the shared binding" 1 (countIRVar "x" opt)
  -- Task ir-type-error-int-float-in-optimized-prob-variant: two equal copies
  -- of a subexpression whose type the subexpression leaves open (here the
  -- other side of an Either) can be checked at different types, and the IR's
  -- let is monomorphic. CSE must keep them apart; a repeat whose type is fixed
  -- by its own leaves is still shared.
  , testCase "CSE does not share a repeat whose type the subexpression leaves open" $ do
      let sub  = IRIf (IRVar "b") (IRConst (VEither (Left VAny))) (IRConst (VEither (Right VAny)))
          useAt c = IRDensity IRUniform Linear (IROp OpPlus (IRDestruct AcHead (IRDestruct AcFromRight sub)) c)
          expr = IROp OpPlus (IRDestruct AcHead (IRDestruct AcFromRight sub)) (IRConst (VInt 1))
                 `pairWith` useAt (IRConst (VFloat 1))
          pairWith x y = IRConstruct TgTuple [x, y]
          opt  = postProcess defaultOptimizerConfig expr
      assertEqual "the open-typed repeat keeps both copies" 2 (countIRVar "b" opt)
      assertEqual "the optimized expression still checks" True
        (either (const False) (const True) (inferIRExpr [] [] (IRLambda "b" opt)))
  ]

-- ---------------------------------------------------------------------------
-- Stochastic calls and shared conditions (task stochastic-call-cse-unsound)
-- ---------------------------------------------------------------------------

-- | The @_gen@ half of an environment is not referentially transparent: calling
-- it twice is meant to draw twice. Every optimizer rewrite that either /shares/
-- two occurrences of an expression (CSE) or /drops/ one of several syntactically
-- equal copies ('distributeIf') must therefore consult the purity analysis, and
-- that analysis has to see through a whole-program call graph -- a call into a
-- recursive generate group holds no 'IRSample' of its own, only a reference to a
-- group whose body has one.
--
-- The reported repros were a branching-recursive generate function
-- (@Node (genT thetas) (genT thetas)@ collapsing to one shared subtree) and a
-- two-argument version of the same shape emitting a partially applied call. Both
-- are covered today -- by 'deterministicGens' feeding 'isPureGiven', and by
-- CSE's refusal to hoist a partial application -- so these rows are the
-- regression pins rather than a new fix. The 'distributeIf' rows are the one
-- live hole the same audit found: it kept a single copy of a condition the
-- tuple evaluated once per leaf.
stochasticCallTests :: TestTree
stochasticCallTests = testGroup "stochastic calls (stochastic-call-cse-unsound)"
  -- The whole-program analysis, directly. A generate group is deterministic
  -- exactly when nothing it can reach draws.
  [ testCase "deterministicGens classifies a call graph" $ do
      let det = deterministicGens
            [ genGroup "stoch" (IRSample IRUniform)
            , genGroup "pureG" (IRConst (VFloat 1.0))
            , genGroup "selfRec" (IRApply (IRVar "selfRec_gen") (IRConst (VFloat 1.0)))
            , genGroup "caller" (IRApply (IRVar "stoch_gen") (IRConst (VFloat 1.0)))
            , genGroup "neuralCaller" (IRApply (IRVar "nn_auto_gen") (IRConst (VFloat 1.0)))
            ]
      assertBool "a body that samples is not deterministic" (not (Set.member "stoch_gen" det))
      assertBool "a sample-free body is deterministic" (Set.member "pureG_gen" det)
      assertBool "self-recursion alone does not refute determinism"
        (Set.member "selfRec_gen" det)
      assertBool "calling a stochastic group is not deterministic"
        (not (Set.member "caller_gen" det))
      assertBool "calling a generator with no visible group is not deterministic"
        (not (Set.member "neuralCaller_gen" det))
  -- Repro 2 of the task, at IR level: two saturated calls into a stochastic,
  -- self-recursive generate group are two independent draws and must both survive.
  , testCase "CSE keeps both calls into a stochastic generate group" $ do
      let call = IRApply (IRVar "genT_gen") (IRVar "thetas")
          body = IRIf (IROp OpLessThan (IRSample IRUniform) (IRConst (VFloat 0.6)))
                      (IRConst (VFloat 0.0))
                      (IROp OpPlus call call)
      assertEqual "both recursive draws survive" 2
        (countIRVar "genT_gen" (optimizedGen "genT" [genGroup "genT" (IRLambda "thetas" body)]))
  -- ...and the positive control: the identical shape with a *deterministic*
  -- callee is shared, so the refusal above is about effects, not about calls.
  , testCase "CSE still shares calls into a deterministic generate group" $ do
      let call = IRApply (IRVar "detT_gen") (IRVar "thetas")
          body = IRIf (IROp OpLessThan (IRVar "thetas") (IRConst (VFloat 0.6)))
                      (IRConst (VFloat 0.0))
                      (IROp OpPlus call call)
          env  = [ genGroup "caller" (IRLambda "thetas" body)
                 , genGroup "detT" (IRLambda "thetas" (IRConst (VFloat 1.0))) ]
      assertEqual "the deterministic call is read once through a shared binding" 1
        (countIRVar "detT_gen" (optimizedGen "caller" env))
  -- distributeIf keeps one copy of a condition the tuple evaluated once per
  -- leaf, so an effectful condition would have its draws fused --
  -- @(if Uniform < 0.5 then 0 else 1, if Uniform < 0.5 then 0 else 1)@ would
  -- stop producing the mixed outcomes altogether
  -- (test/cases/data-structures/tupleSharedCondIndependentDraws).
  , testCase "distributeIf refuses to fuse an effectful shared condition" $ do
      let cond = IROp OpLessThan (IRSample IRUniform) (IRConst (VFloat 0.5))
          arm x y = IRIf cond (IRConst (VInt x)) (IRConst (VInt y))
          tup = IRConstruct TgTuple [arm 0 1, arm 0 1]
      assertEqual "the tuple is left alone" tup (distributeIf noDetGens False tup)
      assertEqual "...also under the -O3 constant-merging variant" tup
        (distributeIf noDetGens True tup)
  -- The pure direction still distributes, so the gate above is not a blanket
  -- disabling of the rewrite.
  , testCase "distributeIf still hoists a pure shared condition" $ do
      let cond = IROp OpLessThan (IRVar "x") (IRConst (VFloat 0.5))
          arm x y = IRIf cond (IRConst (VInt x)) (IRConst (VInt y))
          tup = IRConstruct TgTuple [arm 0 1, arm 2 3]
      assertEqual "condition hoisted in front of the tuple"
        (IRIf cond (IRConstruct TgTuple [IRConst (VInt 0), IRConst (VInt 2)])
                   (IRConstruct TgTuple [IRConst (VInt 1), IRConst (VInt 3)]))
        (distributeIf noDetGens False tup)
  -- A condition that calls a generate group is judged by the whole-program
  -- analysis, not by the name alone: the same tuple is refused when the callee
  -- samples and hoisted when it does not.
  , testCase "distributeIf judges a generator condition by deterministicGens" $ do
      let cond = IROp OpLessThan (IRApply (IRVar "c_gen") (IRVar "t")) (IRConst (VFloat 0.5))
          arm x y = IRIf cond (IRConst (VInt x)) (IRConst (VInt y))
          tup = IRConstruct TgTuple [arm 0 1, arm 2 3]
          envWith b = emptyOptEnv { optDetGens = deterministicGens [genGroup "c" b] }
      assertEqual "a stochastic callee blocks the hoist" tup
        (distributeIf (envWith (IRSample IRUniform)) False tup)
      assertBool "a deterministic callee does not"
        (distributeIf (envWith (IRConst (VFloat 1.0))) False tup /= tup)
  -- Repro 1 of the task: the two calls differ in their *second* argument, so the
  -- shared @genS_gen thetas@ prefix is a partial application. Hoisting it emits
  -- a call with the wrong arity (the scalar backends flatten an application
  -- spine into one call site), which crashed the generated Python with a
  -- TypeError. Both calls must stay written out in full.
  , testCase "CSE does not hoist a shared partial-application prefix" $ do
      let call a = IRApply (IRApply (IRVar "genS_gen") (IRVar "thetas")) a
          body = IRIf (IROp OpLessThan (IRSample IRUniform) (IRConst (VFloat 0.6)))
                      (IRVar "cont")
                      (call (IRConstruct TgCons [IRConst (VInt 1), call (IRVar "cont")]))
          opt = optimizedGen "genS" [genGroup "genS" (IRLambda "thetas" (IRLambda "cont" body))]
      assertEqual "both call sites keep their own head" 2 (countIRVar "genS_gen" opt)
      assertBool "no binding holds a partially applied generator"
        (not (any hoistedGenPrefix (irLetBindings opt)))
  ]
  where
    noDetGens = emptyOptEnv
    genGroup n body = IRFunGroup { groupName = n, refusedVariants = [], genFun = Just (body, "")
                                 , probFun = Nothing, integFun = Nothing
                                 , writeLogitsFun = Nothing, normalFun = Nothing
                                 , groupDoc = "", sampleDomain = Nothing, maskVariantOf = Nothing }
    -- Optimize a whole environment (so 'deterministicGens' sees the call graph)
    -- and hand back the named group's generate body.
    optimizedGen n groups =
      case optimizeEnv defaultOptimizerConfig (mustCheck (IREnv groups [] [])) of
        CheckedEnv (IREnv groups' _ _) ->
          case [b | g <- groups', groupName g == n, Just (b, _) <- [genFun g]] of
            (b:_) -> b
            []    -> error ("optimizedGen: no generate body for " ++ n)
    irLetBindings e = [v | IRLetIn _ v _ <- flatten e]
    flatten e = e : concatMap flatten (getIRSubExprs e)
    -- @genS_gen@ is binary here, so a one-argument spine bound to a let is
    -- necessarily the partial application repro 1 crashed on.
    hoistedGenPrefix (IRApply (IRVar n) _) = isEffectfulVar n
    hoistedGenPrefix _                     = False

-- | Task iroptimizer-o2-leaves-unfolded-constant-tests: -O2's substituting
-- rewrites push constructor literals and known Booleans into branch bodies,
-- producing tests whose value is fixed at compile time. These pin that
-- 'simplify' and 'propagateCondition' decide them -- and, as importantly, that
-- they leave alone what is not decided (a wrong-arm projection, a
-- same-constructor comparison with fields, an effectful or shadowed condition).
constantTestFoldingTests :: TestTree
constantTestFoldingTests = testGroup "constant tests (iroptimizer-o2-leaves-unfolded-constant-tests)"
  [ testCase "if c then False else True is not c" $
      simp (IRIf x false true) @?= IRUnaryOp OpNot x
  , testCase "a double negation is the identity" $
      simp (IRUnaryOp OpNot (IRUnaryOp OpNot x)) @?= x
  , testCase "Either arm tests over a literal arm fold" $ do
      simp (IRDestruct AcIsLeft (irLeft x)) @?= true
      simp (IRDestruct AcIsLeft (irRight x)) @?= false
      simp (IRDestruct AcIsRight (irRight x)) @?= true
      simp (IRDestruct AcIsRight (IRConst (VEither (Left (VFloat 1))))) @?= false
  , testCase "Either payload projections over the matching arm fold" $ do
      simp (IRDestruct AcFromLeft (irLeft x)) @?= x
      simp (IRDestruct AcFromRight (IRConst (VEither (Right (VFloat 1))))) @?= IRConst (VFloat 1)
  , testCase "a wrong-arm projection is irLeft to throw" $ do
      let e = IRDestruct AcFromLeft (irRight x)
      simp e @?= e
  , testCase "literal Either values of different arms are unequal" $
      simp (IROp OpEq (irLeft x) (irRight y)) @?= false
  , testCase "constructor tests over a literal constructor fold" $ do
      simpA (IRApply (IRVar "isB") ctorA) @?= false
      simpA (IRApply (IRVar "isA") ctorA) @?= true
      simpA (IRApply (IRVar "isB") (ctorB x)) @?= true
      simpA (IRApply (IRVar "isB") (IRConst (VADT "A" []))) @?= false
  , testCase "a partial constructor application is not a value" $ do
      let e = IRApply (IRVar "isB") (IRVar "B")
      simpA e @?= e
  , testCase "a field accessor over its owning constructor projects" $
      simpA (IRApply (IRVar "v") (ctorB x)) @?= x
  , testCase "a field accessor over another constructor is irLeft to throw" $ do
      let e = IRApply (IRVar "v") ctorA
      simpA e @?= e
  , testCase "equality of literal constructors" $ do
      simpA (IROp OpEq ctorA ctorA) @?= true
      simpA (IROp OpEq ctorA (ctorB x)) @?= false
      let sameWithFields = IROp OpEq (ctorB x) (ctorB y)
      simpA sameWithFields @?= sameWithFields
  , testCase "a literal constructor is never ANY" $ do
      simpA (IRUnaryOp OpIsAny ctorA) @?= false
      simpA (IRUnaryOp OpIsAny (ctorB (IRConst VAny))) @?= false
  , testCase "without the ADT declarations nothing about constructors folds" $ do
      let e = IRApply (IRVar "isB") ctorA
      simp e @?= e
  -- Repro 4: the condition re-tested as the first thing in its own branch.
  , testCase "an arm test is decided inside its own branches" $ do
      let c = IRDestruct AcIsLeft x
      postProcess defaultOptimizerConfig
        (IRIf c (IRIf c (IRVar "a") (IRVar "b")) (IRIf c (IRVar "d") (IRVar "e")))
        @?= IRIf c (IRVar "a") (IRVar "e")
  , testCase "a constructor test is decided inside its own branches" $ do
      let c = IRApply (IRVar "isB") x
          e = IRIf c (IRIf c (IRVar "a") (IRVar "b")) (IRVar "e")
      propagateCondition flagEnv e
        @?= IRIf c (IRIf true (IRVar "a") (IRVar "b")) (IRVar "e")
  -- Repro 3: @if s: if not(not(s)) ...@ and @0.3 if not(s) else 0.0@ in the
  -- else arm.
  , testCase "a Bool variable is decided as a nested condition, through negations" $
      postProcess defaultOptimizerConfig
        (IRIf s (IRIf (IRUnaryOp OpNot (IRUnaryOp OpNot s)) (IRVar "a") (IRVar "b"))
                (IRIf (IRUnaryOp OpNot s) (IRVar "d") (IRVar "e")))
        @?= IRIf s (IRVar "a") (IRVar "d")
  -- The Python backend's ANY sentinel is truthy, so inside @if s@ the variable
  -- is only known to be truthy -- it may not be replaced by True as a value.
  , testCase "a Bool variable is not replaced in value position" $ do
      let e = IRIf s (IRApply (IRVar "f") s) (IRVar "e")
      propagateCondition emptyOptEnv e @?= e
  , testCase "an effectful condition is not propagated" $ do
      let c = IRVar "coin_gen"
          e = IRIf c (IRIf c (IRVar "a") (IRVar "b")) (IRVar "e")
      propagateCondition emptyOptEnv e @?= e
  , testCase "a shadowing binder stops the propagation" $ do
      let c = IRDestruct AcIsLeft x
          inner = IRLetIn "x" y (IRIf c (IRVar "a") (IRVar "b"))
          e = IRIf c inner (IRVar "e")
      propagateCondition emptyOptEnv e @?= e
  -- The seed observation, end to end at the default level: no test, accessor,
  -- equality or ANY check over a literal constructor survives.
  , testCase "-O2 leaves no constant constructor test in Repro 1" $
      assertNoConstantTests
        "data Flag = A | B v::Float\nmain = if isA (if Uniform < 0.3 then A else B Uniform) then 1 else 0\n"
  , testCase "-O2 leaves no constant Either test in Repro 2" $
      assertNoConstantTests
        "main = isLeft (if Uniform < 0.4 then left Uniform else right 1.0)\n"
  , testCase "-O2 leaves no inverted Bool branch or double negation in Repro 3" $
      assertNoConstantTests
        "main = (if Uniform < 0.3 then 1 else 0) == 1\n"
  ]
  where
    x = IRVar "x"
    y = IRVar "y"
    s = IRVar "s"
    true = IRConst (VBool True)
    false = IRConst (VBool False)
    irLeft a = IRConstruct TgLeft [a]
    irRight a = IRConstruct TgRight [a]
    ctorA = IRVar "A"
    ctorB = IRApply (IRVar "B")
    flagDecl = ADTDecl "Flag" [("A", []), ("B", [("v", TFloat)])] Nothing
    flagEnv = optEnvFromADTs [irADTDecl flagDecl]
    simp = simplify emptyOptEnv
    simpA = simplify flagEnv
    assertNoConstantTests src =
      case tryParseProgram "constantTests.ppl" src of
        Left err -> assertFailure ("Parse error: " ++ show err)
        Right prog -> case compile defaultCompilerConfig prog of
          Left err -> assertFailure ("Compile error: " ++ show err)
          Right (CheckedEnv (IREnv groups decls _)) -> do
            let ctors = [(c, length fs) | d <- decls, (c, fs) <- irConstructors d]
                derived = ["is" ++ c | (c, _) <- ctors] ++ [f | d <- decls, (_, fs) <- irConstructors d, (f, _) <- fs]
                bodies = [ b | g <- groups
                             , Just (b, _) <- [genFun g, probFun g, integFun g, writeLogitsFun g, normalFun g] ]
                offending = [ e | b <- bodies, e <- flat b, constantTest ctors derived e ]
            assertBool ("constant tests survived -O2:\n" ++ unlines (map show (take 5 offending)))
              (null offending)
    flat e = e : concatMap flat (getIRSubExprs e)
    literal ctors e = isEitherLit e || isCtorLit ctors e
    isEitherLit (IRConstruct TgLeft _)  = True
    isEitherLit (IRConstruct TgRight _) = True
    isEitherLit _ = False
    isCtorLit ctors e = case spine e [] of
      Just (c, n) -> lookup c ctors == Just n
      Nothing -> False
    spine :: IRExpr -> [IRExpr] -> Maybe (String, Int)
    spine (IRApply f _) _ = fmap (fmap (+ 1)) (spine f [])
    spine (IRVar c) _ = Just (c, 0)
    spine _ _ = Nothing
    constantTest ctors derived e = case e of
      IRDestruct _ a | isEitherLit a -> True
      IRApply (IRVar f) a | f `elem` derived, isCtorLit ctors a -> True
      IRUnaryOp OpIsAny a | literal ctors a -> True
      IROp OpEq a b | literal ctors a && literal ctors b -> True
      IRUnaryOp OpNot (IRUnaryOp OpNot _) -> True
      IRIf _ (IRConst (VBool False)) (IRConst (VBool True)) -> True
      _ -> False

-- ---------------------------------------------------------------------------
-- Batched-mode refusals with no corpus trigger (design pytorch-tensorizer)
-- ---------------------------------------------------------------------------

-- | The corpus-driven rows in "End2EndTesting" ('End2EndTesting.batchedRefusalTests')
-- cover every batched fragment refusal a real @.ppl@ can reach. A handful cannot
-- be reached from any program, because another guard always fires first — most
-- notably the non-scalar 'MultiValue' gate on 'IRIsPossible': every
-- Either/ADT-shaped read-logits network emits an 'IRDestruct AcIsLeft', or trips the ADT-declaration
-- bail, long before a composite enumeration could reach the emitter. That
-- ordering makes the gate correct today but leaves it with no positive control,
-- so a refactor could silently delete it — and deleting it emits Python naming
-- runtime constructors (@Left@, @ConsInferenceList@, ADT constructors) that
-- exist only in the *scalar* @pythonLib.py@, dying with a @NameError@ instead of
-- being refused. These rows call the guards directly on hand-built 'IRExpr'
-- values, and include the accepting direction so a gate that refused everything
-- would not pass.
--
-- @IREnumSum@ carried the same gate and had the same rows until task
-- retire-irenumsum removed the constructor. Its enumerated domain is now a
-- 'BTensor' of 'IRConst' children, so the composite-'MultiValue' refusal is
-- 'batchedVal''s per-constant one -- covered by the @IRConst@ rows further
-- down rather than by a node-specific gate.
batchedRefusalUnitTests :: TestTree
batchedRefusalUnitTests = testGroup "batched refusal (synthetic IR)" $
  -- Composite MultiValues: both MultiValue-carrying nodes must refuse each.
  [ testCase (nodeName ++ " over " ++ mvName ++ " is refused") $
      assertRefusal needle (mkNode mv)
  | (nodeName, needle, mkNode) <-
      [ ("IRIsPossible", "membership check (IRIsPossible)",
         \mv -> IRIsPossible mv (IRVar "sample")) ]
  , (mvName, mv) <-
      [ ("MultiTuple",     MultiTuple (MultiDiscretes [VInt 0, VInt 1]) (MultiDiscretes [VBool True]))
      , ("MultiEither",    MultiEither (MultiDiscretes [VInt 0]) (MultiDiscretes [VInt 1]))
      , ("MultiADT",       MultiADT [("A", [MultiDiscretes [VInt 0]]), ("B", [])])
      , ("MultiDiscretes with a tuple value",
                           MultiDiscretes [VTuple (VInt 0) (VInt 1), VTuple (VInt 1) (VInt 0)])
      , ("MultiDiscretes with an Either value",
                           MultiDiscretes [VEither (Left (VInt 0)), VEither (Right (VInt 1))])
      , ("MultiContinuous", MultiContinuous)
      , ("empty MultiDiscretes", MultiDiscretes []) ]
  ] ++
  -- The accepting direction: a flat scalar enumeration is in the fragment.
  [ testCase (nodeName ++ " over a flat scalar MultiDiscretes is accepted") $
      assertAccepted (mkNode (MultiDiscretes [VInt 0, VInt 7]))
        >> assertAccepted (mkNode (MultiDiscretes [VBool True, VBool False]))
        >> assertAccepted (mkNode (MultiDiscretes [VFloat 0.5]))
  | (nodeName, mkNode) <-
      [ ("IRIsPossible", \mv -> IRIsPossible mv (IRVar "sample")) ]
  ] ++
  -- Further 'reason' rows with no corpus trigger.
  [ testCase "a list map is accepted (a Python walk over the bucketed spine)" $
      assertAccepted
        (IRBuiltin BMapList [IRLambda "x" (IRVar "x"), IRVar "xs"])
  , testCase "the VAnyExcept marginal sentinel is refused" $
      assertRefusal "marginal ANY-except sentinel (IRConst VAnyExcept)"
        (IROp OpEq (IRVar "sample") (IRConst (VAnyExcept [IRConst (VInt 0)])))
  , testCase "a residual IRConformsTo (not at the root) is refused" $
      -- prepBatchedBody strips only a *root* query-type guard; one nested
      -- anywhere else would reach the emitter, which has a case only for the
      -- float test below.
      assertRefusal "type-conformance check (IRConformsTo)"
        (IROp OpAnd (IRVar "b") (IRConformsTo ITBool (IRVar "sample")))
  , testCase "a type-variable leaf's float test IRConformsTo ITFloat is accepted" $
      -- IRCompiler.leafEqIR dispatches a type-variable leaf's comparison on
      -- it; a slot's dtype is bucket-uniform, so it is a structural check
      -- (task polymorphic-parameter-compared-as-float).
      assertAccepted
        (IRIf (IRConformsTo ITFloat (IRVar "sample"))
              (IROp OpApprox (IRVar "sample") (IRVar "s"))
              (IROp OpEq (IRVar "sample") (IRVar "s")))
  , testCase "isAny is accepted (M4: ANY-ness is part of the bucket signature)" $
      -- Design heterogeneous-batch-inference, Component 3/M4: whether a slot is
      -- an ANY wildcard is structural, exactly like a list length or an Either
      -- tag, so 'OpIsAny' compiles rather than being refused or pruned.
      assertAccepted (IRUnaryOp OpIsAny (IRVar "sample"))
  , testCase "an inner lambda is accepted (a Python closure)" $
      assertAccepted
        (IROp OpPlus (IRVar "x") (IRApply (IRLambda "y" (IRVar "y")) (IRVar "x")))
  , testCase "Either dispatch is accepted (the tag is part of the signature)" $
      -- Heterogeneous M2: within a bucket the constructor tag is uniform, so
      -- `isinstance(x, Left)` is a Python bool and the arm accessor the emitted
      -- code takes is always the legal one.
      mapM_ assertAccepted
        [ IRConstruct TgLeft [IRVar "x"], IRConstruct TgRight [IRVar "x"]
        , IRDestruct AcFromLeft (IRVar "e"), IRDestruct AcFromRight (IRVar "e")
        , IRDestruct AcIsLeft (IRVar "e"), IRDestruct AcIsRight (IRVar "e")
        , IRConst (VEither (Left (VFloat 1.0))) ]
  , testCase "a value-dependent select between Either arms is refused" $
      assertRefusal "arms have different structure"
        (IRSelect (IROp OpGreaterThan (IRVar "x") (IRConst (VFloat 0.0)))
                  (IRConstruct TgLeft [IRVar "x"]) (IRConstruct TgRight [IRVar "x"]))
  -- Task batched-value-dependent-structure-select: the guard rows above see
  -- the raw term; a prob/integ body is prepared first, and preparation splits
  -- the batch at such a select ('splitStructureSelects'), binding its
  -- condition through split_uniform so the select is a structural if. The
  -- guard is the diagnostic for what the split leaves alone.
  , testCase "a prepared prob body splits a value-dependent select between Either arms" $ do
      let e = IRSelect (IROp OpGreaterThan (IRVar "x") (IRConst (VFloat 0.0)))
                       (IRConstruct TgLeft [IRVar "x"]) (IRConstruct TgRight [IRVar "x"])
          prepped = prepBatchedBody (adtEnv []) e
      assertBool ("no split_uniform in the prepared body: " ++ show prepped)
        (any isSplitVar (universeIR prepped))
      assertAccepted prepped
  , testCase "a structure select decided by a tensor map's constant element is structural" $
      -- The map's element is a domain constant ('bindMap'), so the choice is
      -- the same for the whole batch: accepted unsplit, even raw.
      assertAccepted (mapOverDomain (IROp OpGreaterThan (IRVar "d") (IRConst (VFloat 0.0))))
  , testCase "a per-element structure select inside a tensor map's body stays refused" $
      -- No statement position for the split's binding inside a comprehension.
      assertRefusal "arms have different structure"
        (prepBatchedBody (adtEnv []) (mapOverDomain (IROp OpGreaterThan (IRVar "x") (IRVar "d"))))
  , testCase "an offender nested deep in a let-spine is still found" $
      -- 'batchedGuard' walks the whole tree, not just the root.
      assertRefusal "type-conformance check (IRConformsTo)"
        (IRLetIn "a" (IRConst (VFloat 1.0))
          (IRLetIn "b" (IROp OpPlus (IRVar "a") (IRConformsTo ITBool (IRVar "sample"))) (IRVar "b")))
  -- Heterogeneous batching, M1: the list *spine* operations are in the fragment
  -- (within a shape bucket they are uniform Python structure over [B] leaves),
  -- but the branch that would have to *choose* between two structures is not --
  -- torch.where has nothing to select with. Bucketing removes the shape-directed
  -- ones; a value-dependent one is a genuine refusal.
  , testCase "SoA list access (head/tail/cons, empty-list constant) is accepted" $
      mapM_ assertAccepted
        [ IRDestruct AcHead (IRVar "xs")
        , IRDestruct AcTail (IRVar "xs")
        , IRConstruct TgCons [IRVar "x", IRConst (VList EmptyList)]
        , IROp OpEq (IRVar "xs") (IRConst (VList EmptyList)) ]
  , testCase "a non-empty list constant is accepted, a value-dependent select between two is not" $ do
      -- Task batched-refuses-list-constants-with-data: spelled as the
      -- runtime's cons structure, its length uniform across every bucket and
      -- its leaves broadcast constants -- data leaves and the `[ANY]` a
      -- per-mask variant introduces alike. It is still structure, so
      -- torch.where may not choose between two of them.
      assertAccepted (IROp OpEq (IRVar "xs") (IRConst (VList (ListCont (VBool True) EmptyList))))
      assertAccepted (IROp OpEq (IRVar "xs") (IRConst (VList (ListCont VAny (ListCont (VFloat 2.5) EmptyList)))))
      assertRefusal "arms have different structure"
        (IRSelect (IROp OpGreaterThan (IRVar "x") (IRConst (VFloat 0.0)))
                  (IRConst (VList (ListCont (VInt 1) EmptyList)))
                  (IRConst (VList (ListCont (VInt 2) EmptyList))))
      -- A leaf with no batched form still refuses the whole list.
      assertRefusal "constant with no batched representation (VList"
        (IROp OpEq (IRVar "xs") (IRConst (VList (ListCont (VAnyExcept [IRConst (VInt 1)]) EmptyList))))
  , testCase "a unit constant is accepted (task batched-refuses-unit-constant)" $ do
      -- Unit is pure structure, spelled @None@ like the scalar backend's
      -- 'pyVal'; nested in a list or Either it is a leaf with a spelling too.
      assertAccepted (IROp OpEq (IRVar "x") (IRConst VUnit))
      assertAccepted (IROp OpEq (IRVar "x") (IRConst (VEither (Left VUnit))))
      assertAccepted (IROp OpEq (IRVar "xs") (IRConst (VList (ListCont VUnit EmptyList))))
  , testCase "an ADT constant is accepted, a value-dependent select between two is not" $ do
      -- Task batched-backend-refuses-neural-adt-constants: its runtime
      -- counterpart is a class the backend emits itself, so the constant is
      -- in the fragment -- but it is structure, so torch.where still may not
      -- choose between two of them.
      assertAccepted (IROp OpEq (IRVar "x") (IRConst (VADT "Obj" [VADT "Red" [], VFloat 1.5])))
      assertRefusal "arms have different structure"
        (IRSelect (IROp OpGreaterThan (IRVar "x") (IRConst (VFloat 0.0)))
                  (IRConst (VADT "Red" [])) (IRConst (VADT "Blue" [])))
  , testCase "a value-dependent select between two structures is refused" $
      assertRefusal "arms have different structure"
        (IRSelect (IROp OpGreaterThan (IRVar "x") (IRConst (VFloat 0.0)))
                  (IRConstruct TgCons [IRVar "x", IRConst (VList EmptyList)])
                  (IRConst (VList EmptyList)))
  , testCase "a shape-directed if between two structures is accepted" $
      -- The same shape, but branching on an emptiness probe: uniform within a
      -- bucket, so it stays ordinary Python control flow.
      assertAccepted
        (IRIf (IROp OpEq (IRVar "xs") (IRConst (VList EmptyList)))
              (IRConst (VList EmptyList))
              (IRConstruct TgCons [IRVar "x", IRConst (VList EmptyList)]))
  -- Generate-only recursion ('hasGenCycle'), driven through
  -- 'generateFunctionsBatched' on a group that has only a generate method, so
  -- there is no prob/integ root to check at all. Task
  -- batched-value-dependent-recursion: a recursion guarded by a per-element
  -- draw is split ('splitGenRecursion'), each half of the batch running only
  -- the arm it takes, rather than refused.
  , testCase "a recursive generate body under a per-element branch is split, not refused" $
      case generateFunctionsBatched False (recGenEnv (IRSelect coin (IRSample IRNormal) (IRVar "rec_gen"))) of
        Left msg -> assertFailure ("batched mode refused a split-able recursive generate: " ++ msg)
        Right ls -> assertBool ("no gen_branch in the emitted generate: " ++ unlines ls)
                      (any ("gen_branch(_gm0, _batchN, (lambda _batchN: randn(_batchN))" `isInfixOf`) ls)
  , testCase "a non-recursive generate body of the same shape is accepted" $
      case generateFunctionsBatched False (recGenEnv (IRSample IRNormal)) of
        Right _  -> return ()
        Left msg -> assertFailure ("batched mode refused a plain generate body: " ++ msg)
  -- Task batched-ctor-test-not-structural-eager-accessor: a constructor tag is
  -- part of the bucket signature (M2), exactly as an Either tag is, so
  -- `is<Ctor>` is a shape-directed condition and its `if` stays lazy Python
  -- control flow. Emitting it as a torch.where instead evaluates both arms, and
  -- the masked-away one reaches a sibling constructor's field accessor.
  , testCase "an ADT constructor test is a structural condition" $ do
      let env = adtEnv [irADTDecl ADTDecl { dataName = "Opt"
                                , constructors = [("Nada", []), ("Just1", [("v", TFloat)])]
                                , adtDepth = Nothing }]
      assertBool "isNada(x) is not classified as structural"
        (structural env (IRApply (IRVar "isNada") (IRVar "x")))
      assertBool "isJust1(x) is not classified as structural"
        (structural env (IRApply (IRVar "isJust1") (IRVar "x")))
      assertBool "a name bound to a constructor test is not structural"
        (structural env (IRLetIn "t" (IRApply (IRVar "isNada") (IRVar "x")) (IRVar "t")))
      assertBool "an unrelated is-prefixed call must not be structural"
        (not (structural env (IRApply (IRVar "isClose") (IRVar "x"))))
      assertBool "a per-element comparison must not be structural"
        (not (structural env (IROp OpGreaterThan (IRVar "x") (IRConst (VFloat 0.0)))))
  , testCase "a constructor-tested arm is emitted lazily, not as a torch.where" $
      -- The accessor in the taken arm belongs to `Just1`, so evaluating it
      -- eagerly on a `Nada` would raise. It must sit inside an `if:` block.
      case generateFunctionsBatched False (nullaryCtorEnv' (IRVar "sample")) of
        Left msg -> assertFailure ("batched mode refused a constructor-guarded accessor: " ++ msg)
        Right ls -> do
          assertBool ("constructor test not emitted as an if statement: " ++ unlines ls)
            (any ("if isJust1(sample):" `isInfixOf`) ls)
          assertBool ("accessor still evaluated eagerly under torch.where: " ++ unlines ls)
            (not (any (\l -> "where_anchored(" `isInfixOf` l && "v(sample)" `isInfixOf` l) ls))
  -- Task batched-adt-accessor-unguarded: the batched backend's field accessors
  -- used to be a bare `return x.v`, so a read off a sibling constructor was
  -- whatever AttributeError torch-land raised, while the interpreter and the
  -- two scalar backends all answered with 'accessorMismatchMessage'. The guard
  -- is safe despite eager select evaluation precisely because it is *weaker*
  -- than the attribute read it fronts: wherever `isinstance(x, Just1)` is
  -- False, `x.v` had already raised.
  , testCase "a batched ADT field accessor is guarded with the shared diagnostic" $
      case generateFunctionsBatched False (nullaryCtorEnv' (IRVar "sample")) of
        Left msg -> assertFailure ("batched mode refused a constructor-guarded accessor: " ++ msg)
        Right ls -> do
          assertBool ("accessor emitted unguarded: " ++ unlines ls)
            (any ("if not isinstance(x, Just1): throw(" `isInfixOf`) ls)
          assertBool ("accessor guard does not carry the shared diagnostic: " ++ unlines ls)
            (any (accessorMismatchMessage "v" "Just1" `isInfixOf`) ls)
          assertBool ("accessor guard does not append the constructor it saw: " ++ unlines ls)
            (any ("type(x).__name__" `isInfixOf`) ls)
  -- The same task's second half, and the one place the guard is not free: a
  -- field name declared by *two* constructors emitted one `def` per
  -- constructor here, which in Python is last-wins -- and, since the bare
  -- `x.f` is accidentally polymorphic over two constructors that both carry
  -- the attribute, it also *worked* on both. It no longer does. That matches
  -- 'fieldAccessorOwners' first-wins, which is what the interpreter's
  -- 'findField' and the type environment's 'lookupRType' already mean and
  -- what the scalar backends already emit; batched was the odd one out being
  -- accidentally more capable than the reference semantics. The shape is now
  -- rejected at validation (task adt-sibling-shared-field-accessor-unreachable,
  -- 'TestRejection.sharedFieldNameTests'), so this hand-built IREnv, which
  -- bypasses validation, pins only the defensive identity that remains.
  , testCase "a field name declared twice emits one accessor, owned first-wins" $
      case generateFunctionsBatched False dupFieldEnv of
        Left msg -> assertFailure ("batched mode refused a duplicated field name: " ++ msg)
        Right ls -> do
          assertEqual ("accessor emitted more than once: " ++ unlines ls) 1
            (length (filter ("def f(x):" `isInfixOf`) ls))
          assertBool ("duplicated field accessor is not owned by the first constructor: "
                      ++ unlines ls)
            (any ("if not isinstance(x, A1): throw(" `isInfixOf`) ls)
          assertBool ("the later constructor still owns an accessor: " ++ unlines ls)
            (not (any ("if not isinstance(x, B1): throw(" `isInfixOf`) ls))
  -- Task batched-nullary-adt-ctor-emitted-as-bare-class: the compiler refers to
  -- a nullary constructor by a bare 'IRVar', so an emitter that prints the name
  -- verbatim yields the *class*, which never satisfies an @is\<Ctor\>@ predicate
  -- and never compares equal to an instance. The scalar backend instantiates it
  -- (its @callableNames@); the batched one has to do the same.
  , testCase "a nullary ADT constructor is emitted as an instantiation" $
      case generateFunctionsBatched False (nullaryCtorEnv (IRVar "Nada")) of
        Left msg -> assertFailure ("batched mode refused a nullary constructor reference: " ++ msg)
        Right ls -> do
          assertBool ("nullary constructor emitted as a bare class: " ++ unlines ls)
            (any ("(Nada)()" `isInfixOf`) ls)
          assertBool ("nullary constructor still emitted bare somewhere: " ++ unlines ls)
            (not (any (\l -> "isNada(Nada)" `isInfixOf` l) ls))
  , testCase "an applied ADT constructor is left as a call, not instantiated twice" $
      -- Only the *nullary* clause fires: @Just1 x@ is already a call.
      case generateFunctionsBatched False (nullaryCtorEnv (IRApply (IRVar "Just1") (IRVar "sample"))) of
        Left msg -> assertFailure ("batched mode refused an applied constructor: " ++ msg)
        Right ls -> assertBool ("applied constructor mis-emitted: " ++ unlines ls)
                      (any ("Just1(sample)" `isInfixOf`) ls)
  -- Task batched-backend-refuses-neural-adt-constants: enumerating a neural
  -- ADT read's domain puts ADT *constants* into the kernel (the 'BTensor' an
  -- enumerated sum maps over), which 'batchedVal' had no case for, so every
  -- program combining two such reads was refused. And inside that map's body
  -- -- a comprehension element 'hoistStructural' cannot lift out of -- a
  -- constructor-tested arm reading a field was emitted as a torch.where,
  -- evaluating the accessor on the sibling constructor and raising.
  , testCase "an ADT-constant enumeration is emitted, its constructor test lazy in the map body" $
      case generateFunctionsBatched False adtDomainEnv of
        Left msg -> assertFailure ("batched mode refused an ADT-constant enumeration: " ++ msg)
        Right ls -> do
          assertBool ("ADT constants not rendered as instantiations: " ++ unlines ls)
            (any (\l -> "Nada()" `isInfixOf` l && "Just1(2.0)" `isInfixOf` l) ls)
          assertBool ("constructor-tested arm in the map body is not a lazy conditional: " ++ unlines ls)
            (any ("(v(o) if isJust1(o) else 0.0)" `isInfixOf`) ls)
          assertBool ("accessor still evaluated eagerly under torch.where: " ++ unlines ls)
            (not (any (\l -> "where_anchored(" `isInfixOf` l && "v(o)" `isInfixOf` l) ls))
  -- Task batched-bucketing-splits-on-nullary-constructors: an ADT whose
  -- constructors are all nullary is an enumeration -- its tag is a value, not a
  -- structure -- so it is emitted collapsed: one bucket for the whole ADT
  -- (`_enum`), a per-element tag behind `is_ctor`. Mixed ADTs keep the per-tag
  -- structural treatment.
  , testCase "only all-nullary ADTs are enumerations" $
      assertEqual "enumAdtNames"
        ["Color"]
        (enumAdtNames [ irADTDecl colorDecl
                      , irADTDecl ADTDecl { dataName = "Opt"
                                , constructors = [("Nada", []), ("Just1", [("v", TFloat)])]
                                , adtDepth = Nothing } ])
  , testCase "an all-nullary ADT's constructor test is not structural" $ do
      let env = adtEnvWith ["Color"] [irADTDecl colorDecl]
      assertBool "isRed(x) is still structural under enum collapse"
        (not (structural env (IRApply (IRVar "isRed") (IRVar "x"))))
      assertBool "isRed(x) must stay structural when Color is not collapsed"
        (structural (adtEnv [irADTDecl colorDecl]) (IRApply (IRVar "isRed") (IRVar "x")))
  , testCase "an all-nullary ADT is emitted collapsed, its tests per element" $
      case generateFunctionsBatched False (enumEnv (IRIf (IRApply (IRVar "isRed") (IRVar "sample"))
                                                       (IRConst (VFloat 1.0)) (IRConst (VFloat 0.0)))) of
        Left msg -> assertFailure ("batched mode refused an enumeration test: " ++ msg)
        Right ls -> do
          assertBool ("enumeration constructor carries no _enum key: " ++ unlines ls)
            (any ("_enum = \"Color\"" `isInfixOf`) ls)
          assertBool ("enumeration test does not go through is_ctor: " ++ unlines ls)
            (any ("return is_ctor(x, Red)" `isInfixOf`) ls)
          assertBool ("enumeration test still emitted as a Python if: " ++ unlines ls)
            (not (any ("if isRed(sample):" `isInfixOf`) ls))
  , testCase "an enumeration test choosing between structures falls back to per-tag buckets" $
      -- A value-dependent choice between two list shapes has no torch.where
      -- form, so collapsing Color would be refused by the dichotomy guard; the
      -- program is emitted exactly as before instead, tag in the signature.
      case generateFunctionsBatched False (enumEnv (IRIf (IRApply (IRVar "isRed") (IRVar "sample"))
                                                       (IRConst (VList EmptyList))
                                                       (IRConstruct TgCons [IRConst (VFloat 1.0), IRConst (VList EmptyList)]))) of
        Left msg -> assertFailure ("batched mode refused a tag-bucketable program: " ++ msg)
        Right ls -> do
          assertBool ("fallback still collapsed Color: " ++ unlines ls)
            (not (any ("_enum" `isInfixOf`) ls))
          assertBool ("fallback does not branch on the tag structurally: " ++ unlines ls)
            (any ("if isRed(sample):" `isInfixOf`) ls)
  , testCase "the enum fallback is per ADT: a harmless enumeration stays collapsed" $
      -- Color's test (reached through a CSE'd let, so the blame has to follow
      -- the binding) chooses between list shapes and must fall back; Size's
      -- only selects a float, so the refusal is not its doing and it keeps
      -- its one-bucket collapse. A per-program fallback loses both.
      case generateFunctionsBatched False (enumEnvWith [irADTDecl colorDecl, irADTDecl sizeDecl]
             (IRConstruct TgTuple
                [ IRLetIn "cse_0" (IRApply (IRVar "isRed") (IRDestruct AcFst (IRVar "sample")))
                    (IRIf (IRVar "cse_0") (IRConst (VList EmptyList)) oneElemList)
                , IRIf (IRApply (IRVar "isSmall") (IRDestruct AcSnd (IRVar "sample")))
                    (IRConst (VFloat 1.0)) (IRConst (VFloat 0.0)) ])) of
        Left msg -> assertFailure ("batched mode refused a tag-bucketable program: " ++ msg)
        Right ls -> do
          assertBool ("Size lost its collapse to Color's fallback: " ++ unlines ls)
            (any ("_enum = \"Size\"" `isInfixOf`) ls)
          assertBool ("Color is still collapsed: " ++ unlines ls)
            (not (any ("_enum = \"Color\"" `isInfixOf`) ls))
          assertBool ("Color's test does not branch structurally: " ++ unlines ls)
            (any ("if cse_0:" `isInfixOf`) ls)
          assertBool ("Size's test is still emitted as a Python if: " ++ unlines ls)
            (not (any ("if isSmall(" `isInfixOf`) ls))
  , testCase "a refusal no enumeration is blamed for is the uncollapsed backend's" $
      -- A value-dependent choice between list shapes whose condition reads no
      -- constructor test: uncollapsing cannot help, so the program is refused
      -- exactly as it is with nothing collapsed -- even beside a blamable one.
      -- It sits in a tensor map's body, the one place the per-structure split
      -- (task batched-value-dependent-structure-select) does not reach: at
      -- statement level it would be split rather than refused.
      let body = IRConstruct TgTuple
                   [ IRIf (IRApply (IRVar "isRed") (IRVar "sample")) (IRConst (VList EmptyList)) oneElemList
                   , IRBuiltin BMap
                       [ IRLambda "d" (IRIf (IROp OpEq (IRVar "sample") (IRVar "sample")) (IRConst (VList EmptyList)) oneElemList)
                       , IRBuiltin (BTensor [EFixed 1]) [IRConst (VFloat 1.0)] ] ]
      in case generateFunctionsBatched False (enumEnv body) of
           Right ls -> assertFailure ("batched mode accepted a structure-choosing select: " ++ unlines ls)
           Left msg -> assertEqual "refusal differs from the uncollapsed backend's"
                         (either id (const "") (batchedGuard (adtEnv [irADTDecl colorDecl]) "main" "forward" body))
                         msg
  , testCase "a list-building recursive generate degrades to a stub, not a refusal" $
      -- The one narrow exception to the hard whole-program refusal rule: a
      -- generate whose recursion *builds a list* has per-element depth (design
      -- heterogeneous-batch-inference Component 4), but refusing the whole
      -- program for it would take the program's bucketable prob/integ down too.
      case generateFunctionsBatched False (recGenEnv (IRConstruct TgCons [IRSample IRNormal, IRVar "rec_gen"])) of
        Left msg -> assertFailure ("batched mode refused a list-valued recursive generate "
                                   ++ "instead of stubbing it: " ++ msg)
        Right ls -> assertBool ("stub does not raise NotImplementedError: " ++ unlines ls)
                      (any ("NotImplementedError" `isInfixOf`) ls)
  -- Task batched-cse-lifts-fromleft-above-its-guard: CSE routinely names a
  -- structural condition through the `let cse_0 = (if isLeft(sample) then
  -- True else False) in ...` idiom. Before this fix `structural` had no case
  -- for 'IRIf', so the *value* bound to `cse_0` was judged non-structural
  -- (even though its own condition, 'IRDestruct AcIsLeft', is recognised) and `bindS`
  -- dropped `cse_0` from the structural environment. Every later use of
  -- `cse_0` as a guard then fell through to the eager torch.where emission,
  -- reaching an arm-legal `fromLeft` accessor on a `Right` sample.
  , testCase "a let-bound alias of a structural if-then-else is structural" $ do
      let env = adtEnv []
          isLeftBool = IRIf (IRDestruct AcIsLeft (IRVar "sample"))
                             (IRConst (VBool True)) (IRConst (VBool False))
      assertBool "the isLeft(sample) if-then-else idiom is not itself structural"
        (structural env isLeftBool)
      assertBool "a name bound to it is not classified as structural"
        (structural env (IRLetIn "cse_0" isLeftBool (IRVar "cse_0")))
      assertBool "a per-element if-then-else must not be structural"
        (not (structural env (IRIf (IROp OpGreaterThan (IRVar "x") (IRConst (VFloat 0.0)))
                                    (IRConst (VBool True)) (IRConst (VBool False)))))
  , testCase "an arm-legal accessor guarded by a let-bound structural alias stays lazy" $
      -- `fromLeft(sample)` is legal only under `cse_0`; emitting the guard as
      -- torch.where would evaluate it unconditionally, on every bucket.
      case generateFunctionsBatched False (structuralAliasEnv (IRVar "sample")) of
        Left msg -> assertFailure ("batched mode refused a structural-alias-guarded accessor: " ++ msg)
        Right ls -> do
          assertBool ("structural alias not emitted as an if statement: " ++ unlines ls)
            (any ("if cse_0:" `isInfixOf`) ls)
          assertBool ("accessor still evaluated eagerly under torch.where: " ++ unlines ls)
            (not (any (\l -> "where_anchored(" `isInfixOf` l && "fromLeft(sample)" `isInfixOf` l) ls))
  -- IRConstruct/IRDestruct (design ir-reengineering, slice S1a): dead code
  -- today, but 'emittable' admits every tag/accessor unconditionally, mirroring
  -- every one of their old-shape counterparts above (all of which are already
  -- accepted here).
  , testCase "IRConstruct/IRDestruct are accepted (mirror their old-shape counterparts)" $
      mapM_ assertAccepted
        [ IRConstruct TgTuple [IRVar "a", IRVar "b"]
        , IRConstruct TgCons [IRVar "a", IRVar "b"]
        , IRConstruct TgLeft [IRVar "a"]
        , IRConstruct TgRight [IRVar "a"]
        , IRDestruct AcFst (IRVar "a")
        , IRDestruct AcSnd (IRVar "a")
        , IRDestruct AcHead (IRVar "a")
        , IRDestruct AcTail (IRVar "a")
        , IRDestruct AcFromLeft (IRVar "a")
        , IRDestruct AcFromRight (IRVar "a")
        , IRDestruct AcIsLeft (IRVar "a")
        , IRDestruct AcIsRight (IRVar "a")
        , IRDestruct (AcTheta 0) (IRVar "a")
        , IRDestruct (AcSubtree 0) (IRVar "a") ]
  ]
  where
    -- A one-group environment declaring a mixed-arity ADT, whose prob method
    -- tests the given constructor reference. The ADT itself is only *consumed*
    -- (the method answers a float), which is the one shape that reaches a
    -- constructor through the batched path -- an ADT-valued query is refused.
    colorDecl = ADTDecl { dataName = "Color"
                        , constructors = [("Red", []), ("Green", []), ("Blue", [])]
                        , adtDepth = Nothing }
    sizeDecl = ADTDecl { dataName = "Size"
                       , constructors = [("Small", []), ("Large", [])]
                       , adtDepth = Nothing }
    oneElemList = IRConstruct TgCons [IRConst (VFloat 1.0), IRConst (VList EmptyList)]
    enumEnv = enumEnvWith [irADTDecl colorDecl]
    enumEnvWith decls body = mustCheck $ IREnv
      [IRFunGroup { groupName = "main", refusedVariants = []
                  , probFun = Just (IRLambda "sample" body, "")
                  , genFun = Nothing, integFun = Nothing
                  , writeLogitsFun = Nothing, normalFun = Nothing, groupDoc = ""
                  , sampleDomain = Nothing, maskVariantOf = Nothing }]
      decls
      []
    nullaryCtorEnv ctorRef = mustCheck $ IREnv
      [IRFunGroup { groupName = "main", refusedVariants = []
                  , probFun = Just (IRLambda "sample"
                      (IRIf (IRApply (IRVar "isNada") ctorRef)
                            (IRConst (VFloat 1.0)) (IRConst (VFloat 0.0))), "")
                  , genFun = Nothing, integFun = Nothing
                  , writeLogitsFun = Nothing, normalFun = Nothing, groupDoc = ""
                  , sampleDomain = Nothing, maskVariantOf = Nothing }]
      [irADTDecl ADTDecl { dataName = "Opt"
               , constructors = [("Nada", []), ("Just1", [("v", TFloat)])]
               , adtDepth = Nothing }]
      []
    -- The same declaration, with a method whose accessor is legal only in the
    -- constructor-tested arm.
    nullaryCtorEnv' q = mustCheck $ IREnv
      [IRFunGroup { groupName = "main", refusedVariants = []
                  , probFun = Just (IRLambda "sample"
                      (IRIf (IRApply (IRVar "isJust1") q)
                            (IRApply (IRVar "v") q) (IRConst (VFloat 0.0))), "")
                  , genFun = Nothing, integFun = Nothing
                  , writeLogitsFun = Nothing, normalFun = Nothing, groupDoc = ""
                  , sampleDomain = Nothing, maskVariantOf = Nothing }]
      [irADTDecl ADTDecl { dataName = "Opt"
               , constructors = [("Nada", []), ("Just1", [("v", TFloat)])]
               , adtDepth = Nothing }]
      []
    -- The same declaration, with a method summing over an enumerated domain of
    -- ADT constants -- the shape a neural ADT read's enumeration compiles to --
    -- whose body reads a field only under the constructor test.
    adtDomainEnv = mustCheck $ IREnv
      [IRFunGroup { groupName = "main", refusedVariants = []
                  , probFun = Just (IRLambda "sample"
                      (IROp OpMult (IRVar "sample")
                        (IRBuiltin (BReduce ROpAdd 0)
                          [IRBuiltin BMap
                            [ IRLambda "o" (IRIf (IRApply (IRVar "isJust1") (IRVar "o"))
                                                 (IRApply (IRVar "v") (IRVar "o"))
                                                 (IRConst (VFloat 0.0)))
                            , IRBuiltin (BTensor [EFixed 2])
                                [IRConst (VADT "Nada" []), IRConst (VADT "Just1" [VFloat 2.0])] ]])), "")
                  , genFun = Nothing, integFun = Nothing
                  , writeLogitsFun = Nothing, normalFun = Nothing, groupDoc = ""
                  , sampleDomain = Nothing, maskVariantOf = Nothing }]
      [irADTDecl ADTDecl { dataName = "Opt"
               , constructors = [("Nada", []), ("Just1", [("v", TFloat)])]
               , adtDepth = Nothing }]
      []
    -- One field name, @f@, declared by both constructors. 'fieldAccessorOwners'
    -- resolves it to the first, @A1@, which is what the interpreter's
    -- 'findField' and the type environment's 'lookupRType' already mean.
    dupFieldEnv = mustCheck $ IREnv
      [IRFunGroup { groupName = "main", refusedVariants = []
                  , probFun = Just (IRLambda "sample"
                      (IRIf (IRApply (IRVar "isA1") (IRVar "sample"))
                            (IRApply (IRVar "f") (IRVar "sample")) (IRConst (VFloat 0.0))), "")
                  , genFun = Nothing, integFun = Nothing
                  , writeLogitsFun = Nothing, normalFun = Nothing, groupDoc = ""
                  , sampleDomain = Nothing, maskVariantOf = Nothing }]
      [irADTDecl ADTDecl { dataName = "Dup"
               , constructors = [("A1", [("f", TFloat)]), ("B1", [("f", TFloat)])]
               , adtDepth = Nothing }]
      []
    -- No ADT needed: an Either-typed prob body whose accessor is legal only
    -- under a *let-bound alias* of the structural isLeft(sample) test -- the
    -- exact shape 'IROptimizer's CSE produces (`let cse_0 = (if isLeft(sample)
    -- then True else False) in ...`).
    structuralAliasEnv q = mustCheck $ IREnv
      [IRFunGroup { groupName = "main", refusedVariants = []
                  , probFun = Just (IRLambda "sample"
                      (IRLetIn "cse_0"
                          (IRIf (IRDestruct AcIsLeft q) (IRConst (VBool True)) (IRConst (VBool False)))
                          (IRIf (IRVar "cse_0") (IRDestruct AcFromLeft q) (IRConst (VFloat 0.0)))), "")
                  , genFun = Nothing, integFun = Nothing
                  , writeLogitsFun = Nothing, normalFun = Nothing, groupDoc = ""
                  , sampleDomain = Nothing, maskVariantOf = Nothing }]
      [] []
    -- A one-group environment whose only method is generate, with the given
    -- body (either self-referential or not).
    recGenEnv body = mustCheck $ IREnv
      [IRFunGroup { groupName = "rec", refusedVariants = [], genFun = Just (body, "")
                  , probFun = Nothing, integFun = Nothing
                  , writeLogitsFun = Nothing, normalFun = Nothing, groupDoc = ""
                  , sampleDomain = Nothing, maskVariantOf = Nothing }]
      [] []
    -- 'batchedGuard' is called on the raw term, *not* through 'prepBatchedBody':
    -- these rows check the guard itself, and prepping (e.g. 'stripRootGuard',
    -- 'foldConst') would rewrite away the very nodes some of them are about.
    assertRefusal needle e = case batchedGuard (adtEnv []) "g" "forward" e of
      Right () -> assertFailure ("batchedGuard accepted a node it must refuse; expected: " ++ needle)
      Left msg -> assertBool ("batched refusal does not mention " ++ show needle
                              ++ "; actual diagnostic: " ++ msg) (needle `isInfixOf` msg)
    assertAccepted e = case batchedGuard (adtEnv []) "g" "forward" e of
      Right () -> return ()
      Left msg -> assertFailure ("batchedGuard refused a node inside the fragment: " ++ msg)
    universeIR x = x : concatMap universeIR (getIRSubExprs x)
    coin = IROp OpLessThan (IRSample IRUniform) (IRConst (VFloat 0.5))
    isSplitVar (IRVar "split_uniform") = True
    isSplitVar _ = False
    -- A tensor map over a constant domain whose body chooses between two
    -- Either arms by the given condition.
    mapOverDomain c = IRBuiltin BMap
      [ IRLambda "d" (IRIf c (IRConstruct TgLeft [IRVar "d"]) (IRConstruct TgRight [IRVar "d"]))
      , IRBuiltin (BTensor [EFixed 2]) [IRConst (VFloat 1.0), IRConst (VFloat 2.0)] ]

-- ---------------------------------------------------------------------------
-- Decomposability gate: shared enumerated latent (design decomposability-gate-shared-latent)
-- ---------------------------------------------------------------------------

-- | Same pipeline as 'prepTypedFC' (parse, enum tags, RType, modality/pType),
-- minus the FC certificate this gate has no use for.
prepTypedProgSrc :: String -> Program
prepTypedProgSrc = fst . prepTypedFC

prepTypedProgFile :: FilePath -> IO Program
prepTypedProgFile path = prepTypedProgSrc <$> readFile path

-- | The outermost candidate binary-enumerable-InjF verdict found in 'main'
-- (first entry of 'injFLatentVerdicts', which walks pre-order). Every
-- fixture below has exactly one node of interest.
mainOuterVerdict :: Program -> Bool
mainOuterVerdict prog = case lookup "main" (functions prog) of
  Nothing -> error "no main function"
  Just mainExpr -> case injFLatentVerdicts mainExpr of
    ((_, verdict) : _) -> verdict
    []                 -> error "no candidate binary InjF node found in main"

-- ---------------------------------------------------------------------------
-- Cardinality guard for marginal materialization
-- (task materialization-cardinality-guard)
-- ---------------------------------------------------------------------------

-- | The tags of the outermost binary InjF node in 'main', and of its two
-- operands -- the exact three domains the materializer asks the guard about.
mainInjFTags :: Program -> ([Tag], [Tag], [Tag])
mainInjFTags prog = case lookup "main" (functions prog) of
  Nothing -> error "no main function"
  Just mainExpr -> case [ (getTypeInfo e, getTypeInfo l, getTypeInfo r)
                        | e@(Expr _ (InjF _ [l, r])) <- collect mainExpr ] of
    ((ti, lti, rti) : _) -> (tags ti, tags lti, tags rti)
    []                   -> error "no binary InjF node found in main"
  where collect e = e : concatMap collect (getSubExprs e)

-- | The tags of 'main''s body itself (after stripping the parameter lambdas).
mainBodyTags :: Program -> [Tag]
mainBodyTags prog = case lookup "main" (functions prog) of
  Nothing -> error "no main function"
  Just mainExpr -> tags (getTypeInfo (strip mainExpr))
  where strip (Expr _ (Lambda _ b)) = strip b
        strip e = e

materializationGuardTests :: TestTree
materializationGuardTests = testGroup "Cardinality guard for marginal materialization"
  [ testCase "permits mNistAdd: sum domain, both operand domains, and the operand grid" $ do
      prog <- corpusPplPath "mNistAdd" >>= prepTypedProgFile
      let (nodeTags, leftTags, rightTags) = mainInjFTags prog
          bound = defaultMaterializationCardinality
      case (materializationDomain bound nodeTags,
            materializationDomain bound leftTags,
            materializationDomain bound rightTags) of
        (Just nodeVals, Just leftVals, Just rightVals) -> do
          assertEqual "readMNist(a) ++ readMNist(b) enumerates 0..18" 19 (length nodeVals)
          assertEqual "left digit domain" 10 (length leftVals)
          assertEqual "right digit domain" 10 (length rightVals)
          assertBool "the 10x10 operand grid must be affordable to unroll"
            (withinMaterializationBudget bound (length leftVals * length rightVals))
        other -> assertFailure ("guard refused mNistAdd's domains: " ++ show other)
  , testCase "refuses a deliberately large domain at the default bound" $ do
      -- A real program, annotated by the real enum pass: the declared neural
      -- domain alone is over budget, so its marginal must not be tabulated.
      let big = [0 .. defaultMaterializationCardinality + 1] :: [Int]
          src = "neural readBig :: (Symbol -> Int) of ["
                  ++ intercalate ", " (map show big) ++ "]\nmain a = readBig(a)"
          prog = prepTypedProgSrc src
      assertEqual "domain of 10002 values is over the 10000 budget"
        Nothing (materializationDomain defaultMaterializationCardinality (mainBodyTags prog))
  , testCase "the boundary is pinned, not incidental" $ do
      let atBound  = [DiscreteValues (MultiDiscretes (map (VInt . fromIntegral) [1 .. 10 :: Int]))]
      assertBool "|domain| == bound materializes"
        (materializationDomain 10 atBound /= Nothing)
      assertEqual "|domain| == bound + 1 does not"
        Nothing (materializationDomain 9 atBound)
  , testCase "total: unannotated, continuous and unresolved domains all refuse" $ do
      let bound = defaultMaterializationCardinality
      assertEqual "no DiscreteValues tag at all"
        Nothing (materializationDomain bound [])
      assertEqual "a continuous leaf has no finite enumeration"
        Nothing (materializationDomain bound [DiscreteValues MultiContinuous])
      assertEqual "a partly-continuous tuple enumerates only a discrete residue"
        Nothing (materializationDomain bound
                  [DiscreteValues (MultiTuple (MultiDiscretes [VInt 0]) MultiContinuous)])
      assertEqual "an unresolved auto-placeholder is not a domain"
        Nothing (materializationDomain bound [DiscreteValues MultiAuto])
      assertEqual "an unresolved recursive type reference is not a domain"
        Nothing (materializationDomain bound [DiscreteValues (MultiTypeRef "T")])
      assertEqual "an empty enumeration is not a domain"
        Nothing (materializationDomain bound [DiscreteValues (MultiDiscretes [])])
  , testCase "a non-positive budget is the off-switch" $ do
      prog <- corpusPplPath "mNistAdd" >>= prepTypedProgFile
      let (nodeTags, _, _) = mainInjFTags prog
      assertEqual "cardinality 0 refuses everything"
        Nothing (materializationDomain 0 nodeTags)
  ]

-- ---------------------------------------------------------------------------
-- Tier 0 marginal materialization (task materialize-discrete-marginals)
-- ---------------------------------------------------------------------------

-- | Materialization off, via the cardinality guard's own off-switch.
noMaterializationConfig :: CompilerConfig
noMaterializationConfig = defaultCompilerConfig { materializationCardinality = 0 }

-- ---------------------------------------------------------------------------
-- Strict comparisons on an Int in the set-witness engine (task
-- set-witness-int-comparison-boundary-non-strict)
-- ---------------------------------------------------------------------------

-- | At budget 0 a discrete let is not densely enumerated, so a comparison on
-- it reaches the set-witness engine's intervals. @v < 2@ on an Int used to be
-- measured as @v <= 2@, its negation as @v > 2@.
setWitnessIntBoundaryTests :: TestTree
setWitnessIntBoundaryTests = testGroup "set-witness Int comparison boundaries (budget 0)"
  [ testCase "every comparison shape counts the atom on the bound on the right side" $ do
      -- P(v=1) = 0.3, P(v=2) = 0.35, P(v=3) = 0.35.
      let mix = "(if Uniform < 0.3 then 1 else (if Uniform < 0.5 then 2 else 3))"
          cases = [ ("v < 2", 0.3), ("v > 2", 0.35), ("2 > v", 0.3), ("2 < v", 0.35)
                  , ("v + 1 < 3", 0.3)            -- plusI transport
                  , ("-v < -2", 0.35)             -- negI: decreasing, ends swap
                  , ("(v > 1) && (v < 3)", 0.35)  -- intersection [2, 2]
                  , ("(v < 3) && (1 < v)", 0.35) ]
      forM_ cases $ \(cond, expected) -> do
        prog <- parseOrFail ("main = draw v = " ++ mix ++ " in if " ++ cond ++ " then 1 else 0")
        forM_ [ ("default", defaultCompilerConfig), ("budget 0", noMaterializationConfig) ] $ \(nm, conf) -> do
          p1 <- probUnder conf prog [] (VInt 1)
          p0 <- probUnder conf prog [] (VInt 0)
          assertBool (cond ++ ", " ++ nm ++ ": p(1) = " ++ show expected ++ ", got " ++ show p1)
            (abs (p1 - expected) < 1e-9)
          assertBool (cond ++ ", " ++ nm ++ ": p(0) = " ++ show (1 - expected) ++ ", got " ++ show p0)
            (abs (p0 - (1 - expected)) < 1e-9)
        lp <- probUnder (noMaterializationConfig { logSpace = True }) prog [] (VInt 1)
        assertBool (cond ++ ", budget 0 log space: exp(log p(1)) = " ++ show expected ++ ", got " ++ show (exp lp))
          (abs (exp lp - expected) < 1e-9)
  , testCase "an empty Int interval is impossible" $ do
      prog <- parseOrFail "main = draw v = (if Uniform < 0.3 then 1 else 2) in if v < 1 then 1 else 0"
      case runProb noMaterializationConfig prog [] (VInt 1) of
        Right r -> assertEqual "p(1) of v < 1 over {1, 2}" (Just True) (resultImpossible r)
        other   -> assertFailure ("expected a probability tuple, got: " ++ show other)
  , testCase "the observeContinuousEquals pair answers the correct column on every scalar backend" $ do
      -- An Int whose atom is a density-weighted point (`Normal == c`), so the
      -- interval measure must subtract whole results: [2, inf] is the mass 1
      -- minus a density, which is the mass. The letfree `Right ANY` row is
      -- left out: the letfree CDF at 1 answers a possible zero mass at dim 0
      -- rather than the density, a convention of the InjF engine's cumulative
      -- `IfThenElse` (task letfree-cdf-density-atom-reports-zero-mass).
      let impossibleA = Answered 0.0 0 True
          rightI k = VEither (Right (VInt k))
          leftU = VEither (Left VUnit)
          rows = [ ("observeContinuousEqualsLetfree",
                     [ (rightI 1, Answered 0.3520653267642995 1 False)
                     , (rightI 2, impossibleA)
                     , (leftU,    Answered 1.0 0 False) ])
                 -- its if-flip answers the same (task
                 -- null-set-conventions-not-preserved-under-negation)
                 , ("observeNegatedContinuousEqualsLetfree",
                     [ (rightI 1, Answered 0.3520653267642995 1 False)
                     , (rightI 2, impossibleA)
                     , (leftU,    Answered 1.0 0 False) ])
                 , ("observeContinuousEqualsLetBound",
                     [ (rightI 0, Answered 0.3989422804014327 1 False)
                     , (rightI 2, impossibleA)
                     , (leftU,    Answered 1.0 0 False)
                     , (VEither (Right VAny), Answered 0.3989422804014327 1 False) ]) ]
      acs <- forM rows $ \(name, qs) -> do
        prog <- loadCorpusProgram name
        env <- either (\e -> assertFailure (name ++ ": " ++ show e)) return (compile noMaterializationConfig prog)
        logEnv <- either (\e -> assertFailure (name ++ ": " ++ show e)) return
                    (compile noMaterializationConfig { logSpace = True } prog)
        forM_ qs $ \(s, want) -> do
          let got = interpreterAnswer prog env [] (QProb s)
          assertBool (name ++ " interpreter at " ++ show s ++ ": want " ++ show want ++ ", got " ++ show got)
            (maybe False (answersAgree want) got)
          let gotLog = interpreterAnswer prog logEnv [] (QProb s)
              wantLog = case want of
                Answered p d i -> Answered (log p) d i
                other          -> other
          assertBool (name ++ " interpreter (log space) at " ++ show s ++ ": want " ++ show wantLog ++ ", got " ++ show gotLog)
            (maybe False (answersAgree wantLog) gotLog)
        return (AgreementCase prog env [] [] [(QProb s, want) | (s, want) <- qs])
      pyD <- runPythonBatch acs
      assertBool (concatMap renderDisagreement pyD) (null pyD)
      withJulia "Internals julia arm" () $ \jl -> do
        jlD <- runJuliaBatch jl acs
        assertBool (concatMap renderDisagreement jlD) (null jlD)
  , testCase "normal and writeLogits body queries round-trip through every scalar backend, and a wrong vector disagrees" $ do
      -- Task backend-agreement-writelogits-and-normal-functions: the body
      -- queries' "V" output lines are parsed and compared slot by slot. The
      -- wrong-vector half keeps the comparison from passing vacuously.
      let rows = [ ("main = Normal * 3.0 + 1.0", [QNormal "main" [], QWriteLogits "main" []])
                 , ("main = Uniform < 0.3", [QWriteLogits "main" []]) ]
      acs <- forM rows $ \(src, qs) -> do
        prog <- parseOrFail src
        env <- either (\e -> assertFailure (src ++ ": " ++ show e)) return (compile defaultCompilerConfig prog)
        answered <- forM qs $ \q -> case interpreterBodyAnswer prog env [] q of
          Just a -> return (q, a)
          Nothing -> assertFailure (src ++ ": the interpreter does not answer " ++ show q)
        return (AgreementCase prog env [] [] answered)
      case acQueries (head acs) of
        ((_, a) : _) -> assertBool ("main_normal of Normal * 3 + 1 is (1, 3), got " ++ show a)
                          (answersAgree a (AnsweredVec [Just 1.0, Just 3.0]))
        [] -> assertFailure "no answered query"
      let wrong = [ c { acQueries = [ (q, AnsweredVec [Just 1.0, Just 4.0]) | (q@(QNormal _ _), _) <- acQueries c ] }
                  | c <- take 1 acs ]
          check run = do
            ds <- run acs
            assertBool (concatMap renderDisagreement ds) (null ds)
            dsWrong <- run wrong
            assertEqual "a wrong (mu, sigma) is one disagreement" 1 (length dsWrong)
      check runPythonBatch
      withJulia "Internals julia arm" () (check . runJuliaBatch)
  , testCase "a batch holding the same program twice loads each copy as its own module on every scalar backend" $ do
      -- Task fuzz-backends-agree-julia-module-fails-to-load (Slow
      -- prop_Fuzz_BackendsAgree, seed 457137): a fuzz batch drew
      -- `main = False` twice, the Julia harness named both modules after the
      -- first copy's index, and every query against the second raised
      -- `UndefVarError: Prog17`.
      let srcs = ["main = False", "main = Uniform < 0.3", "main = False"]
      acs <- forM srcs $ \src -> do
        prog <- parseOrFail src
        env <- either (\e -> assertFailure (src ++ ": " ++ show e)) return (compile defaultCompilerConfig prog)
        answered <- forM [VBool False, VBool True] $ \v -> case interpreterAnswer prog env [] (QProb v) of
          Just a -> return (QProb v, a)
          Nothing -> assertFailure (src ++ ": the interpreter does not answer at " ++ show v)
        return (AgreementCase prog env [] [] answered)
      let check run = do
            ds <- run acs
            assertBool (concatMap renderDisagreement ds) (null ds)
      check runPythonBatch
      withJulia "Internals julia arm" () (check . runJuliaBatch)
  , testCase "generate samples round-trip through every scalar backend and land in the interpreter's support, and an off-support or mistyped sample disagrees" $ do
      -- Task backend-agreement-generate-support. Each row's samples are
      -- decoded as its return type and judged by the interpreter's
      -- probability function. The ADT rows name constructors the backends
      -- mangle (Any, Nil); the shared-draw row is the sharing class the
      -- check exists for: a re-evaluated let would give (True, False).
      let rows = [ ("main = Normal * 2.0 + 1.0", TFloat)
                 , ("main = if Uniform < 0.3 then 1 else 2", TInt)
                 , ("main = draw x = Uniform < 0.5 in (x, x)", Tuple TBool TBool)
                 , ("main = if Uniform < 0.4 then left Uniform else right (Uniform < 0.5)", TEither TFloat TBool)
                 , ("main = if Uniform < 0.5 then [1, 2] else [3]", ListOf TInt)
                 , ("data Box = Any | Possible | Nil\nmain = if Uniform < 0.3 then Any else (if Uniform < 0.5 then Possible else Nil)", TADT "Box")
                 , ("data Mix = Zero | Two ma::Int, mb::Bool\nmain = if Uniform < 0.5 then Zero else Two 1 (Uniform < 0.5)", TADT "Mix") ]
          gens rt = [ (QGen k rt [], Generates) | k <- [1 .. 4] ]
      acs <- forM rows $ \(src, rt) -> do
        prog <- parseOrFail src
        env <- either (\e -> assertFailure (src ++ ": " ++ show e)) return (compile defaultCompilerConfig prog)
        return (AgreementCase prog env [] [] (gens rt))
      shared <- parseOrFail "main = draw x = Uniform < 0.5 in (x, x)"
      sharedEnv <- either (\e -> assertFailure (show e)) return (compile defaultCompilerConfig shared)
      case interpreterAnswer shared sharedEnv [] (QProb (VTuple (VBool True) (VBool False))) of
        Just (Answered _ _ True) -> return ()
        other -> assertFailure ("the interpreter must call (True, False) impossible for a shared draw, got " ++ show other)
      -- An env whose generate is another program's: Uniform + 5 sampled,
      -- Uniform's probability function judging.
      unitProg <- parseOrFail "main = Uniform"
      unitEnv <- either (\e -> assertFailure (show e)) return (compile defaultCompilerConfig unitProg)
      shiftedEnv <- parseOrFail "main = Uniform + 5.0" >>= either (\e -> assertFailure (show e)) return . compile defaultCompilerConfig
      let CheckedEnv (IREnv ugs ud uc) = unitEnv
          CheckedEnv (IREnv sgs _ _) = shiftedEnv
          shiftedGen = genFun (head [ g | g <- sgs, groupName g == "main" ])
          offEnv = mustCheck $ IREnv [ if groupName g == "main" then g { genFun = shiftedGen } else g | g <- ugs ] ud uc
          offCase = AgreementCase unitProg offEnv [] [] (gens TFloat)
          mistyped = AgreementCase unitProg unitEnv [] [] (gens TInt)
          check run = do
            (ds, outcomes) <- run acs
            assertBool (concatMap renderDisagreement ds) (null ds)
            assertEqual "every sample decodes and lies in the support" (replicate (4 * length rows) "in support") outcomes
            (dsOff, _) <- run [offCase]
            assertBool ("Uniform + 5 sampled, Uniform judging: 4 off-support samples, got " ++ concatMap renderDisagreement dsOff)
              (length dsOff == 4 && all (offSupportAnswer . dBackendA) dsOff)
            (dsTy, _) <- run [mistyped]
            assertBool ("a Float decoded as an Int: 4 undecodable samples, got " ++ concatMap renderDisagreement dsTy)
              (length dsTy == 4 && all (undecodable . dBackendA) dsTy)
          offSupportAnswer (BadSample why) = "off the interpreter's support" `isPrefixOf` why
          offSupportAnswer _ = False
          undecodable (BadSample why) = "undecodable sample" `isPrefixOf` why
          undecodable _ = False
      check runPythonBatchWith
      withJulia "Internals julia arm" () (check . runJuliaBatchWith)
  , testCase "a backend raising at a generate query is no disagreement where the interpreter's generate also fails on some path" $ do
      -- Task slow-fuzz-seed-findings-2026-10-06, BackendsAgree seed 194375:
      -- a raise (there @head@ of an empty list) on a 5% arm slipped past the interpreter's
      -- ten reference draws, and a backend's seed then took it (Julia raises,
      -- Python returns None).
      let caseOf src = do
            prog <- partialReads <$> parseOrFail ("data Obj = Nil | Obj size :: Int\n" ++ src)
            env <- either (\e -> assertFailure (src ++ ": " ++ show e)) return (compile defaultCompilerConfig prog)
            return (AgreementCase prog env [] [] [ (QGen k TInt [], Generates) | k <- [1 .. 4] ])
      rare <- caseOf "main = if Uniform < 0.95 then 1 else size Nil"
      total <- caseOf "main = if Uniform < 0.5 then 1 else 2"
      always <- caseOf "main = if Uniform < 2.0 then size Nil else 1"
      rareFails <- interpreterGenerateFails rare []
      assertBool "a 5% failing arm is found" rareFails
      totalFails <- interpreterGenerateFails total []
      assertBool "a total program does not fail" (not totalFails)
      let check run = do
            (ds, outcomes) <- run [always]
            assertBool (concatMap renderDisagreement ds) (null ds)
            assertEqual "every failure is excused" (replicate 4 "backend failed where the interpreter's generate also fails") outcomes
      check runPythonBatchWith
      withJulia "Internals julia arm" () (check . runJuliaBatchWith)
  , testCase "the batched arm round-trips structure-of-arrays and bucketed batches, and a wrong answer disagrees" $ do
      -- Task backend-agreement-batched-arm. The prob points include ANY, so
      -- they go through the bucketing wrapper; the integrate points are one
      -- float32 structure-of-arrays literal, and 0.1 is not a float32, so
      -- it is answered at the rounded point ('float32Point').
      mpy <- findTorchPython
      case mpy of
        Nothing -> noTorch "batched arm round trip" >>= maybe (return ()) assertFailure
        Just py -> do
          prog <- parseOrFail "main = if Uniform < 0.3 then Normal * 2.0 else Uniform + 3.0"
          env <- either (\e -> assertFailure (show e)) return (compile defaultCompilerConfig prog)
          let queries pts = [ (q, a) | q <- pts, Just a <- [interpreterAnswer prog env [] q] ]
              exact = [QProb (VFloat 0.5), QProb (VFloat 3.5), QProb VAny, QInteg (VFloat 0.75), QInteg (VFloat 3.25)]
              mk qs = do
                r <- prepareBatchedCase [] (AgreementCase prog env [] [] qs)
                either (\why -> assertFailure ("not batched-eligible: " ++ why)) return r
          assertEqual "the interpreter answers every point" 6 (length (queries (QInteg (VFloat 0.1) : exact)))
          agreeing <- mk (queries (QInteg (VFloat 0.1) : exact))
          ds <- runBatchedPythonBatch py [agreeing]
          assertBool (concatMap renderDisagreement ds) (null ds)
          let nudge (q, Answered p d i) = (q, Answered (p + 0.25) d i)
              nudge qa = qa
          wrong <- mk (map nudge (queries exact))
          dsWrong <- runBatchedPythonBatch py [wrong]
          assertEqual "every nudged answer is a disagreement" (length exact) (length dsWrong)
  ]

-- | A literal mock-NN parameter: the digit distribution, padded to the ten
-- logits @readMNist@'s partition plan expects (see MockNN's @(2, [..])@ form).
mockDigits :: [Double] -> IRValue
mockDigits ps = VTuple (VInt 2) (constructVList (map VFloat (take 10 (ps ++ repeat 0.0))))

-- | p(main = sample) of a corpus program under a given config, as a Double.
probUnder :: CompilerConfig -> Program -> [IRValue] -> IRValue -> IO Double
probUnder conf prog params sample = case runProb conf prog params sample of
  Right (VProbDim pr _) -> return pr
  other -> assertFailure ("expected a probability tuple, got: " ++ show other)

-- | cdf(main <= sample) of a corpus program under a given config.
cumulUnder :: CompilerConfig -> Program -> [IRValue] -> IRValue -> IO Double
cumulUnder conf prog params sample = case runInteg conf prog params sample of
  Right (VProbDim pr _) -> return pr
  other -> assertFailure ("expected a probability tuple, got: " ++ show other)

-- | Does the compiled program contain materialized marginal cells?
compilesWithCells :: CompilerConfig -> Program -> IO Bool
compilesWithCells conf prog = case compile conf prog of
  Left err -> assertFailure ("compilation failed: " ++ show err)
  Right ir -> return ("mat_cell" `isInfixOf` show ir)

digits3, digits4 :: [IRValue]
digits3 = [mockDigits [0.7, 0.3], mockDigits [0.6, 0.4], mockDigits [0.5, 0.5]]
digits4 = digits3 ++ [mockDigits [0.5, 0.5]]

materializationTests :: TestTree
materializationTests = testGroup "Tier 0 marginal materialization"
  [ testCase "fires on a three-term chain, and the guard's off-switch stops it" $ do
      prog <- loadCorpusProgram "mNistAdd3"
      onCells  <- compilesWithCells defaultCompilerConfig prog
      offCells <- compilesWithCells noMaterializationConfig prog
      assertBool "a 3-term chain's left operand must be tabulated" onCells
      assertBool "cardinality 0 must fall back to point-query re-descent" (not offCells)
  , testCase "does NOT fire on a two-term chain: neither operand is nested" $ do
      -- Tabulating the queried node itself would be a pessimization (its point
      -- query costs |D_left|, its table |D_left| * |D_node|), so a flat program's
      -- emitted IR must be untouched -- byte for byte, not just numerically.
      prog <- loadCorpusProgram "mNistAdd"
      cells <- compilesWithCells defaultCompilerConfig prog
      assertBool "a flat two-term add must not be materialized" (not cells)
      case (compile defaultCompilerConfig prog, compile noMaterializationConfig prog) of
        (Right onIR, Right offIR) ->
          assertEqual "two-term add: emitted IR identical with and without materialization"
            (show offIR) (show onIR)
        _ -> assertFailure "compilation failed"
  , testCase "materialized == re-descended, value for value (probability)" $ do
      -- The tables are built by evaluating the InjF forward over the operand
      -- grid, accumulating in the same order the enumeration loop does, so this
      -- is exact equality rather than a tolerance comparison.
      prog3 <- loadCorpusProgram "mNistAdd3"
      prog4 <- loadCorpusProgram "mNistAdd4"
      forM_ [(prog3, digits3, [0 .. 5]), (prog4, digits4, [0 .. 6])] $ \(prog, params, qs) ->
        forM_ qs $ \q -> do
          matP <- probUnder defaultCompilerConfig    prog params (VInt q)
          refP <- probUnder noMaterializationConfig  prog params (VInt q)
          assertEqual ("p(" ++ show q ++ ") must not move") refP matP
  , testCase "materialized == re-descended, value for value (cumulative)" $ do
      prog3 <- loadCorpusProgram "mNistAdd3"
      forM_ [0 .. 4] $ \q -> do
        matC <- cumulUnder defaultCompilerConfig   prog3 digits3 (VInt q)
        refC <- cumulUnder noMaterializationConfig prog3 digits3 (VInt q)
        assertEqual ("cdf(" ++ show q ++ ") must not move") refC matC
  , testCase "topK: materialization prunes exactly what the in-loop cutoff prunes" $ do
      -- The required relationship, stated as a property: table-local pruning
      -- drops no more mass than accProb pruning would. It holds by identity --
      -- accProb is only modified at an IfThenElse, so every level of an enum
      -- chain shares one accProb, and the per-term guard is the same test on
      -- the same value. A threshold that visibly bites (0.15 against digit
      -- masses of 0.7/0.3/0.5) is the interesting case, not a vacuous one.
      prog <- loadCorpusProgram "mNistAdd3"
      forM_ [0.0, 0.15, 0.3] $ \thresh -> do
        let onConf  = defaultCompilerConfig   { topKThreshold = Just thresh }
            offConf = noMaterializationConfig { topKThreshold = Just thresh }
        forM_ [0 .. 4] $ \q -> do
          matP <- probUnder onConf  prog digits3 (VInt q)
          refP <- probUnder offConf prog digits3 (VInt q)
          assertEqual ("topK " ++ show thresh ++ ", p(" ++ show q ++ ")") refP matP
  , testCase "log space: materialized == re-descended" $ do
      prog <- loadCorpusProgram "mNistAdd3"
      forM_ [0 .. 4] $ \q -> do
        matP <- probUnder (defaultCompilerConfig   { logSpace = True }) prog digits3 (VInt q)
        refP <- probUnder (noMaterializationConfig { logSpace = True }) prog digits3 (VInt q)
        assertEqual ("logSpace p(" ++ show q ++ ")") refP matP
  , testCase "branch counting is unaffected by materialization" $ do
      -- The enumeration paths already discard a sub-result's branch count (they
      -- read the probability only), so a tabulated operand must not change the
      -- node's own count either.
      prog <- loadCorpusProgram "mNistAdd3"
      forM_ [0 .. 4] $ \q -> do
        let bcConf' c = c { SPLL.CompilerConfig.countBranches = True }
        matR <- return (runProb (bcConf' defaultCompilerConfig)   prog digits3 (VInt q))
        refR <- return (runProb (bcConf' noMaterializationConfig) prog digits3 (VInt q))
        case (matR, refR) of
          (Right (VProbDimBC mp _ mbc), Right (VProbDimBC rp _ rbc)) -> do
            assertEqual ("p(" ++ show q ++ ") under -c") rp mp
            assertEqual ("branch count at " ++ show q) rbc mbc
          other -> assertFailure ("expected branch-counted tuples, got: " ++ show other)
  , testGroup "leaves judged on their folded size (task and-chain-exponential-over-random-operands)"
      -- A left-nested chain of Q forward-only Bool ops re-descends its left
      -- operand once per value of the right, 2^Q per call, unless the operands
      -- are tabulated. Every leaf here is ~180-230 IR nodes raw -- over
      -- 'maxTabulatedLeafNodes' -- but 1-50 once its constant key is folded,
      -- which is what decides whether it is a leaf worth copying.
      [ testCase "an && chain over a shared enumerated latent is tabulated" $ do
          prog <- parseOrFail (boolChainSrc "&&" 6 sharedLeaf)
          cells <- compilesWithCells defaultCompilerConfig prog
          assertBool "the chain's nested operands must be materialized" cells
      , testCase "an && chain over independent if-spelled Bernoullis is tabulated" $ do
          prog <- parseOrFail (boolChainSrc "&&" 6 "(if Uniform < 0.1 then False else True)")
          cells <- compilesWithCells defaultCompilerConfig prog
          assertBool "the chain's nested operands must be materialized" cells
      , testCase "an || chain is tabulated the same way" $ do
          prog <- parseOrFail (boolChainSrc "||" 6 sharedLeaf)
          cells <- compilesWithCells defaultCompilerConfig prog
          assertBool "the chain's nested operands must be materialized" cells
      , testCase "an ADT-field leaf under a shared enumerated ADT latent is tabulated" $ do
          prog <- parseOrFail $ "data Person = P a0::Bool, a1::Bool\n"
            ++ "main = draw p = P (Uniform < 0.5) (Uniform < 0.3) in (p, "
            ++ intercalate " && " (replicate 6 "(if Uniform < 0.1 then (not (a0 p)) else (a1 p))") ++ ")"
          cells <- compilesWithCells defaultCompilerConfig prog
          assertBool "the chain's nested operands must be materialized" cells
      , testCase "materialized == re-descended at every query value, and == hand value" $
          forM_ ["&&", "||"] $ \op -> do
            prog <- parseOrFail (boolChainSrc op 6 sharedLeaf)
            forM_ [(b, v) | b <- [True, False], v <- [True, False]] $ \(b, v) -> do
              let q = VTuple (VBool b) (VBool v)
              matP <- probUnder defaultCompilerConfig   prog [] q
              refP <- probUnder noMaterializationConfig prog [] q
              -- Not exact equality, unlike the mNistAdd cases above: on an
              -- if-spelled Bool leaf the tabulated and re-descended sums
              -- differ in the last ulp or two. That is a property of
              -- materializing this shape at all, not of the folded-size
              -- gate -- it reproduces on the unmodified compiler with the
              -- leaf cap raised so the old path tabulates the same leaves.
              assertBool (op ++ ": p" ++ show (b, v) ++ " must not move: "
                            ++ show refP ++ " re-descended vs " ++ show matP ++ " tabulated")
                (abs (matP - refP) <= 1e-12 * max 1 (abs refP))
            -- Given b, each leaf equals b w.p. 0.9, independently; so the
            -- conjunction is b-valued w.p. 0.9^6 when b = True.
            when (op == "&&") $ do
              pTT <- probUnder defaultCompilerConfig prog [] (VTuple (VBool True) (VBool True))
              assertBool ("p(True, True) = 0.5 * 0.9^6, got " ++ show pTT)
                (abs (pTT - 0.5 * 0.9 ^ (6 :: Int)) < 1e-12)
      , testCase "the total unrolling is still judged on the raw size" $ do
          -- Two cells of a ~190-node leaf is ~380 raw nodes: over a budget of
          -- 300 the leaf must decline even though each copy folds small,
          -- because the global optimizer receives the copies raw.
          prog <- parseOrFail (boolChainSrc "&&" 6 sharedLeaf)
          cells <- compilesWithCells (defaultCompilerConfig { materializationCardinality = 300 }) prog
          assertBool "a raw total over the budget must not be tabulated" (not cells)
      ]
  , testGroup "literal data counts as one node (task batched-count-chain-enumeration-factorial)"
      -- A count chain over neural ADT reads, @match (readAttrs s1) ++ ...@: each
      -- leaf enumerates the 97-value Attrs domain, whose tensor literal is ~98
      -- of the leaf's ~138 folded nodes. Counted node for node that is over
      -- 'maxTabulatedLeafNodes', the table is declined, and under --batched
      -- (which cannot prune residuals lazily) an n-slot chain cost n! per call.
      [ testCase "a 3-slot neural ADT count chain is tabulated, scalar and batched" $ do
          prog <- parseOrFail (attrsCountSrc 3)
          forM_ [defaultCompilerConfig, defaultCompilerConfig { batched = True }] $ \conf -> do
            cells <- compilesWithCells conf prog
            assertBool "the chain's nested operand must be materialized" cells
      , testCase "materialized == re-descended at every count" $ do
          prog <- parseOrFail (attrsCountSrc 3)
          let attrs ps = VTuple (VInt 2) (constructVList (map VFloat ps))
              -- [Nil, Obj | Cube, Sphere, Cylinder | Small, Large | 8 colours | Rubber, Metal]
              slot nil green = attrs ([nil, 1 - nil, 0.2, 0.3, 0.5, 0.6, 0.4]
                                      ++ [0.1, 0.1, green, 0.1, 0.1, 0.1, 0.1, 0.4 - green] ++ [0.7, 0.3])
              params = [slot 0.2 0.25, slot 0.5 0.1, slot 0.9 0.3]
          forM_ [0 .. 3] $ \q -> do
            matP <- probUnder defaultCompilerConfig   prog params (VInt q)
            refP <- probUnder noMaterializationConfig prog params (VInt q)
            assertBool ("p(" ++ show q ++ ") must not move: " ++ show refP ++ " re-descended vs "
                          ++ show matP ++ " tabulated")
              (abs (matP - refP) <= 1e-12)
      ]
  ]
  where
    attrsCountSrc :: Int -> String
    attrsCountSrc n = unlines
      [ "data Shape = Cube | Sphere | Cylinder"
      , "data Size = Small | Large"
      , "data Color = Red | Blue | Green | Yellow | Grey | Brown | Cyan | Purple"
      , "data Material = Rubber | Metal"
      , "data Attrs = Nil | Obj shape::Shape, size::Size, color::Color, material::Material"
      , "neural readAttrs :: (Symbol -> Attrs) of {Nil | Obj {Cube | Sphere | Cylinder} {Small | Large} "
          ++ "{Red | Blue | Green | Yellow | Grey | Brown | Cyan | Purple} {Rubber | Metal}}"
      , "match o = case o of { Nil -> 0; Obj _ _ c _ -> if isGreen c then 1 else 0 }"
      , "main " ++ unwords [ "s" ++ show i | i <- [1 .. n] ] ++ " = "
          ++ intercalate " ++ " [ "(match (readAttrs s" ++ show i ++ "))" | i <- [1 .. n] ]
      ]
    sharedLeaf = "(if Uniform < 0.1 then (not b) else b)"
    boolChainSrc op n leaf =
      "main = draw b = Uniform < 0.5 in (b, " ++ intercalate (" " ++ op ++ " ") (replicate n leaf) ++ ")"

-- | p(main = sample) under the given family's extra probability-mode group
-- ("main_map" for 'SRMaxProduct'), as a Double. Mirrors 'probUnder', but reads
-- the extra group 'IRCompiler.hs's 'extraFunGroups' compiles alongside the
-- ordinary one rather than "main" itself -- see 'SPLL.Semiring.semiringSuffix'
-- for the name mapping.
extraProbUnder :: SemiringFamily -> CompilerConfig -> Program -> [IRValue] -> IRValue -> IO Double
extraProbUnder fam conf prog params sample = case compile conf { extraSemirings = [fam] } prog of
  Left err -> assertFailure ("compilation failed: " ++ show err)
  Right ir -> case runProbNamedC prog ir ("main_" ++ semiringSuffix fam) params sample of
    Right (VProbDim pr _) -> return pr
    other -> assertFailure ("expected a probability tuple from the extra group, got: " ++ show other)

-- | Parse a source string or fail the test with the parse error.
parseOrFail :: String -> IO Program
parseOrFail src = case tryParseProgram "<test>" src of
  Left err -> assertFailure ("Parse failed: " ++ show err)
  Right p  -> return p

-- | Task semiring-second-instance-and-kbest, decision question 1.
--
-- Satisfiability ("does this query value have any derivation at all?") needs NO
-- semiring of its own: it is already answered, soundly, by the impossibility
-- flag every probability-mode result carries ('resultImpossible'). These cases
-- pin that, because the claim is load-bearing -- it is the reason the task
-- shipped no boolean 'SemiringFamily'.
--
-- Why it works where a *counting* semiring does not, which is the whole finding:
-- possibility is a function of the real probability, so it can ride the
-- sum-product computation and inherit its correctness. Multiplicity is not, so
-- model counting cannot -- it must reweight leaves to unit, which destroys the
-- probability-conservation law that @p(cond=False) = 1 - p(cond=True)@ depends
-- on. Cases B/C/D below are exactly the shapes that expose the difference: one
-- branch has zero models, and a leaf-reweighting counting semiring reports 1
-- for it (measured, see the task write-up) while the flag correctly reports
-- impossible.
semiringSatisfiabilityTests :: TestTree
semiringSatisfiabilityTests = testGroup "Satisfiability via the impossibility flag"
  [ testCase "both branches reachable: neither value is impossible" $ do
      -- The exact program whose count() the first counting attempt got wrong.
      prog <- parseOrFail "main = if Uniform < 0.5 then 1.0 else 2.0"
      expectSat prog 1.0 False
      expectSat prog 2.0 False
  , testCase "condition always true: the else-branch value is impossible" $ do
      prog <- parseOrFail "main = if Uniform < 2.0 then 1.0 else 2.0"
      expectSat prog 1.0 False
      expectSat prog 2.0 True
  , testCase "condition always false: the then-branch value is impossible" $ do
      prog <- parseOrFail "main = if Uniform < 0.0 then 1.0 else 2.0"
      expectSat prog 1.0 True
      expectSat prog 2.0 False
  , testCase "deterministic condition: the untaken branch is impossible" $ do
      prog <- parseOrFail "main = if 0.1 < 0.5 then 1.0 else 2.0"
      expectSat prog 1.0 False
      expectSat prog 2.0 True
  , testCase "a value the program cannot produce at all is impossible" $ do
      prog <- parseOrFail "main = if Uniform < 0.5 then 1.0 else 2.0"
      expectSat prog 7.0 True
  ]

-- | Assert the impossibility flag of @p(sample)@, and -- since the two must
-- agree for the flag to mean anything -- that a possible point has nonzero
-- probability and an impossible one has zero.
expectSat :: Program -> Double -> Bool -> IO ()
expectSat prog q expected =
  case runProb defaultCompilerConfig prog [] (VFloat q) of
    Left err -> assertFailure ("compilation/run failed: " ++ show err)
    Right v -> do
      assertEqual ("imposs flag at p(" ++ show q ++ ")") (Just expected) (resultImpossible v)
      case v of
        VProbDim pr _ -> assertBool
          ("p(" ++ show q ++ ") = " ++ show pr ++ " disagrees with imposs = " ++ show expected)
          (if expected then pr == 0 else pr > 0)
        _ -> assertFailure ("expected a probability tuple, got: " ++ show v)

-- | Task semiring-parametric-marginals: the max-product (MAP) semiring, which
-- swaps 'prodP'/'mixP'/'enumSumP''s mixture-combine (⊕) from sum/log-sum-exp to
-- max, computing the probability of a query value's single most likely
-- derivation instead of the total over every derivation. Each case below is
-- independently hand-derived (not cross-checked against the compiler's own
-- sum-product output beyond the "single derivation, no divergence expected"
-- sanity checks), and each pins one of the three structurally different sites
-- the mixture-combine reaches -- 'mixWith' (an ordinary 'IfThenElse'),
-- 'enumSumP' via the double-enumeration ("enumerate-both") path, and 'enumSumP'
-- via Tier 0's materialized-marginal convolution ('convolveTables') -- since
-- MAP reuses the identical machinery at each and a bug can be specific to one.
semiringMapTests :: TestTree
semiringMapTests = testGroup "Semiring: max-product (MAP)"
  [ testCase "does not change the ordinary (sum-product) group at all" $ do
      -- extraSemirings is documented purely additive -- requesting the MAP
      -- group alongside the ordinary one must not perturb "main" itself.
      let src = "main = if Uniform < 0.9 then (if Uniform < 0.5 then 2.0 else 3.0) else (if Uniform < 0.1 then 2.0 else 4.0)"
      prog <- case tryParseProgram "<test>" src of
        Left err -> assertFailure ("Parse failed: " ++ show err) >> return undefined
        Right p  -> return p
      forM_ [2.0, 3.0, 4.0] $ \q -> do
        plain <- probUnder defaultCompilerConfig prog [] (VFloat q)
        withExtra <- probUnder (defaultCompilerConfig { extraSemirings = [SRMaxProduct] }) prog [] (VFloat q)
        assertEqual ("main's own p(" ++ show q ++ ") must be unaffected by extraSemirings") plain withExtra
  , testCase "IfThenElse mixture (mixWith): overlapping derivations, MAP takes the max" $ do
      -- 2.0 is reachable two ways: the 0.9-branch's 0.5-subbranch (0.9*0.5 =
      -- 0.45) and the 0.1-branch's 0.1-subbranch (0.1*0.1 = 0.01). Sum-product
      -- sums them (0.46); MAP is the winning derivation alone (0.45). 3.0 and
      -- 4.0 each have exactly one derivation, so MAP must equal sum-product
      -- there -- the case that would catch an accidentally-always-different MAP.
      let src = "main = if Uniform < 0.9 then (if Uniform < 0.5 then 2.0 else 3.0) else (if Uniform < 0.1 then 2.0 else 4.0)"
      prog <- case tryParseProgram "<test>" src of
        Left err -> assertFailure ("Parse failed: " ++ show err) >> return undefined
        Right p  -> return p
      p2 <- extraProbUnder SRMaxProduct defaultCompilerConfig prog [] (VFloat 2.0)
      p3 <- extraProbUnder SRMaxProduct defaultCompilerConfig prog [] (VFloat 3.0)
      p4 <- extraProbUnder SRMaxProduct defaultCompilerConfig prog [] (VFloat 4.0)
      assertBool ("p_map(2.0) = 0.45, got " ++ show p2) (abs (p2 - 0.45) < 1e-9)
      assertBool ("p_map(3.0) = 0.45, got " ++ show p3) (abs (p3 - 0.45) < 1e-9)
      assertBool ("p_map(4.0) = 0.09, got " ++ show p4) (abs (p4 - 0.09) < 1e-9)
  , testCase "double-enumeration (enumSumP, applyUnique-uniquified): MAP over both orderings" $ do
      -- test/cases/enumerability/applyEnumOperandPair.ppl's own shape: sel fl ++ sel fl, both
      -- operands the SAME latent, exercised via the enumerate-both path (task
      -- enumerable-injf-operand-loses-tag-across-apply). p(1) sums two ways to
      -- get 1 (fl selects the 0-slot on one side and the 1-slot on the other),
      -- each independently 0.5*0.5 = 0.25 under this path's own (documented)
      -- as-if-independent treatment -- so sum-product's p(1) = 0.5 and MAP's
      -- p(1) = 0.25, the max of the two equal-probability orderings. p(0)/p(2)
      -- have one ordering each, so MAP must match sum-product exactly there --
      -- the regression canary for the 'uniqueify'/'IRLambda' binder bug found
      -- and fixed during this task (a NameError in the emitted Python, not a
      -- wrong number, so this also stands as an "it compiles and runs at all"
      -- check for the code path 'IRBuiltin'-based direct tensor emission for
      -- 'ROpMax' added).
      let src = unlines
            [ "sel x = if x then 1 else 0"
            , "fl = Uniform < 0.5"
            , "main = sel fl ++ sel fl"
            ]
      prog <- case tryParseProgram "<test>" src of
        Left err -> assertFailure ("Parse failed: " ++ show err) >> return undefined
        Right p  -> return p
      p0sp <- probUnder defaultCompilerConfig prog [] (VInt 0)
      p1sp <- probUnder defaultCompilerConfig prog [] (VInt 1)
      p2sp <- probUnder defaultCompilerConfig prog [] (VInt 2)
      assertBool "sum-product p(0) = 0.25 (corpus expectation)" (abs (p0sp - 0.25) < 1e-9)
      assertBool "sum-product p(1) = 0.5 (corpus expectation)"  (abs (p1sp - 0.5)  < 1e-9)
      assertBool "sum-product p(2) = 0.25 (corpus expectation)" (abs (p2sp - 0.25) < 1e-9)
      p0 <- extraProbUnder SRMaxProduct defaultCompilerConfig prog [] (VInt 0)
      p1 <- extraProbUnder SRMaxProduct defaultCompilerConfig prog [] (VInt 1)
      p2 <- extraProbUnder SRMaxProduct defaultCompilerConfig prog [] (VInt 2)
      assertBool ("p_map(0) = 0.25, got " ++ show p0) (abs (p0 - 0.25) < 1e-9)
      assertBool ("p_map(1) = 0.25, got " ++ show p1) (abs (p1 - 0.25) < 1e-9)
      assertBool ("p_map(2) = 0.25, got " ++ show p2) (abs (p2 - 0.25) < 1e-9)
  , testCase "Tier 0 materialized convolution (convolveTables): MAP over a 3-term independent sum" $ do
      -- sel fl1 + sel fl2 + sel fl3, three INDEPENDENT Bernoulli(0.9/0.5/0.5)
      -- latents summed via a nested enumerable chain -- exactly the shape Tier
      -- 0 tabulates ("fires on a three-term chain" above, mNistAdd3's
      -- non-neural sibling). Hand-derived binomial-type probabilities:
      --   p(0) = 0.1*0.5*0.5 = 0.025                 (one derivation)
      --   p(1) = 0.9*0.5*0.5 + 0.1*0.5*0.5 + 0.1*0.5*0.5 = 0.275 (three)
      --   p(2) = 0.9*0.5*0.5 + 0.9*0.5*0.5 + 0.1*0.5*0.5 = 0.475 (three)
      --   p(3) = 0.9*0.5*0.5 = 0.225                  (one derivation)
      -- MAP takes the max of each value's derivation set: p(0) and p(3) have
      -- only one derivation each (MAP = sum-product there); p(1)'s and p(2)'s
      -- three derivations include one dominant 0.225 term each, strictly below
      -- their sum-product totals -- the case that pins 'IRCompiler.hs's
      -- 'convolveTables' actually reading 'srReduceOp' (it was hardcoded to
      -- ROpAdd/ROpLogSumExp before this task, silently ignoring the active
      -- semiring for every materialized cell).
      let src = unlines
            [ "sel x = if x then 1 else 0"
            , "fl1 = Uniform < 0.9"
            , "fl2 = Uniform < 0.5"
            , "fl3 = Uniform < 0.5"
            , "main = (sel fl1 ++ sel fl2) ++ sel fl3"
            ]
      prog <- case tryParseProgram "<test>" src of
        Left err -> assertFailure ("Parse failed: " ++ show err) >> return undefined
        Right p  -> return p
      cells <- compilesWithCells defaultCompilerConfig prog
      assertBool "this 3-term independent chain must actually be materialized (Tier 0)" cells
      let expectedSumProduct = [0.025, 0.275, 0.475, 0.225]
          expectedMap        = [0.025, 0.225, 0.225, 0.225]
      forM_ (zip3 [0 :: Int ..] expectedSumProduct expectedMap) $ \(q, esp, emap) -> do
        sp <- probUnder defaultCompilerConfig prog [] (VInt q)
        mp <- extraProbUnder SRMaxProduct defaultCompilerConfig prog [] (VInt q)
        assertBool ("sum-product p(" ++ show q ++ ") = " ++ show esp ++ ", got " ++ show sp)
                   (abs (sp - esp) < 1e-9)
        assertBool ("p_map(" ++ show q ++ ") = " ++ show emap ++ ", got " ++ show mp)
                   (abs (mp - emap) < 1e-9)
  , testCase "the requested semiring survives a top-level function call" $ do
      -- Task semiring-second-instance-and-kbest. An 'extraSemirings' group
      -- compiles only its OWN body under the alternate semiring; a call to
      -- another top-level function used to resolve to that callee's
      -- SUM-PRODUCT group ("h_prob"), so any mixture living behind a function
      -- boundary was summed instead of maxed -- silently, producing a
      -- plausible number rather than a crash. Fixed by 'calleeInferenceName'
      -- routing the callee through 'semiringGroupInfix'.
      --
      -- The two programs below are the same distribution written two ways, so
      -- MAP must give the same answer for both. Before the fix the second gave
      -- 0.46 -- exactly the sum-product total -- against a true MAP of 0.45.
      -- 2.0 is the discriminating query: it is the only value with more than
      -- one derivation, so it is the only one where max and sum differ.
      let body = "if Uniform < 0.9 then (if Uniform < 0.5 then 2.0 else 3.0) "
                 ++ "else (if Uniform < 0.1 then 2.0 else 4.0)"
      inlined <- parseOrFail ("main = " ++ body)
      behindCall <- parseOrFail (unlines ["h = " ++ body, "main = h"])
      forM_ [(2.0 :: Double, 0.46, 0.45), (3.0, 0.45, 0.45), (4.0, 0.09, 0.09)] $
        \(q, esp, emap) -> forM_ [("inlined", inlined), ("behind a call", behindCall)] $
          \(what, prog) -> do
            sp <- probUnder defaultCompilerConfig prog [] (VFloat q)
            mp <- extraProbUnder SRMaxProduct defaultCompilerConfig prog [] (VFloat q)
            assertBool (what ++ ": sum-product p(" ++ show q ++ ") = " ++ show esp
                        ++ ", got " ++ show sp) (abs (sp - esp) < 1e-9)
            assertBool (what ++ ": p_map(" ++ show q ++ ") = " ++ show emap
                        ++ ", got " ++ show mp) (abs (mp - emap) < 1e-9)
  , testCase "a CDF query through a call is refused, not mis-routed" $ do
      -- The other half of the same defect. An extra-semiring group is compiled
      -- in probability mode only ('extraFunGroups' sets integFun = Nothing,
      -- because a CDF has no settled meaning under max-product), so there is no
      -- "h_map_integ" for a cumulative call to reach. Routing it to the
      -- sum-product "h_integ" would be the same silent-wrong-answer bug; the
      -- compiler refuses by name instead.
      --
      -- Since task map-semiring-complement-and-cdf-wrong the comparison
      -- refuses first: under max-product a comparison complements its
      -- operand's CDF only when the operand has a single derivation, and a
      -- call is not known to (an enumerable callee is summed point by point
      -- instead, with no CDF call at all). Either refusal keeps the
      -- sum-product h_integ out of the MAP group.
      --
      -- AnyExcept under MAP is refused the same way, as an absent variant
      -- (next test).
      prog <- parseOrFail (unlines
        [ "h = Uniform"
        , "main = if h > 0.5 then 1.0 else 2.0"
        ])
      -- Only the MAP group's probability function goes; the ordinary
      -- sum-product group is untouched.
      let compiled = compile defaultCompilerConfig { extraSemirings = [SRMaxProduct] } prog
      expectVariantRefused "main_map" "prob" "needs an operand with a single derivation" compiled
      assertBool "the sum-product main still has its probability function"
        (either (const False) (isJust . probFun . lookupIREnv "main") compiled)
  , testCase "a marginal-except query is refused as an absent variant, not a crash" $
      -- Task map-semiring-marginal-except-errors-instead-of-refusing. A query
      -- of a == v (or its negation) compiles P(a /= v) as the marginal minus
      -- one branch, which max-product has no operator for. srMinus of the
      -- MAP semirings was a bare 'error', so the whole compile died, the
      -- sum-product variants included; now main_map.prob alone is refused.
      forM_ [ ("== 1", "main = (if Uniform < 0.3 then 1 else 2) == 1", 0.3)
            , ("not (== 1)", "main = not ((if Uniform < 0.3 then 1 else 2) == 1)", 0.7) ] $ \(what, src, eTrue) ->
        forM_ [False, True] $ \ls -> do
          prog <- parseOrFail src
          let cfg = defaultCompilerConfig { extraSemirings = [SRMaxProduct], logSpace = ls }
              compiled = compile cfg prog
              tag = what ++ (if ls then " (log space)" else "")
          expectVariantRefused "main_map" "prob" "marginal-except" compiled
          assertBool (tag ++ ": the sum-product main still has its probability function")
            (either (const False) (isJust . probFun . lookupIREnv "main") compiled)
          sp <- probUnder cfg prog [] (VBool True)
          let lin = if ls then exp sp else sp
          assertBool (tag ++ ": sum-product p(True) = " ++ show eTrue ++ ", got " ++ show lin)
            (abs (lin - eTrue) < 1e-9)
  -- Task map-semiring-complement-and-cdf-wrong. An if condition's False weight
  -- was 1 - (its True weight), a sum-product identity: under max-product that
  -- is 1 - max, not the best False derivation. The condition below has three
  -- derivations, True (0.5), inner True (0.25) and inner False (0.25); the
  -- best one reaching 2 is the last.
  , testCase "a compound if condition: the False weight is the best False derivation" $ do
      forM_ [ ("nested if", "main = if (if Uniform < 0.5 then True else Uniform < 0.5) then 1 else 2", 0.5, 0.25)
            , ("negated, arms swapped", "main = if not (if Uniform < 0.5 then True else Uniform < 0.5) then 2 else 1", 0.5, 0.25)
            , ("three levels", "main = if (if Uniform < 0.3 then (if Uniform < 0.6 then True else False) else Uniform < 0.2) then 1 else 2", 0.18, 0.56)
            ] $ \(what, src, e1, e2) -> do
        prog <- parseOrFail src
        p1 <- extraProbUnder SRMaxProduct defaultCompilerConfig prog [] (VInt 1)
        p2 <- extraProbUnder SRMaxProduct defaultCompilerConfig prog [] (VInt 2)
        assertBool (what ++ ": p_map(1) = " ++ show e1 ++ ", got " ++ show p1) (abs (p1 - e1) < 1e-9)
        assertBool (what ++ ": p_map(2) = " ++ show e2 ++ ", got " ++ show p2) (abs (p2 - e2) < 1e-9)
  , testCase "a depth-d chain of nested conditions matches a max-product DP" $
      -- c0 = Uniform < 0.3, c(k+1) = if ck then Uniform < 0.3 else Uniform < 0.7.
      -- The DP carries (best True, best False) per level; sum-product is the
      -- same recursion with + for max, and must keep summing to one.
      forM_ [1, 2, 4, 8 :: Int] $ \d -> do
        let cond 0 = "Uniform < 0.3"
            cond k = "(if " ++ cond (k - 1) ++ " then Uniform < 0.3 else Uniform < 0.7)"
            step plus (t, f) = (plus (t * 0.3) (f * 0.7), plus (t * 0.7) (f * 0.3))
            (mt, mf) = iterate (step max) (0.3, 0.7) !! d
            (st, sf) = iterate (step (+)) (0.3, 0.7) !! d
        prog <- parseOrFail ("main = if " ++ cond d ++ " then 1 else 2")
        p1 <- extraProbUnder SRMaxProduct defaultCompilerConfig prog [] (VInt 1)
        p2 <- extraProbUnder SRMaxProduct defaultCompilerConfig prog [] (VInt 2)
        s1 <- probUnder defaultCompilerConfig prog [] (VInt 1)
        s2 <- probUnder defaultCompilerConfig prog [] (VInt 2)
        assertBool ("d=" ++ show d ++ ": p_map(1) = " ++ show mt ++ ", got " ++ show p1) (abs (p1 - mt) < 1e-12)
        assertBool ("d=" ++ show d ++ ": p_map(2) = " ++ show mf ++ ", got " ++ show p2) (abs (p2 - mf) < 1e-12)
        assertBool ("d=" ++ show d ++ ": p(1) = " ++ show st ++ ", got " ++ show s1) (abs (s1 - st) < 1e-12)
        assertBool ("d=" ++ show d ++ ": p(2) = " ++ show sf ++ ", got " ++ show s2) (abs (s2 - sf) < 1e-12)
  , testCase "a disjunction condition: its False weight is compiled, not complemented" $ do
      -- a || b over two independent Bernoulli(0.5): each of the three True
      -- worlds and the one False world has weight 0.25.
      prog <- parseOrFail "main = if (Uniform < 0.5) || (Uniform < 0.5) then 1 else 2"
      p1 <- extraProbUnder SRMaxProduct defaultCompilerConfig prog [] (VInt 1)
      p2 <- extraProbUnder SRMaxProduct defaultCompilerConfig prog [] (VInt 2)
      assertBool ("p_map(1) = 0.25, got " ++ show p1) (abs (p1 - 0.25) < 1e-9)
      assertBool ("p_map(2) = 0.25, got " ++ show p2) (abs (p2 - 0.25) < 1e-9)
  , testCase "a comparison on an enumerated sum: the upper tail is maxed, not complemented" $ do
      -- (a + b) > 0 is True on three paths of 0.25 each; the CDF at 0 (one
      -- path, 0.25) complemented gave 0.75.
      forM_ [ "main = (if Uniform < 0.5 then 1 else 0) + (if Uniform < 0.5 then 1 else 0) > 0"
            , "main = 0 < (if Uniform < 0.5 then 1 else 0) + (if Uniform < 0.5 then 1 else 0)" ] $ \src -> do
        prog <- parseOrFail src
        pT <- extraProbUnder SRMaxProduct defaultCompilerConfig prog [] (VBool True)
        pF <- extraProbUnder SRMaxProduct defaultCompilerConfig prog [] (VBool False)
        assertBool (src ++ ": p_map(True) = 0.25, got " ++ show pT) (abs (pT - 0.25) < 1e-9)
        assertBool (src ++ ": p_map(False) = 0.25, got " ++ show pF) (abs (pF - 0.25) < 1e-9)
        sT <- probUnder defaultCompilerConfig prog [] (VBool True)
        assertBool (src ++ ": sum-product p(True) = 0.75, got " ++ show sT) (abs (sT - 0.75) < 1e-9)
  , testCase "a comparison on a non-enumerable compound operand is refused" $ do
      prog <- parseOrFail "main = if (if Uniform < 0.5 then Uniform else Normal) > 0.3 then 1 else 2"
      let compiled = compile defaultCompilerConfig { extraSemirings = [SRMaxProduct] } prog
      expectVariantRefused "main_map" "prob" "needs an operand with a single derivation" compiled
      assertBool "the sum-product main still has its probability function"
        (either (const False) (isJust . probFun . lookupIREnv "main") compiled)
  ]

-- | Task map-semiring-complement-and-cdf-wrong: an if condition that is
-- itself an if is compiled to both its weights in one pass, each a pruned
-- lower bound, so topK prunes inside it. Before, the condition compiled
-- unpruned (its False weight was the complement of its True weight, and the
-- complement of a lower bound is an upper bound) and answered the exact
-- 0.476 / 0.524 at any threshold.
conditionPairTopKTests :: TestTree
conditionPairTopKTests = testGroup "Condition pair: topK prunes inside a condition"
  [ testCase "topK prunes inside a condition" $ do
      prog <- corpusPplPath "topKPrunesInsideCondition" >>= readFile >>= parseOrFail
      let conf = defaultCompilerConfig { topKThreshold = Just 0.1 }
      forM_ [(1, 0.475, 0.476), (2, 0.475, 0.524 :: Double)] $ \(q, pruned, exact) -> do
        pK <- probUnder conf prog [] (VInt q)
        pE <- probUnder defaultCompilerConfig prog [] (VInt q)
        assertBool ("exact p(" ++ show q ++ ") = " ++ show exact ++ ", got " ++ show pE) (abs (pE - exact) < 1e-9)
        assertBool ("pruned p(" ++ show q ++ ") = " ++ show pruned ++ ", got " ++ show pK) (abs (pK - pruned) < 1e-9)
  ]

-- | Task topk-ignores-neural-read-weight: an enumerated read's weight is part
-- of the path probability the topK cutoff sees. Before, a value drawn from a
-- neural read was weighted after every cutoff test inside the enumerated body,
-- so a program whose only uncertainty was neural reads was never pruned
-- (p(main = 2) stayed at the exact 0.001 under a 0.01 cutoff). The second
-- case checks that the weights accumulate across nested reads: every single
-- read's weight (0.1) clears the cutoff 0.05, only their product (0.01) does
-- not.
enumeratedReadTopKTests :: TestTree
enumeratedReadTopKTests = testGroup "topK: an enumerated read's weight enters acc_prob"
  [ testCase "a neural read below the cutoff is pruned" $ do
      prog <- parseOrFail "neural glyph :: (Symbol -> Int) of [0, 1]\nmain x = draw t = glyph x in (if t == 0 then 1 else 2)"
      let net = mockNet [0.999, 0.001]
      forM_ [False, True] $ \logS -> forM_ [(1, 0.999, 0.999), (2, 0, 0.001 :: Double)] $ \(q, pruned, exact) ->
        checkPair logS 0.01 prog net q pruned exact
  , testCase "nested reads prune on the product of their weights" $ do
      prog <- parseOrFail "neural glyph :: (Symbol -> Int) of [0, 1]\nmain x = draw a = glyph x in draw b = glyph x in (if a == 1 then (if b == 1 then 2 else 1) else 0)"
      let net = mockNet [0.9, 0.1]
      forM_ [False, True] $ \logS -> forM_ [(0, 0.9, 0.9), (1, 0.09, 0.09), (2, 0, 0.01 :: Double)] $ \(q, pruned, exact) ->
        checkPair logS 0.05 prog net q pruned exact
  ]
  where
    mockNet ps = VTuple (VInt 2) (constructVList (map VFloat ps))
    checkPair logS t prog net q pruned exact = do
      let base = defaultCompilerConfig { logSpace = logS }
          unlog x = if logS then exp x else x
      pK <- unlog <$> probUnder base { topKThreshold = Just t } prog [net] (VInt q)
      pE <- unlog <$> probUnder base prog [net] (VInt q)
      let tag = " (logSpace=" ++ show logS ++ ")"
      assertBool ("exact p(" ++ show q ++ ") = " ++ show exact ++ ", got " ++ show pE ++ tag) (abs (pE - exact) < 1e-9)
      assertBool ("pruned p(" ++ show q ++ ") = " ++ show pruned ++ ", got " ++ show pK ++ tag) (abs (pK - pruned) < 1e-9)

-- | Task topk-if-guard-evaluates-both-arms: under topK an @if@ computes its
-- condition, tests each arm's path weight against the cutoff on its own, and
-- evaluates only the arms it keeps. Before, both arms (recursive calls
-- included) were bound ahead of the test, so a pruned recursion never
-- terminated, the else arm was kept unchecked whenever the then arm was
-- pruned, the weight carried density factors, and a fully pruned answer was
-- flagged impossible.
ifArmTopKTests :: TestTree
ifArmTopKTests = testGroup "topK: an if tests each arm and evaluates only the arms it keeps"
  [ testCase "a recursion in a pruned arm terminates" $ do
      -- Exact p(True) = 2/3; every unrolling below the cutoff is dropped.
      prog <- parseOrFail "f = if Uniform < 0.5 then True else (if Uniform < 0.5 then False else f)\nmain = f"
      forM_ [(0.1, 0.625), (0.01, 0.65625 :: Double)] $ \(t, pruned) -> do
        r <- timeout 10000000 (probUnder (topK t) prog [] (VBool True) >>= evaluate)
        case r of
          Nothing -> assertFailure ("p(True) under cutoff " ++ show t ++ " did not return within 10 s")
          Just p -> assertBool ("p(True) under cutoff " ++ show t ++ " = " ++ show pruned ++ ", got " ++ show p)
                               (abs (p - pruned) < 1e-9)
  , testCase "each arm is tested on its own weight" $ do
      -- p(cond) = 0.0975, p(not cond) = 0.9025. At 0.95 both arms fall below
      -- the cutoff; the else arm used to survive because the then arm was
      -- tested first. At 0.9 the else arm alone survives.
      prog <- parseOrFail "main = if (if Uniform < 0.05 then True else Uniform < 0.05) then (if Uniform < 0.5 then 1 else 3) else 2"
      forM_ [(0.95, 2, 0), (0.95, 1, 0), (0.9, 2, 0.9025), (0.9, 1, 0), (0, 1, 0.04875 :: Double)] $ \(t, q, expected) -> do
        (p, _, imp) <- resultUnder (topK t) prog (VInt q)
        assertBool ("p(" ++ show q ++ ") under cutoff " ++ show t ++ " = " ++ show expected ++ ", got " ++ show p)
                   (abs (p - expected) < 1e-9)
        assertBool ("p(" ++ show q ++ ") under cutoff " ++ show t ++ " flagged impossible") (not imp)
  , testCase "the cutoff sees probability factors, not densities" $ do
      -- The arm weight past a density condition is the arm's probability
      -- (0.3): rescaling the Normal, which rescales the density 1000-fold,
      -- does not change what is pruned.
      forM_ [("Normal == 0.5", 0.10561959802928986), ("Normal * 0.001 == 0.0005", 105.61959802928986)] $ \(cond, exact) -> do
        prog <- parseOrFail ("main = if " ++ cond ++ " then (if Uniform < 0.3 then 1 else 2) else 3")
        forM_ [(0.2, exact), (0.35, 0 :: Double)] $ \(t, expected) -> do
          (p, _, _) <- resultUnder (topK t) prog (VInt 1)
          assertBool (cond ++ ": p(1) under cutoff " ++ show t ++ " = " ++ show expected ++ ", got " ++ show p)
                     (abs (p - expected) < 1e-9 * max 1 expected)
  , testCase "a pruned-to-nothing answer is not flagged impossible" $ do
      prog <- parseOrFail "main = if Uniform < 0.5 then 1 else 2"
      (p, _, imp) <- resultUnder (topK 0.6) prog (VInt 1)
      assertBool ("p(1) under cutoff 0.6 = 0, got " ++ show p) (p == 0)
      assertBool "p(1) under cutoff 0.6 flagged impossible" (not imp)
      (_, _, impStructural) <- resultUnder (topK 0) prog (VInt 3)
      assertBool "p(3) is impossible" impStructural
  , testCase "a pruned arm leaves a density sibling's dim in place" $ do
      -- The then arm's two values are both pruned (0.25 < 0.3); the else
      -- arm's density at 0 is what remains, at dim 1, not a pruned zero at dim 0.
      prog <- parseOrFail "main = if Uniform < 0.5 then (if Uniform < 0.5 then 1.0 else 2.0) else Normal"
      (p, d, _) <- resultUnder (topK 0.3) prog (VFloat 0)
      assertBool ("p(0) = 0.19947 at dim 1, got " ++ show (p, d)) (abs (p - 0.19947114020071635) < 1e-9 && d == 1)
  , testCase "a pruned arm counts no branches" $ do
      prog <- parseOrFail "main = if Uniform < 0.5 then 1 else (if Uniform < 0.5 then 2 else 3)"
      forM_ [(0, 3), (0.3, 1 :: Double)] $ \(t, bc) ->
        case runProb (topK t) { countBranches = True } prog [] (VInt 1) of
          Right (VProbDimBC _ _ got) -> assertBool ("branch count under cutoff " ++ show t ++ " = " ++ show bc ++ ", got " ++ show got) (got == bc)
          other -> assertFailure ("expected a probability tuple, got: " ++ show other)
  ]
  where
    topK t = defaultCompilerConfig { topKThreshold = Just t }
    resultUnder conf prog q = case runProb conf prog [] q of
      Right v@(VProbDim p d) | Just imp <- resultImpossible v -> return (p, d, imp)
      other -> assertFailure ("expected a probability tuple, got: " ++ show other)

-- | Task topk-pruned-enum-term-flagged-impossible: the other prune sites
-- follow the if arm's rule (task topk-if-guard-evaluates-both-arms). An
-- enumerated term, an enumerable-InjF cell and a materialized table cell
-- that topK drops are pruned zeros, so an answer every term of which was
-- pruned is a zero at a pruned dim, not flagged impossible; a structurally
-- impossible answer (a value outside the support, a zero-mass value) still is.
prunedEnumTermTopKTests :: TestTree
prunedEnumTermTopKTests = testGroup "topK: a pruned enumerated term is a pruned zero, not an impossible one"
  [ testCase "an enumerated draw" $
      pruned "main = draw t = Uniform < 0.1 in (if t then 1 else 2)" 0.2 (VInt 1) 0.1
  , testCase "an enumerated draw over a density body" $
      pruned "main = draw t = Uniform < 0.1 in (if t then Normal else 3.0)" 0.2 (VFloat 0) 0.039894228040143274
  , testCase "an enumerable InjF" $
      pruned "main = (if Uniform < 0.1 then 1 else 2) + (if Uniform < 0.5 then 0 else 1)" 0.2 (VInt 1) 0.05
  , testCase "a materialized marginal" $
      pruned "main = ((if Uniform < 0.1 then 1 else 2) + (if Uniform < 0.5 then 0 else 1)) + ((if Uniform < 0.5 then 0 else 1) + (if Uniform < 0.5 then 0 else 1))"
             0.2 (VInt 1) 0.0125
  , testCase "an impossible answer stays impossible" $ do
      -- 9 is outside the sum's support; t = False has no mass.
      impossible "main = (if Uniform < 0.1 then 1 else 2) + (if Uniform < 0.5 then 0 else 1)" 0.2 (VInt 9)
      impossible "main = ((if Uniform < 0.1 then 1 else 2) + (if Uniform < 0.5 then 0 else 1)) + ((if Uniform < 0.5 then 0 else 1) + (if Uniform < 0.5 then 0 else 1))" 0.2 (VInt 9)
      impossible "main = draw t = Uniform < 1.0 in (if t then 1 else 2)" 0.1 (VInt 2)
  ]
  where
    topK t = defaultCompilerConfig { topKThreshold = Just t }
    resultUnder conf prog q = case runProb conf prog [] q of
      Right v@(VProbDim p d) | Just imp <- resultImpossible v -> return (p, d, imp)
      other -> assertFailure ("expected a probability tuple, got: " ++ show other)
    pruned src t q exact = do
      prog <- parseOrFail src
      (pE, _, impE) <- resultUnder (topK 0) prog q
      assertBool ("exact p(" ++ show q ++ ") = " ++ show exact ++ ", got " ++ show pE)
                 (abs (pE - exact) < 1e-9 && not impE)
      (p, d, imp) <- resultUnder (topK t) prog q
      assertBool ("p(" ++ show q ++ ") under cutoff " ++ show t ++ " = 0, got " ++ show p) (p == 0)
      assertBool ("p(" ++ show q ++ ") under cutoff " ++ show t ++ " flagged impossible") (not imp)
      assertBool ("p(" ++ show q ++ ") under cutoff " ++ show t ++ " at a pruned dim, got " ++ show d) (d >= fromIntegral prunedDim)
    impossible src t q = do
      prog <- parseOrFail src
      (p, _, imp) <- resultUnder (topK t) prog q
      assertBool ("p(" ++ show q ++ ") under cutoff " ++ show t ++ " is impossible, got " ++ show (p, imp)) (p == 0 && imp)

-- | The consumer-grade decomposability walk. Unlike 'injFLatentVerdicts' it
-- binds bare lambda parameters -- see 'materializationVerdicts'.
materializationVerdictTests :: TestTree
materializationVerdictTests = testGroup "Decomposability gate: materialization consumer"
  [ testCase "a nested chain whose operands share a latent is flagged" $ do
      -- The gate's whole job, at the shape a materializer would break: the
      -- OUTER ++ combines two independent things (the inner chain, and w),
      -- while the INNER one's operands are both u and must not be tabulated
      -- separately. The program's other binary InjFs are the two `<` nodes.
      prog <- corpusPplPath "sharedLatentNestedChain" >>= prepTypedProgFile
      let verdicts = Map.elems (materializationVerdicts prog)
      assertEqual "four binary InjF nodes: 2 comparisons, the outer ++, the inner ++"
        4 (length verdicts)
      assertEqual "exactly one of them -- the inner ++ -- may share a latent"
        1 (length (filter id verdicts))
  , testCase "mNistAdd3/4: every node independent, so every level may be tabulated" $ do
      forM_ ["mNistAdd3", "mNistAdd4"] $ \name -> do
        prog <- corpusPplPath name >>= prepTypedProgFile
        assertBool (name ++ ": digit reads through deterministic symbols are independent")
          (not (or (Map.elems (materializationVerdicts prog))))
  , testCase "a latent threaded through a function parameter is never a candidate" $ do
      -- Inside a callee a parameter is typed Deterministic (it is fixed by the
      -- enumeration the caller compiles to), and Analysis propagates no
      -- DiscreteValues tag through it -- so `x ++ x` in a callee fails
      -- 'isCandidateBinaryEnumInjF' on both counts and never reaches the
      -- materializer. Asserted at the consumer level rather than on the
      -- verdict, because the verdict is not what keeps this node out.
      -- Raw parse, not 'prepTypedProgSrc': 'compile' runs the annotation
      -- pipeline itself, and annotating an already-annotated program doubles
      -- its tags.
      let prog = either (error . show) id
            (tryParseProgram "test"
              ("twice x = x ++ x\n"
               ++ "main = draw u = Uniform < 0.3 in twice (if u then 1 else 0)"))
      cells <- compilesWithCells defaultCompilerConfig prog
      assertBool "a parameter-fed chain must not be tabulated" (not cells)
  ]

decomposabilityGateTests :: TestTree
decomposabilityGateTests = testGroup "Decomposability gate: shared enumerated latent"
  [ testCase "canary: letThreadEnumerable's shared u is flagged" $ do
      prog <- corpusPplPath "letThreadEnumerable" >>= prepTypedProgFile
      assertBool "u used on both sides of ++ must be flagged as shared" (mainOuterVerdict prog)
  , testCase "sharedLatentCallChain: latent crosses a two-level call boundary" $ do
      prog <- corpusPplPath "sharedLatentCallChain" >>= prepTypedProgFile
      assertBool "shared through the inner/contrib call chain" (mainOuterVerdict prog)
  , testCase "sharedLatentTupleSlot: latent reaches both uses via a tuple slot" $ do
      prog <- corpusPplPath "sharedLatentTupleSlot" >>= prepTypedProgFile
      assertBool "shared through the (u, 1) tuple argument" (mainOuterVerdict prog)
  , testCase "sharedLatentThreeUses: transitively closed across 3 occurrences" $ do
      prog <- corpusPplPath "sharedLatentThreeUses" >>= prepTypedProgFile
      assertBool "a pairwise-only check would miss 3-way sharing; must be transitively closed"
        (mainOuterVerdict prog)
  , testCase "sharedLatentNestedLet: dependency threads through a derived let binding" $ do
      prog <- corpusPplPath "sharedLatentNestedLet" >>= prepTypedProgFile
      assertBool "v = contrib u 1 must still carry u's identity forward" (mainOuterVerdict prog)
  , testCase "sharedLatentOneSideOnly: gate permits genuinely independent operands" $ do
      prog <- corpusPplPath "sharedLatentOneSideOnly" >>= prepTypedProgFile
      assertBool "u and v are distinct lets; must NOT be flagged as shared"
        (not (mainOuterVerdict prog))
  , testCase "sharedLatentPlusFresh: identical-looking draws bound to distinct lets are independent" $ do
      prog <- corpusPplPath "sharedLatentPlusFresh" >>= prepTypedProgFile
      assertBool "u and v draw from the same distribution shape but are distinct latents"
        (not (mainOuterVerdict prog))
  , testCase "two independent raw draws with no let are never flagged" $ do
      let prog = prepTypedProgSrc
            "main = (if Uniform < 0.3 then 1 else 0) ++ (if Uniform < 0.3 then 1 else 0)"
      assertBool "two textually-identical but distinct raw draws are independent"
        (not (mainOuterVerdict prog))
  ]

-- design sum-type-showcase: the Level 0-4 showcase corpus pins frozen numbers
-- in its .tst files. Those numbers are only the *right* numbers if the
-- identities the series is meant to demonstrate actually hold, so the
-- identities themselves are checked here rather than left implicit in a
-- decimal expansion.
sumTypeShowcaseTests :: TestTree
sumTypeShowcaseTests = testGroup "sumTypeShowcase"
  [ test_showcasePoeIsProductOfExperts
  , test_showcasePoeThreeSensors
  , test_showcasePoePosteriorRenormalizes
  , test_showcaseConstructorMarginalsSumToOne
  , test_observeContinuousRenormalizes
  ]

-- | Parse a corpus program, failing the test (rather than the whole run) on a
-- parse error.
loadCorpusProgram :: String -> IO Program
loadCorpusProgram baseName = do
  path <- corpusPplPath baseName
  src <- readFile path
  case tryParseProgram path src of
    Left err -> assertFailure ("Parse error in " ++ path ++ ": " ++ show err)
    Right p  -> return p

-- | The probability of one query point of a compiled corpus program.
showcaseProb :: Program -> [IRValue] -> IRValue -> IO Double
showcaseProb prog params sample = fst <$> showcaseProbDim prog params sample

-- | 'showcaseProb', keeping the dimension: whether a marginal came back as a
-- discrete mass or as a density is part of what makes it right, and the
-- number alone does not say.
showcaseProbDim :: Program -> [IRValue] -> IRValue -> IO (Double, Int)
showcaseProbDim prog params sample = case runProb defaultCompilerConfig prog params sample of
  Right (VProbDim p d) -> return (p, d)
  other -> assertFailure ("expected a probability tuple, got: " ++ show other)

-- | A mock-network symbol in random-logit mode (see MockNN): the logits depend
-- only on the partition plan and this seed, never on the network's name, so a
-- single one-network reference program stands in for every expert declared
-- with the same @of@ clause.
mockSymbol :: Int -> IRValue
mockSymbol seed = VTuple (VInt 0) (VInt seed)

-- | One expert's class distribution: a bare @main s = expertNN s@ over the
-- same three-class enumeration the showcase PoE programs declare.
expertClassProb :: IO (Int -> Int -> IO Double)
expertClassProb = do
  let src = unlines
        [ "neural expertNN :: (Symbol -> Int) of [0, 1, 2]"
        , "main s = expertNN s" ]
  prog <- case tryParseProgram "expert-reference" src of
    Left err -> assertFailure ("Parse error in the expert reference program: " ++ show err)
    Right p  -> return p
  return (\seed k -> showcaseProb prog [mockSymbol seed] (VInt k))

-- | Does any loop body perform a reduction over the domain? That is the
-- structural signature of a joint enumeration: one pass over @V@ values, each
-- of which itself sums over @V@ values, i.e. O(V^2).
--
-- Asked of 'BMap' bodies rather than as a nesting depth of 'BReduce' nodes,
-- because the compiler floats a loop body into a let-binding as a sharing
-- device -- under @-c@ the two reductions of the shared map are siblings of
-- the binding, not descendants of each other, so a depth count reads a genuine
-- double enumeration as flat. The loop body is where the per-element cost
-- actually lives, and a binding the body depends on stays lexically inside it
-- ('hoistInvariantBindings' only lifts the ones that do not).
reduceInsideLoopBody :: IRExpr -> Bool
reduceInsideLoopBody (IRBuiltin BMap [IRLambda _ body, t]) =
  containsReduce body || reduceInsideLoopBody t
reduceInsideLoopBody e = any reduceInsideLoopBody (getIRSubExprs e)

containsReduce :: IRExpr -> Bool
containsReduce e = isReduce e || any containsReduce (getIRSubExprs e)
  where
    isReduce (IRBuiltin (BReduce _ _) _) = True
    isReduce _ = False

-- | Is the elementwise product the fusion is named for actually present?
containsZipProduct :: IRExpr -> Bool
containsZipProduct e = isZip e || any containsZipProduct (getIRSubExprs e)
  where
    isZip (IRBuiltin (BZip OpMult) _) = True
    isZip (IRBuiltin (BZip OpPlus) _) = True   -- the log-space spelling of times
    isZip _ = False

-- | The probability-mode body of a corpus program's @main@, under a given
-- config.
corpusProbBody :: CompilerConfig -> String -> IO IRExpr
corpusProbBody cfg baseName = do
  prog <- loadCorpusProgram baseName
  case compile cfg prog of
    Left err -> assertFailure ("Compile error in " ++ baseName ++ ": " ++ show err)
    Right irEnv -> case probFun (lookupIREnv "main" irEnv) of
      Just (pf, _) -> return pf
      Nothing      -> assertFailure (baseName ++ " has no probability variant")

-- | Task categorical-product-ov-fusion: an agreement combination of two
-- categoricals must compile to a single pass over the domain -- an elementwise
-- product of two [V] marginal vectors -- not to a joint enumeration of both
-- operands.
--
-- Asserted structurally rather than by wall clock. The complexity bound is the
-- feature, and what delivers it is that the inner enumeration is gone; a
-- timing test asserting the same thing would be measuring the CI box. The
-- measured runtimes that back this up are in the task document.
--
-- The @-c@ half is what stops the test being an assertion about nothing. The
-- fusion deliberately declines under branch counting (it would change the
-- counts), so the same program compiled with @countBranches@ still takes the
-- joint path -- and the test pins the *difference* between the two shapes,
-- which no accident of compilation could produce.
test_agreementFusesToElementwiseProduct :: TestTree
test_agreementFusesToElementwiseProduct = testCase "agreementFusesToElementwiseProduct" $ do
  fused <- corpusProbBody defaultCompilerConfig "categoricalProductFusion"
  assertBool "the fused body should still contain an enumeration over the domain" $
    irAnyLoop fused
  assertBool "the agreement should compile to an elementwise product (BZip)" $
    containsZipProduct fused
  assertBool "the fused body must not reduce over the domain inside a loop body" $
    not (reduceInsideLoopBody fused)
  -- The control: branch counting declines the fusion, so this is the shape the
  -- fusion replaces, compiled from the very same source.
  joint <- corpusProbBody defaultCompilerConfig{countBranches = True} "categoricalProductFusion"
  assertBool "the unfused control should not contain an elementwise product" $
    not (containsZipProduct joint)
  assertBool "the unfused control is the joint enumeration this replaces" $
    reduceInsideLoopBody joint
  -- The correctness refusal: two operands that may share an enumerated latent
  -- are not independent, so their marginals must not be multiplied. This is
  -- the one gate whose failure would be silent -- a wrong number, not a crash.
  shared <- corpusProbBody defaultCompilerConfig "agreementSharedLatent"
  assertBool "an agreement over a shared latent must not fuse to a product" $
    not (containsZipProduct shared)

-- | Task agreement-enumeration-point-collapse: past the fusion, a concrete
-- query against the agreement must not scan the domain a second time. The
-- diagonal arm (@right v@) is the indicator @[sample == Right j]@, nonzero at
-- one @j@ at most, so it compiles to a guarded 'BIndex' into the product
-- vector at the payload's position; the off-diagonal arm (@left ()@) does not
-- read the loop variable, so its indicator factors out of the sum. Either
-- way, no loop body compares against the query any more -- which is the
-- O(V)-per-query cost the task removes, stated as IR shape rather than wall
-- clock.
--
-- The cumulative variant is the control: a CDF over the payload is a real
-- range, not a point, so its diagonal keeps the scan, and the same assertion
-- over it must fail.
test_agreementPointQueryIndexes :: TestTree
test_agreementPointQueryIndexes = testCase "agreementPointQueryIndexes" $ do
  prob <- corpusProbBody defaultCompilerConfig "categoricalProductFusion"
  assertBool "the agreement should still fuse to an elementwise product" $
    containsZipProduct prob
  assertBool "a point query should read the product vector with a BIndex" $
    containsIndex prob
  assertBool "no loop body should compare against the query (no per-query domain scan)" $
    not (loopBodyReadsQuery prob)
  prog <- loadCorpusProgram "categoricalProductFusion"
  case compile defaultCompilerConfig prog of
    Left err -> assertFailure ("Compile error: " ++ show err)
    Right irEnv -> case integFun (lookupIREnv "main" irEnv) of
      Nothing -> assertFailure "categoricalProductFusion has no cumulative variant"
      Just (cdf, _) -> assertBool "the cumulative control should still scan the query inside a loop" $
        loopBodyReadsQuery cdf
  where
    containsIndex e = isIndex e || any containsIndex (getIRSubExprs e)
    isIndex (IRBuiltin (BIndex _) _) = True
    isIndex _ = False
    loopBodyReadsQuery (IRBuiltin BMap [IRLambda _ body, t]) =
      mentionsQuery body || loopBodyReadsQuery t
    loopBodyReadsQuery e = any loopBodyReadsQuery (getIRSubExprs e)
    mentionsQuery (IRVar n) = n == queryParamName
    mentionsQuery e = any mentionsQuery (getIRSubExprs e)

-- | Task scalar-backend-tensor-ops-lower-to-torch: the scalar Python lowering
-- of the fused agreement body. The IR is the elementwise product
-- 'test_agreementFusesToElementwiseProduct' pins; this pins what the scalar
-- backend makes of it. Each marginal is one slice of the network's output
-- vector (the reader's probability branch inlined at the map, where the
-- domain is known to lie inside the reader's), not a call per domain value;
-- the zips and reduces are runtime calls that run as torch ops on a tensor
-- and as the former comprehensions on a list; and the domain literal is no
-- longer rebuilt on every call, since nothing reads it once the readouts are
-- slices. Structural, like its sibling: the timings are in the task document
-- and in @benchmarks/stressAgreementProduct.ppl@.
test_agreementScalarPythonLowersTensorOps :: TestTree
test_agreementScalarPythonLowersTensorOps = testCase "agreementScalarPythonLowersTensorOps" $ do
  prog <- loadCorpusProgram "categoricalProductFusion"
  case compile defaultCompilerConfig prog of
    Left err -> assertFailure ("Compile error: " ++ show err)
    Right env -> do
      let py = lines (unlines (SPLL.CodeGenPyTorch.generateFunctions True env))
          -- main's probability method: the cumulative one keeps its scan over
          -- the domain, which is what 'test_agreementPointQueryIndexes' pins.
          forward = drop 1 (dropWhile (not . isInfixOf "def forward(") (dropWhile (not . isPrefixOf "class Main") py))
          mainLines = takeWhile (\l -> not ("    def " `isPrefixOf` l || "# Example" `isPrefixOf` l)) forward
          has s = any (s `isInfixOf`) mainLines
      assertBool "main's probability method should be emitted" (not (null mainLines))
      assertBool "a marginal should not call the network reader once per domain value" $
        not (any (\l -> "_auto.forward(" `isInfixOf` l && " for " `isInfixOf` l) mainLines)
      assertBool "each marginal should be a slice of the network output" $
        has "vec_slice("
      assertBool "the elementwise product should be a runtime call, not a zip comprehension" $
        not (has "zip(") && has "vec_zip_mul("
      assertBool "the reductions should be runtime calls" $
        has "vec_sum(" && not (has "sum([")
      assertBool "the domain literal should not be rebuilt on every call" $
        not (has "= [0, 1, 2]")

-- | The most loop-body evaluations one chain of nested enumerations costs: the
-- largest product of domain sizes along any path of 'BMap's inside one
-- another's bodies. A joint enumeration over @k@ stacked draws of a @V@-valued
-- domain costs @V^k@; one shared latent around per-operand enumerations costs
-- its own domain times the widest per-operand chain, however many operands
-- there are. A domain that is not a (let-bound) 'BTensor' literal counts as
-- one, which can only under-count.
loopChainCost :: IRExpr -> Int
loopChainCost = go []
  where
    go env (IRBuiltin BMap [IRLambda _ body, t]) =
      max (domainSize env t * max 1 (go env body)) (go env t)
    go env (IRLetIn x v b) = max (go env v) (go ((x, domainSize env v) : env) b)
    go env e = maximum (0 : map (go env) (getIRSubExprs e))
    -- A domain is a 'BTensor' literal, possibly let-bound (CSE shares one
    -- literal across several loops).
    domainSize _ (IRBuiltin (BTensor _) xs) = length xs
    domainSize env (IRVar x) = fromMaybe 1 (lookup x env)
    domainSize _ _ = 1

-- | The CLEVR @exist@-count shape over a three-colour vocabulary at @n@
-- slots, in three spellings: the predicate fixed ('Nothing': one compiled
-- artifact per predicate, the cost reference), or read from @readQ@ and shared
-- by @draw@ -- with every per-slot read hoisted into its own @draw@ (the probe
-- @f3b_pred_read_hoisted@) or passed straight to the helper.
sharedLatentSrc :: Maybe Bool -> Int -> String
sharedLatentSrc spelling n = unlines $
  [ "data Color = Red | Blue | Green"
  , "neural readQ :: (Symbol -> Color) of {Red | Blue | Green}"
  , "neural readC :: (Symbol -> Color) of {Red | Blue | Green}"
  , "match c o = if o == c then 1 else 0" ]
  ++ case spelling of
       Nothing ->
         [ "main " ++ slots ++ " = " ++ sumOf (\i -> "match Red (readC s" ++ show i ++ ")") ]
       Just True ->
         [ "main q " ++ slots ++ " =", "  draw c = readQ q in" ]
         ++ [ "  draw o" ++ show i ++ " = readC s" ++ show i ++ " in" | i <- [1 .. n] ]
         ++ [ "  " ++ sumOf (\i -> "match c o" ++ show i) ]
       Just False ->
         [ "main q " ++ slots ++ " =", "  draw c = readQ q in"
         , "  " ++ sumOf (\i -> "match c (readC s" ++ show i ++ ")") ]
  where
    slots = unwords ["s" ++ show i | i <- [1 .. n]]
    sumOf f = intercalate " ++ " [ "(" ++ f i ++ ")" | i <- [1 .. n] ]

-- | Task shared-enumerated-latent-loses-per-slot-factorization: a predicate
-- latent shared by @draw@ across independent per-slot reads must cost the
-- latent's domain times the fixed-predicate program -- one loop over the
-- latent with the per-slot form inside it -- not the joint over the latent and
-- every slot (@8 * 97^n@ for the CLEVR program it was found in, which did not
-- finish one call in 90 s at three slots).
--
-- Measured as 'loopChainCost' against the fixed-predicate program at the same
-- slot count, at two slot counts so the bound cannot hold by coincidence of
-- one size. The hoisted spelling meets it only because 'SPLL.DrawSinking' moves
-- each per-slot draw into the summand that reads it; the curried-helper
-- spelling, because 'enumerateCurriedArgument' enumerates the helper's last
-- argument (before, it had no probability path at all). Values are pinned by
-- the corpus programs @sharedLatentPerSlot@ and @sharedLatentPerSlotHoisted@.
test_sharedLatentFactorizesPerSlot :: TestTree
test_sharedLatentFactorizesPerSlot = testCase "sharedLatentFactorizesPerSlot" $
  mapM_ (\n -> do
          fixed <- cost Nothing n
          hoisted <- cost (Just True) n
          helper <- cost (Just False) n
          let bound = 3 * fixed
          assertBool (show n ++ " hoisted slots cost " ++ show hoisted ++ " on one loop chain;"
                      ++ " the fixed-predicate program costs " ++ show fixed) (hoisted <= bound)
          assertBool (show n ++ " curried-helper slots cost " ++ show helper ++ " on one loop chain;"
                      ++ " the fixed-predicate program costs " ++ show fixed) (helper <= bound))
        [3, 6]
  where
    cost spelling n = case tryParseProgram "sharedLatent" (sharedLatentSrc spelling n) of
      Left err -> assertFailure ("parse error: " ++ show err)
      Right prog -> case compile defaultCompilerConfig prog of
        Left err -> assertFailure ("compile error at " ++ show n ++ " slots: " ++ show err)
        Right irEnv -> case probFun (lookupIREnv "main" irEnv) of
          Just (pf, _) -> return (loopChainCost pf)
          Nothing -> assertFailure "no probability variant"

-- | A @draw@ whose value is a deterministic function of enclosing enumerated
-- latents is bound to its forward value per cell, as its @define@ spelling
-- is, not enumerated over its own domain (task
-- deterministic-draw-enumerated-over-its-domain): the three-read max over
-- ten digits costs @10^3@ loop-body evaluations on one chain in both
-- spellings, where the @draw@ one cost @10^4@. Values are pinned by the corpus
-- program @drawOfDeterministicIfOverEnumerated@; the random-arm side of the
-- boundary, still enumerated, by @drawOfRandomIfOverEnumerated@.
test_drawOfDeterministicIfBindsForward :: TestTree
test_drawOfDeterministicIfBindsForward = testCase "drawOfDeterministicIfBindsForward" $ do
  drawn <- cost "draw"
  defined <- cost "define"
  assertEqual "loop-chain cost of the draw spelling against the define spelling" defined drawn
  assertEqual "loop-chain cost of the define spelling" 1000 defined
  where
    src binder = unlines
      [ "neural readMNist :: (Symbol -> Int) of [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]"
      , "main a b c = draw x = readMNist a in draw y = readMNist b in draw z = readMNist c in "
        ++ binder ++ " s = (if x > y then x else y) in (if s > z then s else z)" ]
    cost binder = case tryParseProgram "drawOfDeterministicIf" (src binder) of
      Left err -> assertFailure ("parse error: " ++ show err)
      Right prog -> case compile defaultCompilerConfig prog of
        Left err -> assertFailure ("compile error (" ++ binder ++ "): " ++ show err)
        Right irEnv -> case probFun (lookupIREnv "main" irEnv) of
          Just (pf, _) -> return (loopChainCost pf)
          Nothing -> assertFailure "no probability variant"

-- | The Guess-Who perception model at @j@ Bool attributes: one neural read of
-- a single-constructor @Face@, each field feeding one slot of the result
-- through a noisy channel. 'True' spells the read with @draw@, 'False' with
-- @define@ (the per-field reference: each field is its own read).
productReadSrc :: Bool -> Int -> String
productReadSrc drawn j = unlines $
  [ "data Face = Face " ++ intercalate ", " [ "x" ++ show i ++ "::Bool" | i <- [0 .. j - 1] ]
  , "neural see :: (Symbol -> Face)"
  , "tells yes no truth = if truth then Uniform < yes else Uniform < no"
  , "main img ="
  , "  " ++ (if drawn then "draw" else "define") ++ " truth = see img in"
  , "  Face " ++ unwords [ "(tells 0.9 0.2 (x" ++ show i ++ " truth))" | i <- [0 .. j - 1] ] ]

-- | Task draw-product-read-enumerated-jointly: a @draw@ of a product neural
-- read whose fields each feed one operand must cost what the per-field
-- (@define@) spelling costs -- one two-valued loop per field -- not the joint
-- over every field (@2^j@ cells, refused past the dense budget at @j = 14@).
--
-- Measured as 'loopChainCost', at three attribute counts so a bound linear in
-- the count cannot hold by coincidence of one size, including two the joint
-- enumeration could not compile at all. 'SPLL.DrawSinking' splits the read
-- into per-field draws and sinks each into its operand. Values are pinned by
-- the corpus programs @drawProductReadPerField@ and
-- @drawProductReadPerField20@; the negative shapes (a field read by two
-- operands, a multi-constructor read) by @drawProductReadFieldReadTwice@ and
-- @drawMultiConstructorReadStaysJoint@.
test_drawProductReadFactorizesPerField :: TestTree
test_drawProductReadFactorizesPerField = testCase "drawProductReadFactorizesPerField" $
  mapM_ (\j -> do
          drawn <- cost True j
          defined <- cost False j
          assertBool (show j ++ " fields: the draw spelling costs " ++ show drawn ++ " on one loop chain;"
                      ++ " the define spelling costs " ++ show defined) (drawn <= max 2 defined)
          assertBool (show j ++ " fields: the draw spelling costs " ++ show drawn
                      ++ ", not bounded by a per-field loop") (drawn <= 4))
        [6, 14, 20]
  where
    cost drawn j = case tryParseProgram "productRead" (productReadSrc drawn j) of
      Left err -> assertFailure ("parse error: " ++ show err)
      Right prog -> case compile defaultCompilerConfig prog of
        Left err -> assertFailure ("compile error at " ++ show j ++ " fields: " ++ show err)
        Right irEnv -> case probFun (lookupIREnv "main" irEnv) of
          Just (pf, _) -> return (loopChainCost pf)
          Nothing -> assertFailure "no probability variant"

-- | Task compositional-answers-enumerate-heard-jointly: a field shared by the
-- first and the last answer of a transcript, with @k@ answers on disjoint
-- fields in between. Masking the first slot leaves a literal sibling in front
-- of the list, past which 'SPLL.DrawSinking' did not sink, so every per-mask
-- variant enumerated the read jointly: the module grew ~7x per answer in
-- between (6 random pairs at J=20: 239 s, 259 MB). Pinned as the growth of the
-- -O0 IR, mask variants included, from k=1 to k=3; it was 44x and is ~2x.
test_sharedFieldAcrossListIRNotExponential :: TestTree
test_sharedFieldAcrossListIRNotExponential = testCase "sharedFieldAcrossListIRNotExponential" $ do
  small <- sharedFieldAcrossListIRSize defaultCompilerConfig{optimizerLevel = 0} 1
  large <- sharedFieldAcrossListIRSize defaultCompilerConfig{optimizerLevel = 0} 3
  let ratio = fromIntegral large / fromIntegral small :: Double
  assertBool ("-O0 IR grew " ++ show ratio ++ "x from 1 to 3 answers in between ("
              ++ show small ++ " -> " ++ show large ++ ")") (ratio < 4)

-- | The same family at budget 0, where the plan engine answers it (task
-- plan-world-binds-dead-branch-sum-per-world). The plan world measure bound each
-- factor-carrying world's whole result, including a branch count that 'mixP'
-- discards and that held every world's guard chain: the -O0 IR grew ~57x from
-- 0 to 1 answers in between, and the slow-tier plan-engine differential on
-- the corpus program (k=2) ran out of 6 GB. It is ~7x now. The growth at
-- budget 0 is still exponential in k (~5x per answer, investigation
-- engine-admission-silent-code-size-blowup); this pins the step that
-- compounded it, at k=0 and k=1, which compile in well under a second.
test_sharedFieldAcrossListBudgetZeroIRSize :: TestTree
test_sharedFieldAcrossListBudgetZeroIRSize = testCase "sharedFieldAcrossListBudgetZeroIRSize" $ do
  let cfg = defaultCompilerConfig{optimizerLevel = 0, materializationCardinality = 0}
  small <- sharedFieldAcrossListIRSize cfg 0
  large <- sharedFieldAcrossListIRSize cfg 1
  let ratio = fromIntegral large / fromIntegral small :: Double
  assertBool ("budget-0 -O0 IR grew " ++ show ratio ++ "x from 0 to 1 answers in between ("
              ++ show small ++ " -> " ++ show large ++ ")") (ratio < 15)

-- | The length of the shown IR of the shared-field transcript with @k@ answers
-- on disjoint fields between the two that share @x0@.
sharedFieldAcrossListIRSize :: CompilerConfig -> Int -> IO Int
sharedFieldAcrossListIRSize cfg k = case tryParseProgram "sharedFieldAcrossList" src of
    Left err -> assertFailure ("parse error: " ++ show err) >> return 0
    Right prog -> case compile cfg prog of
      Left e   -> assertFailure ("compile error: " ++ show e) >> return 0
      Right ir -> return (length (show ir))
  where
    src = unlines
      [ "data Face = Face " ++ intercalate ", " [ "x" ++ show i ++ "::Bool" | i <- [0 .. 2 * k + 2] ]
      , "neural see :: (Symbol -> Face)"
      , "main img ="
      , "  draw truth = see img in"
      , "  [" ++ intercalate ", " (map pair ((0, 1) : [ (2 * i, 2 * i + 1) | i <- [1 .. k] ] ++ [(0, 2 * k + 2)])) ++ "]" ]
    pair (a, b) = "(if x" ++ show (a :: Int) ++ " truth then x" ++ show b ++ " truth else False)"

-- | The conditions under which 'SPLL.DrawSinking' splits a draw of a neural
-- read into per-field draws (task draw-product-read-enumerated-jointly),
-- checked on the sunk program by counting the neural reads in @main@: one per
-- field drawn after a split, one in all when the draw was left whole.
--
-- * a single-constructor read whose fields feed separate operands is split;
-- * a field read by two operands is drawn once, above both, while the other
--   field is split out and sunk into its own operand;
-- * a multi-constructor read is not a product, so it is never split, even when
--   the body reads it through field accessors alone;
-- * a body that uses the value whole (@isFace t@) is not split;
-- * a body whose fields all meet in one @if@ gains nothing and is not split
--   (the plan engine's accessor descent handles it, cf. @planEnumInlineADT@);
-- * a read whose argument is not a variable is bound once, not re-read per
--   field (one shared argument binding, still one read per field);
-- * the constructor may be the value of a further binding (the Guess-Who
--   model's @draw heard = Face ..@): the per-field draws move into that value.
test_productReadSplitConditions :: TestTree
test_productReadSplitConditions = testGroup "productReadSplitConditions"
  [ testCase "single constructor, disjoint operands: split" $
      readsIn (face ["x0", "x1", "x2"] ++ body "Face (tells (x0 t)) (tells (x1 t)) (tells (x2 t))") @?= 3
  , testCase "field read by two operands: drawn once, above both" $ do
      let sunk = sinkSrc (face ["x0", "x1", "x2"] ++ body "Face (tells (x0 t)) (tells (x0 t)) (tells (x1 t))")
      readCount sunk @?= 2
      -- the x0 draw still binds the constructor application, not one operand
      assertBool "the twice-read field's draw was moved into one operand" $
        case snd (head [ f | f@("main", _) <- functions sunk ]) of
          Expr _ (Lambda _ (Expr _ (Apply (Expr _ (Lambda _ (Expr _ (InjF (Named "Face") _)))) _))) -> True
          _ -> False
  , testCase "constructor in a nested binding's value: split and sunk into it" $ do
      let sunk = sinkSrc (face ["x0", "x1"] ++ unlines
                   [ "neural see :: (Symbol -> Face)"
                   , "tells truth = if truth then Uniform < 0.9 else Uniform < 0.2"
                   , "main img = draw t = see img in draw h = Face (tells (x0 t)) (tells (x1 t)) in (1, h)" ])
      readCount sunk @?= 2
      assertBool "the per-field draws did not reach the binding's value" $
        case snd (head [ f | f@("main", _) <- functions sunk ]) of
          Expr _ (Lambda _ (Expr _ (Apply (Expr _ (Lambda "h" _)) (Expr _ (InjF (Named "Face") _))))) -> True
          _ -> False
  , testCase "literal sibling: split and sunk past it" $
      -- a masked slot leaves exactly this behind (task
      -- compositional-answers-enumerate-heard-jointly)
      readsIn (face ["x0", "x1"] ++ body "[True, tells (x0 t), tells (x1 t)]") @?= 2
  , testCase "multi-constructor read: not split" $
      readsIn ("data Face = Face x0::Bool, x1::Bool | Blank\n" ++ body "Face (tells (x0 t)) (tells (x1 t))") @?= 1
  , testCase "whole-value use: not split" $
      readsIn (face ["x0", "x1"] ++ body "if isFace t then Face (tells (x0 t)) (tells (x1 t)) else Face False False") @?= 1
  , testCase "fields meet in one if: not split" $
      readsIn (face ["x0", "x1"] ++ body "if x0 t then tells (x1 t) else False") @?= 1
  , testCase "fields meet in one if, a field unread: split, the unread one dropped" $
      -- a per-class mask factor prunes the other classes' slots and leaves
      -- this (task any-slots-keep-fields-shared-in-answer-group)
      readsIn (face ["x0", "x1", "x2"] ++ body "if x0 t then tells (x1 t) else False") @?= 2
  , testCase "non-variable argument: bound once" $ do
      let sunk = sinkSrc (face ["x0", "x1"] ++ unlines
                   [ "neural see :: (Symbol -> Face)"
                   , "tells truth = if truth then Uniform < 0.9 else Uniform < 0.2"
                   , "main imgs = draw t = see (fst imgs) in Face (tells (x0 t)) (tells (x1 t))" ])
      readCount sunk @?= 2
      length [ () | Expr _ (InjF (Named "fst") _) <- allNodes sunk ] @?= 1
    -- A constructor application is a product too (task
    -- draw-bound-scene-intermediate-loses-probability): the edit-chain shape
    -- draw s = Face (tells (x0 t)) .. in Face (tells (x0 s)) ..
  , testCase "constructor application read by field: split" $
      bindersIn (ctorChain "Face (tells (x0 s)) (tells (x1 s))") @?= ["s_x0", "s_x1"]
  , testCase "constructor application used whole: not split" $
      bindersIn (ctorChain "(isFace s, Face (tells (x0 s)) (tells (x1 s)))") @?= ["s"]
  , testCase "constructor application of literals: not split" $
      bindersIn (face ["x0", "x1"] ++ unlines
        [ "tells truth = if truth then Uniform < 0.9 else Uniform < 0.2"
        , "main u = draw s = Face True False in Face (tells (x0 s)) (tells (x1 s))" ]) @?= ["s"]
  , testCase "constructor of a multi-constructor type: split" $
      -- the constructor is fixed, so its fields do not couple through it
      bindersIn ("data Face = Face x0::Bool, x1::Bool | Blank\n" ++ ctorBody "Face (tells (x0 s)) (tells (x1 s))")
        @?= ["s_x0", "s_x1"]
  , testCase "accessor of another constructor: not split" $
      bindersIn ("data Face = Face x0::Bool, x1::Bool | Half y0::Bool\n" ++ ctorBody "Face (tells (y0 s)) (tells (x1 s))")
        @?= ["s"]
  ]
  where
    ctorChain b = face ["x0", "x1"] ++ ctorBody b
    ctorBody b = unlines
      [ "neural see :: (Symbol -> Face)"
      , "tells truth = if truth then Uniform < 0.9 else Uniform < 0.2"
      , "main img = draw t = see img in draw s = Face (tells (x0 t)) (tells (x1 t)) in " ++ b ]
    -- the draw-bound names left in main once sunk, other than the read's
    -- fields and the argument (which every case shares)
    bindersIn src = sort [ n | Expr _ (Lambda n _) <- universeE (snd (head [ f | f@("main", _) <- functions (sinkSrc src) ]))
                             , n `notElem` ["img", "u", "t", "t_x0", "t_x1"] ]
    face fs = "data Face = Face " ++ intercalate ", " [ f ++ "::Bool" | f <- fs ] ++ "\n"
    body b = unlines
      [ "neural see :: (Symbol -> Face)"
      , "tells truth = if truth then Uniform < 0.9 else Uniform < 0.2"
      , "main img = draw t = see img in " ++ b ]
    readsIn src = readCount (sinkSrc src)
    readCount prog = length [ () | e <- universeE (snd (head [ f | f@("main", _) <- functions prog ]))
                                 , Expr _ (ReadNN _ _) <- [e] ]
    sinkSrc src =
      -- The fields of a type with several constructors are read as a `case` reads them.
      let parsed = either (\e -> error ("parse failed: " ++ show e)) partialReads (tryParseProgram "split" src)
          rtyped = either (\e -> error ("rtype inference failed: " ++ show e)) id (tryAddRTypeInfo parsed)
          annotated = annotateEnumsProg rtyped
      in fromMaybe annotated (sinkEnumerableDraws defaultMaterializationCardinality annotated)

-- | The largest dense enumeration domain a compiled body materializes: the
-- element count of its widest 'BTensor' literal. A dense enumeration emits its
-- whole domain as one such literal, so this is the size of what was enumerated.
largestTensorLiteral :: IRExpr -> Int
largestTensorLiteral e = maximum (here e : map largestTensorLiteral (getIRSubExprs e))
  where
    here (IRBuiltin (BTensor _) xs) = length xs
    here _ = 0

-- | Task enumeration-budget-gate-misses-nested-application: the materialization
-- budget gate must hold at a NESTED enumerable application, not only at the
-- outermost one. A two-valued outer enumeration wraps a 21845-valued inner one;
-- the inner must decline and take the plan-guided path, so no over-budget
-- domain is materialized anywhere in the body.
--
-- The control is what keeps this from asserting nothing: raising the budget
-- past the inner domain puts the very same source back on the dense path, and
-- its body then does carry the whole 21845-value domain. The difference between
-- the two shapes is the gate, and nothing else could produce it.
test_nestedEnumerationHonoursBudget :: TestTree
test_nestedEnumerationHonoursBudget = testCase "nestedEnumerationHonoursBudget" $ do
  let budget = materializationCardinality defaultCompilerConfig
  mapM_ (\name -> do
          gated <- corpusProbBody defaultCompilerConfig name
          let widest = largestTensorLiteral gated
          assertBool (name ++ " materializes a " ++ show widest
                      ++ "-value domain, over the " ++ show budget ++ " budget") $
            widest <= budget)
        ["planEnumRecCountOfLazyNested", "planEnumRecCountOfLazyNestedReadsOuter"]
  dense <- corpusProbBody defaultCompilerConfig{materializationCardinality = 100000}
             "planEnumRecCountOfLazyNested"
  largestTensorLiteral dense @?= 21845

-- | Level 4: fusing two sensors by observing their agreement is a *product* of
-- experts, not a mixture -- p(Just k) = P_cam(k) * P_depth(k). The evidence
-- Z = p(Just ANY) is that product summed over the support, and the rejected
-- mass p(Nothing) is its complement.
test_showcasePoeIsProductOfExperts :: TestTree
test_showcasePoeIsProductOfExperts = testCase "showcasePoeIsProductOfExperts" $ do
  prog <- loadCorpusProgram "showcase_poe_discrete"
  expert <- expertClassProb
  let params = [mockSymbol 42, mockSymbol 43]
  joints <- mapM (\k -> showcaseProb prog params (VEither (Right (VInt k)))) [0, 1, 2]
  expected <- mapM (\k -> (*) <$> expert 42 k <*> expert 43 k) [0, 1, 2]
  mapM_ (\(k, got, want) ->
          assertBool ("p(Just " ++ show k ++ ") = " ++ show got
                      ++ " is not P_cam(k)*P_depth(k) = " ++ show want)
            (abs (got - want) < 1e-9))
        (zip3 [0 :: Int, 1, 2] joints expected)
  z <- showcaseProb prog params (VEither (Right VAny))
  assertBool ("p(Just ANY) = " ++ show z ++ " is not the sum of the fused masses "
              ++ show (sum joints)) (abs (z - sum joints) < 1e-9)
  nothing <- showcaseProb prog params (VEither (Left VUnit))
  assertBool ("p(Nothing) = " ++ show nothing ++ " and p(Just ANY) = " ++ show z
              ++ " do not sum to one") (abs (nothing + z - 1) < 1e-9)

-- | Level 4, chained: a compound agreement predicate is the userspace spelling
-- of @observeFurther@, and fuses a third expert into the same product.
test_showcasePoeThreeSensors :: TestTree
test_showcasePoeThreeSensors = testCase "showcasePoeThreeSensors" $ do
  prog <- loadCorpusProgram "showcase_poe_three_sensors"
  expert <- expertClassProb
  let params = [mockSymbol 42, mockSymbol 43, mockSymbol 44]
  joints <- mapM (\k -> showcaseProb prog params (VEither (Right (VInt k)))) [0, 1, 2]
  expected <- mapM (\k -> (\a b c -> a * b * c) <$> expert 42 k <*> expert 43 k <*> expert 44 k)
                   [0, 1, 2]
  mapM_ (\(k, got, want) ->
          assertBool ("p(Just " ++ show k ++ ") = " ++ show got
                      ++ " is not the triple product " ++ show want)
            (abs (got - want) < 1e-9))
        (zip3 [0 :: Int, 1, 2] joints expected)

-- | Level 4 with a prior: the fused masses are unnormalized (they are a
-- prior times two likelihoods), and dividing by the evidence p(Just ANY)
-- turns them into a posterior over the support.
test_showcasePoePosteriorRenormalizes :: TestTree
test_showcasePoePosteriorRenormalizes = testCase "showcasePoePosteriorRenormalizes" $ do
  prog <- loadCorpusProgram "showcase_poe_with_prior"
  let params = [mockSymbol 42, mockSymbol 43]
  joints <- mapM (\k -> showcaseProb prog params (VEither (Right (VInt k)))) [0, 1, 2]
  z <- showcaseProb prog params (VEither (Right VAny))
  assertBool ("the evidence " ++ show z ++ " is not a proper subprobability")
    (z > 0 && z < 1)
  let posterior = map (/ z) joints
  assertBool ("the renormalized posterior " ++ show posterior ++ " does not sum to one")
    (abs (sum posterior - 1) < 1e-9)
  nothing <- showcaseProb prog params (VEither (Left VUnit))
  assertBool ("p(Nothing) = " ++ show nothing ++ " and the evidence " ++ show z
              ++ " do not sum to one") (abs (nothing + z - 1) < 1e-9)

-- | Levels 0-3: whatever a sum-typed program does, its two constructor
-- marginals partition the whole mass. This holds for a constant, for a
-- branch, for a neural Either, for continuous inner types (where the point
-- query is a dim-1 density but the marginal is a dim-0 mass), and for the
-- userspace @observe@ idiom -- where it is exactly
-- @p(Nothing) + p(Just ANY) = 1@.
test_showcaseConstructorMarginalsSumToOne :: TestTree
test_showcaseConstructorMarginalsSumToOne = testCase "showcaseConstructorMarginalsSumToOne" $
  mapM_ check
    [ ("showcase_either_const", [])
    , ("showcase_either_branch", [])
    , ("showcase_either_neural", [mockSymbol 42])
    , ("showcase_either_fromLeft", [mockSymbol 42])
    , ("showcase_either_marginal_discrete", [mockSymbol 42])
    , ("showcase_either_marginal_continuous", [])
    , ("showcase_either_marginal_injf", [])
    , ("showcase_observe_trivial", [])
    , ("showcase_observe_discrete_filter", [mockSymbol 42])
    -- Continuous base: the Just marginal is a CDF mass over the truncation
    -- interval, not a density -- see 'test_observeContinuousRenormalizes'.
    , ("showcase_observe_inequality", [])
    ]
  where
    check (name, params) = do
      prog <- loadCorpusProgram name
      l <- showcaseProb prog params (VEither (Left VAny))
      r <- showcaseProb prog params (VEither (Right VAny))
      assertBool (name ++ ": p(Left ANY) = " ++ show l ++ " and p(Right ANY) = " ++ show r
                  ++ " do not sum to one") (abs (l + r - 1) < 1e-9)

-- | Standard normal CDF, same erf identity 'IRInterpreter.irCDF' uses. Shared
-- library, so this is not an independent reimplementation of the *numerics* --
-- it is not meant to be: what 'test_observeContinuousRenormalizes' pins is the
-- STRUCTURE of the denominator (a CDF difference over the observed interval),
-- and the numerics of a single normal CDF are pinned by the corpus elsewhere.
normalCDF :: Double -> Double
normalCDF x = 0.5 * (1 + erf (x / sqrt 2))

-- | On a CONTINUOUS @observe@, @p(Just ANY)@ is the denominator that
-- normalizes the kept arm (task set-witness-any-in-constructor-slot). For
-- @let v = Normal in if v in I then right v else left ()@ the identity is
--
-- >   p(Right x) / p(Right ANY)  ==  phi(x) / (Phi(hi) - Phi(lo))    for x in I
--
-- i.e. exactly the truncated-Normal density on @I@ -- for the one-sided
-- program, @2*phi(x)*1[x>0]@.
--
-- Kept as a direct HUnit assertion rather than as more .tst rows because the
-- harness checks each query point in isolation, whereas the content here is
-- the RELATION between two of them: a dim-1 density divided by a dim-0 mass.
-- The dimensions are asserted too, since that is what separates the three ways
-- the wildcard could have been handled -- dropping the point constraint and
-- keeping the interval (dim 0, correct), keeping the point (dim 1, what the
-- crash was reaching for), or marginalising the whole observation away
-- (dim 0 but mass 1, the full-ANY short-circuit's answer).
--
-- The two-sided program earns its place by having a denominator that is a CDF
-- *difference*: the one-sided 0.5 is also what several wrong answers produce.
test_observeContinuousRenormalizes :: TestTree
test_observeContinuousRenormalizes = testCase "observeContinuousRenormalizes" $
  mapM_ check
    [ ("showcase_observe_inequality", 0.0, 1 / 0, [0.25, 1.0, 2.0], [-0.25, -3.0])
    , ("observeTwoSidedInterval",     0.0, 1.0,   [0.25, 0.5, 0.75], [-0.25, 1.5])
    ]
  where
    stdNormalPdf x = exp (negate (x * x) / 2) / sqrt (2 * pi)
    check (name, lo, hi, inside, outside) = do
      prog <- loadCorpusProgram name
      (z, zDim) <- showcaseProbDim prog [] (VEither (Right VAny))
      let expectedZ = normalCDF hi - normalCDF lo
      assertBool (name ++ ": p(Just ANY) = " ++ show z ++ ", expected the interval mass "
                   ++ show expectedZ) (abs (z - expectedZ) < 1e-9)
      assertEqual (name ++ ": p(Just ANY) must be a discrete mass, not a density") 0 zDim
      forM_ inside $ \x -> do
        (px, pxDim) <- showcaseProbDim prog [] (VEither (Right (VFloat x)))
        assertEqual (name ++ ": p(Just " ++ show x ++ ") must stay a density") 1 pxDim
        assertBool (name ++ ": p(Just " ++ show x ++ ")/p(Just ANY) = " ++ show (px / z)
                     ++ " is not the truncated density " ++ show (stdNormalPdf x / expectedZ))
                   (abs (px / z - stdNormalPdf x / expectedZ) < 1e-9)
      forM_ outside $ \x -> do
        (px, _) <- showcaseProbDim prog [] (VEither (Right (VFloat x)))
        assertEqual (name ++ ": p(Just " ++ show x ++ ") outside the observed interval") 0.0 px

-- ---------------------------------------------------------------------------
-- IRConstruct / IRDestruct scaffolding (design ir-reengineering, slice S1a)
--
-- Nothing in the compiler builds these yet -- every row here hand-constructs
-- an IR fragment to validate the dispatch tables added in this slice before
-- any real producer exercises them for the first time (S1b/S1c/S1d/S1e).
-- ---------------------------------------------------------------------------

-- | 'headHash' must give every 'ConTag' and every 'Accessor' its own hash
-- contribution -- the parent design's own risk section calls this out
-- explicitly, since a collision would let CSE silently share two distinct
-- nodes as though they were equal.
test_headHashDistinguishesConTagsAndAccessors :: TestTree
test_headHashDistinguishesConTagsAndAccessors = testCase
  "headHash separates every ConTag and every Accessor" $ do
    let conTags   = [TgTuple, TgCons, TgLeft, TgRight]
        accessors = [ AcFst, AcSnd, AcHead, AcTail, AcFromLeft, AcFromRight
                    , AcIsLeft, AcIsRight, AcTheta 0, AcSubtree 0 ]
        conHashes = [ ("IRConstruct " ++ show t, headHash (IRConstruct t (replicate (conTagArity t) (IRVar "x"))))
                    | t <- conTags ]
        accHashes = [ ("IRDestruct " ++ show a, headHash (IRDestruct a (IRVar "x"))) | a <- accessors ]
        allHashes = conHashes ++ accHashes
        dupes = [ (n1, n2) | (i, (n1, h1)) <- zip [0 :: Int ..] allHashes
                            , (n2, h2) <- drop (i + 1) allHashes
                            , h1 == h2 ]
    assertBool ("headHash collision(s) among ConTag/Accessor: " ++ show dupes) (null dupes)

-- | The interpreter's neural primitive (design ir-package-boundary, B5): a
-- name the injected oracle binds is answered by the oracle, applied directly
-- or passed as a function value, and a local binding of the name shadows it.
test_neuralOracleInterpretation :: TestTree
test_neuralOracleInterpretation = testCase
  "a neural call is answered by the injected oracle" $ do
    let net = NeuralPrimitive
          { neuralSignature = Just (ITArrow ITFloat (ITList ITFloat))
          , neuralEval = \v -> case v of
              VFloat x -> VList (ListCont (VFloat (x * 10)) EmptyList)
              _ -> error "net: not a float" }
        oracle = neuralOracle [("net", net)]
        eval = generateDet oracle (mustCheck (IREnv [] [] [])) []
        arg = IRConst (VFloat 2)
        expected = Right (VList (ListCont (VFloat 20) EmptyList))
    eval (IRApply (IRVar "net") arg) @?= expected
    -- First-class: (\g -> g 2) net
    eval (IRApply (IRLambda "g" (IRApply (IRVar "g") arg)) (IRVar "net")) @?= expected
    -- A local binding named like the network shadows it.
    eval (IRApply (IRLambda "net" (IRApply (IRVar "net") arg)) (IRLambda "y" (IRVar "y"))) @?= Right (VFloat 2)
    -- Without the oracle the name is unbound.
    assertBool "no oracle, no network" (isLeft (evalClosedIR (IRApply (IRVar "net") arg)))
    oracleSignatures oracle @?= [("net", ITArrow ITFloat (ITList ITFloat))]

-- | 'IRInterpreter.generate' must evaluate every 'ConTag'/'Accessor' shape of
-- 'IRConstruct'/'IRDestruct' correctly.
test_irConstructDestructInterpreterDispatch :: TestTree
test_irConstructDestructInterpreterDispatch = testCase
  "IRConstruct/IRDestruct interpret correctly for every ConTag/Accessor" $ do
    let a = IRConst (VFloat 1.0)
        b = IRConst (VFloat 2.0)
        tup = IRConstruct TgTuple [a, b]
        consE = IRConstruct TgCons [a, IRConst (VList EmptyList)]
        leftE = IRConstruct TgLeft [a]
        rightE = IRConstruct TgRight [a]
        tt = VThetaTree (ThetaTree [10.0, 20.0] [ThetaTree [99.0] []])
    evalClosedIR tup                            @?= Right (VTuple (VFloat 1.0) (VFloat 2.0))
    evalClosedIR (IRDestruct AcFst tup)          @?= Right (VFloat 1.0)
    evalClosedIR (IRDestruct AcSnd tup)          @?= Right (VFloat 2.0)
    evalClosedIR consE                          @?= Right (VList (ListCont (VFloat 1.0) EmptyList))
    evalClosedIR (IRDestruct AcHead consE)       @?= Right (VFloat 1.0)
    evalClosedIR (IRDestruct AcTail consE)       @?= Right (VList EmptyList)
    evalClosedIR leftE                          @?= Right (VEither (Left (VFloat 1.0)))
    evalClosedIR rightE                         @?= Right (VEither (Right (VFloat 1.0)))
    evalClosedIR (IRDestruct AcFromLeft leftE)   @?= Right (VFloat 1.0)
    evalClosedIR (IRDestruct AcFromRight rightE) @?= Right (VFloat 1.0)
    evalClosedIR (IRDestruct AcIsLeft leftE)     @?= Right (VBool True)
    evalClosedIR (IRDestruct AcIsRight leftE)    @?= Right (VBool False)
    evalClosedIR (IRDestruct (AcTheta 1) (IRConst tt))   @?= Right (VFloat 20.0)
    evalClosedIR (IRDestruct (AcSubtree 0) (IRConst tt)) @?= Right (VThetaTree (ThetaTree [99.0] []))

-- | A recursion-guarding argument spelled as 'IRDestruct AcTail' must be
-- recognised as a structural descent by 'hasTailDescent', or a legitimately
-- batched-eligible recursive program would be falsely refused.
test_hasTailDescentRecognisesNewShape :: TestTree
test_hasTailDescentRecognisesNewShape = testCase
  "a recursive call descending via IRDestruct AcTail is accepted" $ do
    -- The behaviour under test: a tail descent must be recognised. The call
    -- sits under a per-element select inside a tensor map's body, which the
    -- split pass does not reach, so only the descent admits it.
    case generateFunctionsBatched False (recEnv (IRDestruct AcTail (IRVar "sample"))) of
      Left msg -> assertFailure ("batched mode refused a legitimate IRDestruct AcTail descent: " ++ msg)
      Right _  -> return ()
    -- Negative control: an undescended recursive argument is still refused, so
    -- the acceptance above is not merely a guard that has gone slack.
    case generateFunctionsBatched False (recEnv (IRVar "sample")) of
      Left msg -> assertBool ("wrong diagnostic for an undescended recursive call: " ++ msg)
                    ("under a value-dependent branch the batch is not split at" `isInfixOf` msg)
      Right _  -> assertFailure "batched mode accepted a non-descending recursive call under an unsplit select"
  where
    recEnv tailArg = mustCheck $ IREnv
      [IRFunGroup { groupName = "main", refusedVariants = []
                  , probFun = Just (IRLambda "sample"
                      (IRIf (IROp OpEq (IRVar "sample") (IRConst (VList EmptyList)))
                            (IRConst (VFloat 1.0))
                            (IRBuiltin (BReduce ROpAdd 0)
                              [IRBuiltin BMap
                                [ IRLambda "d" (IRSelect (IROp OpGreaterThan (IRVar "d") (IRDestruct AcHead (IRVar "sample")))
                                                        (IRConst (VFloat 0.0))
                                                        (IRApply (IRVar "main_prob") tailArg))
                                , IRBuiltin (BTensor [EFixed 2]) [IRConst (VFloat 1.0), IRConst (VFloat 2.0)] ]])), "")
                  , genFun = Nothing, integFun = Nothing
                  , writeLogitsFun = Nothing, normalFun = Nothing, groupDoc = ""
                  , sampleDomain = Nothing, maskVariantOf = Nothing }]
      [] []

-- | Task batched-value-dependent-recursion: a recursive prob call under a
-- per-element select is split there ('splitStructureSelects'), so it runs
-- only for the elements that take its arm and terminates as the scalar
-- recursion does; and an entry call into a recursion from outside it is not
-- judged as recursion at all (task batched-recursion-entry-call-needs-descent).
test_valueDependentRecursionSplits :: TestTree
test_valueDependentRecursionSplits = testGroup "value-dependent recursion (batched)"
  [ testCase "a recursive prob call under a per-element select is split" $
      case generateFunctionsBatched False (env [("main", recBody)]) of
        Left msg -> assertFailure ("batched mode refused a split-able value-dependent recursion: " ++ msg)
        Right ls -> do
          let src = unlines ls
          assertBool ("no split_uniform guard in: " ++ src) ("split_uniform(" `isInfixOf` src)
          assertBool ("the method does not run under split_retry: " ++ src) ("return split_retry(" `isInfixOf` src)
  , testCase "an entry call into a recursion is not judged as recursion" $
      -- `entry` calls the recursive `main` unconditionally and without any
      -- descent; only calls inside main's own cycle are recursion.
      case generateFunctionsBatched False
             (env [("main", recBody), ("entry", IRLambda "sample" (IRApply (IRApply (IRVar "main_prob") (IRVar "sample")) (IRConst (VFloat 3.0))))]) of
        Left msg -> assertFailure ("batched mode refused an entry call into a recursion: " ++ msg)
        Right _  -> return ()
  ]
  where
    -- main sample x = if x < sample then 0.5 else main sample (x + 1): the
    -- guard reads the per-element sample, the recursion argument descends
    -- into no list.
    recBody = IRLambda "sample" (IRLambda "x"
      (IRSelect (IROp OpLessThan (IRVar "x") (IRVar "sample"))
                (IRConst (VFloat 0.5))
                (IRApply (IRApply (IRVar "main_prob") (IRVar "sample"))
                         (IROp OpPlus (IRVar "x") (IRConst (VFloat 1.0))))))
    env groups = mustCheck $ IREnv
      [ IRFunGroup { groupName = n, refusedVariants = []
                   , probFun = Just (b, ""), genFun = Nothing, integFun = Nothing
                   , writeLogitsFun = Nothing, normalFun = Nothing, groupDoc = ""
                   , sampleDomain = Nothing, maskVariantOf = Nothing }
      | (n, b) <- groups ] [] []

-- | A prob/integ path may call a /pure callee/: a recursive deterministic
-- helper's forward evaluator (task batched-prob-path-calls-recursive-helper-gen)
-- or a helper's Gaussian parameters (task
-- batched-prob-path-calls-helper-normal-params). A random recursive generator
-- is still refused, and a pure callee no prob/integ path reaches is not
-- emitted (so its body cannot cost the program its eligibility).
test_batchedPureCallees :: TestTree
test_batchedPureCallees = testGroup "pure callees of a prob path (batched)"
  [ testCase "a recursive deterministic helper is called through its forward evaluator" $
      expectSource (env [main_ (callOf "fact_gen"), genOnly "fact" factBody]) $ \src -> do
        assertHas src "def evaluate(self, x):"
        assertHas src "fact.evaluate(x)"
        -- The evaluator is pure, so its value-dependent recursion is split
        -- like a recursive forward's, not eagerly selected.
        assertHas src "return split_retry(_split_kernel, x)"
        assertHas src "fact.evaluate((x + -1.0))"
  , testCase "a random recursive generator stays refused" $
      case generateFunctionsBatched False (env [main_ (callOf "geo_gen"), genOnly "geo" geoBody]) of
        Left msg -> assertBool ("unexpected refusal: " ++ msg)
                      ("calls geo_gen, which is not a forward/integrate method" `isInfixOf` msg)
        Right ls -> assertFailure ("batched mode admitted a prob path drawing from a random generator:\n" ++ unlines ls)
  , testCase "an unreached evaluator is not emitted" $
      -- Only the generate of `user` calls `fact`: no prob path reads it.
      expectSource (env [ main_ (IRConst (VFloat 1.0)), genOnly "fact" factBody
                        , genOnly "user" (IRLambda "x" (IRApply (IRVar "fact_gen") (IRVar "x"))) ]) $ \src ->
        assertBool ("an evaluator nothing calls was emitted:\n" ++ src) (not ("def evaluate" `isInfixOf` src))
  , testCase "a helper's Gaussian parameters are emitted and called" $
      expectSource (env [main_ (IRDestruct AcFst (IRApply (IRVar "sh_normal") (IRVar "x"))), normalOnly "sh" shBody]) $ \src -> do
        assertHas src "def normal_params(self, mu):"
        assertHas src "sh.normal_params(x)"
  , testCase "a nullary helper's Gaussian parameters are called, not referenced" $
      expectSource (env [main_ (IRDestruct AcFst (IRVar "sh_normal")), normalOnly "sh" (IRConstruct TgTuple [IRConst (VFloat 0.0), IRConst (VFloat 1.0)])]) $ \src ->
        assertHas src "(sh.normal_params)()"
  ]
  where
    expectSource e k = case generateFunctionsBatched False e of
      Left msg -> assertFailure ("batched mode refused: " ++ msg)
      Right ls -> k (unlines ls)
    assertHas src needle = assertBool ("no `" ++ needle ++ "` in:\n" ++ src) (needle `isInfixOf` src)
    -- main sample x = sample == <rhs>
    callOf g = IRApply (IRVar g) (IRVar "x")
    main_ rhs = (group "main") { probFun = Just (IRLambda "sample" (IRLambda "x"
                  (IRSelect (IROp OpEq (IRVar "sample") rhs) (IRConst (VFloat 1.0)) (IRConst (VFloat 0.0)))), "") }
    genOnly n b = (group n) { genFun = Just (b, "") }
    normalOnly n b = (group n) { normalFun = Just (b, "") }
    -- fact x = if x < 1.5 then 1.0 else fact (x - 1) * x
    factBody = IRLambda "x" (IRIf (IROp OpLessThan (IRVar "x") (IRConst (VFloat 1.5)))
                 (IRConst (VFloat 1.0))
                 (IROp OpMult (IRApply (IRVar "fact_gen") (IROp OpPlus (IRVar "x") (IRConst (VFloat (-1.0))))) (IRVar "x")))
    -- geo x = if Uniform < 0.5 then x else geo (x + 1)
    geoBody = IRLambda "x" (IRIf (IROp OpLessThan (IRSample IRUniform) (IRConst (VFloat 0.5)))
                 (IRVar "x")
                 (IRApply (IRVar "geo_gen") (IROp OpPlus (IRVar "x") (IRConst (VFloat 1.0)))))
    -- sh mu = (mu, 2.0)
    shBody = IRLambda "mu" (IRConstruct TgTuple [IRVar "mu", IRConst (VFloat 2.0)])
    group n = IRFunGroup { groupName = n, refusedVariants = []
                         , probFun = Nothing, genFun = Nothing, integFun = Nothing
                         , writeLogitsFun = Nothing, normalFun = Nothing, groupDoc = ""
                         , sampleDomain = Nothing, maskVariantOf = Nothing }
    env groups = mustCheck $ IREnv groups [] []

-- ======== Utils.splitByString ========

-- These two properties are deliberately *not* @prop_@-prefixed. This module's
-- @$(allProperties)@ splice reifies each @prop_@ name it finds in the source,
-- and a binding this far down the file is not yet reifiable at the splice, so
-- the prefix would earn a "found in source file but was not in scope" warning
-- rather than a registration. They are registered by hand below instead --
-- the same arrangement 'TestFuzz' uses for @fuzzSamplingMatchesPDF@.

-- | Strings over a small alphabet, so that a generated delimiter actually
-- occurs in a generated input often enough to exercise the matching path.
splitByStringOperand :: Gen String
splitByStringOperand = listOf (elements "ab_t")

-- | 'splitByString' never drops input: the two halves always concatenate back
-- to the original, delimiter present or not.
--
-- This is the property the task
-- @utils-splitbystring-drops-input-without-delimiter@ asked for. Its premise
-- -- that a delimiter-free input comes back as @("", "")@ -- is false: that
-- result belongs to the @[]@ clause, which terminates the recursion, and the
-- prefix consumed on the way down is rebuilt on the way out by @(c:x, y)@. A
-- delimiter-free input therefore comes back whole in the first half.
splitByStringLosesNothing :: Property
splitByStringLosesNothing =
  forAll splitByStringOperand $ \d ->
  forAll splitByStringOperand $ \s ->
    uncurry (++) (splitByString d s) === s

-- | The split is at the *first* occurrence: the delimiter stays at the head of
-- the second half and never appears in the first. 'getTag' depends on the
-- former (a tag is returned with its @_t@ prefix attached) and 'untag' on the
-- latter.
splitByStringSplitsAtFirstOccurrence :: Property
splitByStringSplitsAtFirstOccurrence =
  forAll (splitByStringOperand `suchThat` (not . null)) $ \d ->
  forAll splitByStringOperand $ \s ->
    let (before, after) = splitByString d s
    in not (d `isInfixOf` before) .&&. (null after || d `isPrefixOf` after)

-- | Table-driven companion to the two properties above, plus the contract the
-- only two callers in the tree rely on.
--
-- @untag@ and @getTag@ (SPLL.Typing.ForwardChaining) split a chain name on the
-- @_t@ tag prefix, and the delimiter-absent case is not a corner: instrumenting
-- them showed 21 distinct untagged names reaching @untag@ across three small
-- corpus programs. @untag@ must be the identity there, because its result is
-- handed to @findExprWithCN@, which @error@s on a name it cannot find -- so the
-- alleged @("", "")@ behaviour would be a hard compile failure on every
-- program, not a silent wrong answer.
splitByStringTests :: TestTree
splitByStringTests = testGroup "Utils.splitByString"
  [ testCase "delimiter absent: the whole input survives in the first half" $
      splitByString "|" "abc" @?= ("abc", "")
  , testCase "delimiter absent, empty input" $
      splitByString "|" "" @?= ("", "")
  , testCase "delimiter absent, delimiter longer than the input" $
      splitByString "abcd" "abc" @?= ("abc", "")
  , testCase "match at the start" $
      splitByString "|" "|cd" @?= ("", "|cd")
  , testCase "match in the middle keeps the delimiter on the tail" $
      splitByString "|" "ab|cd" @?= ("ab", "|cd")
  , testCase "match at the end" $
      splitByString "|" "ab|" @?= ("ab", "|")
  , testCase "multi-character delimiter" $
      splitByString "::" "ab::cd" @?= ("ab", "::cd")
  , testCase "splits at the first occurrence only" $
      splitByString "|" "a|b|c" @?= ("a", "|b|c")
  , testCase "empty delimiter matches immediately" $
      splitByString "" "abc" @?= ("", "abc")
  , testCase "untag is the identity on an untagged chain name" $
      untag "ast14" @?= "ast14"
  , testCase "getTag is empty on an untagged chain name" $
      getTag "ast14" @?= ""
  , testCase "untag strips a tag" $
      untag "ast17_t1" @?= "ast17"
  , testCase "getTag returns the tag with its prefix attached" $
      getTag "ast0_t0" @?= "_t0"
  , testCase "untag and getTag partition a tagged chain name" $
      (untag "ast12_t1" ++ getTag "ast12_t1") @?= "ast12_t1"
  , testProperty "concatenating the halves recovers the input" splitByStringLosesNothing
  , testProperty "splits at the first occurrence" splitByStringSplitsAtFirstOccurrence
  ]

-- ===========================================================================
-- let-binder DiscreteValues threading (pin-analysis-let-binder-tag)
-- ===========================================================================

-- The directly-applied-lambda (`let`) case in 'SPLL.Analysis.annotateIn' binds
-- the argument's tags to the parameter before annotating the lambda body, so a
-- let-bound enumerable is visible *inside* its own body.
--
-- This cannot be pinned by a '.tst' corpus entry, which is why it is a unit
-- test: 'applyTags' independently recomputes the same tag for the 'Apply' node
-- itself, so the node IRCompiler actually reads keeps its 'DiscreteValues'
-- either way. Only *interior* nodes differ -- the bound variable's own 'Var'
-- occurrences, and any 'InjF' whose operand set they complete -- and nothing
-- downstream reads those today. Deleting the case therefore leaves the whole
-- suite green and emits byte-identical Python for every corpus program
-- (investigation analysis-lambda-discrete-binding), so the assertion has to be
-- made against the annotated AST directly.
--
-- That green suite is not hypothetical: the branch was swept as dead code once
-- already (e0993e8, 2026-06-06) and had to be reinstated (c63277a, 2026-08-30).
-- These two assertions are what make the next such sweep fail.

-- | @let s = <enumerable Int> in s ++ 1@ -- the smallest shape with both an
-- interior 'Var' occurrence of the bound name and an 'InjF' whose operand set
-- only that occurrence's tag can complete.
letBinderSrc :: String
letBinderSrc = "main = draw s = (if (Uniform < 0.5) then 1 else 0) in s ++ 1\n"

-- | Parse, RType-infer, enum-annotate: the pipeline prefix 'SPLL.Prelude' runs
-- before anything reads a 'DiscreteValues' tag.
annotatedLetBinder :: Program
annotatedLetBinder = annotateEnumsProg rtyped
  where
    parsed = either (\e -> error ("parse failed: " ++ show e)) id
               (tryParseProgram "test" letBinderSrc)
    rtyped = either (\e -> error ("rtype inference failed: " ++ show e)) id
               (tryAddRTypeInfo parsed)

-- | The 'DiscreteValues' payloads carried by the annotated nodes matching a
-- predicate. An untagged node contributes nothing, so a dropped tag shows up
-- as @[]@ rather than as a missing node.
discretesAt :: (Expr -> Bool) -> Program -> [MultiValue]
discretesAt matches prog =
  [mv | e <- allNodes prog, matches e, DiscreteValues mv <- tags (getTypeInfo e)]

letBinderTagTests :: TestTree
letBinderTagTests = testGroup "let binder threads DiscreteValues into the body"
  [ testCase "the bound variable's interior Var occurrence carries the argument's tag" $
      assertEqual "Var s" [MultiDiscretes [VInt 1, VInt 0]]
        (discretesAt isVarS annotatedLetBinder)
  , testCase "the InjF whose operand set that Var completes is tagged" $
      assertEqual "InjF plusI" [MultiDiscretes [VInt 2, VInt 1]]
        (discretesAt isPlusI annotatedLetBinder)
  ]
  where
    isVarS (Expr _ (Var n)) = n == "s"
    isVarS _ = False
    isPlusI (Expr _ (InjF (Named n) _)) = n == "plusI"
    isPlusI _ = False

-- | A recursion called on closed-constant arguments is unrolled by the enum
-- annotation (task recursive-consumer-of-recursive-random-list-refused):
-- @rollout 3@ gets its four-list domain, which is what lets @len (rollout 3)@
-- enumerate @len@'s argument. The bounds are pinned too: a tree recursion
-- (two recursive calls) is not unrolled, and neither is one deeper than the
-- fuel; both keep the old answer, no tag.
recursionUnrollTagTests :: TestTree
recursionUnrollTagTests = testGroup "enum annotation unrolls a recursion on constant arguments"
  [ testCase "rollout 3 is tagged with its four lists" $
      assertEqual "values of main" (Just 4) (length . multiValueToValueList <$> mainTag (rolloutSrc "3"))
  , testCase "past the unroll fuel it stays untagged" $
      assertEqual "values of main" Nothing (length . multiValueToValueList <$> mainTag (rolloutSrc "100"))
  , testCase "a tree recursion is not unrolled" $
      assertEqual "values of main" Nothing (mainTag (unlines
        [ "fib n = if n < 2 then n else fib (n - 1) + fib (n - 2)"
        , "main = fib 5" ]))
  ]
  where
    rolloutSrc k = unlines
      [ "rollout k = if k == 0 then [] else (if Uniform < 0.5 then [] else 1 : rollout (k - 1))"
      , "main = rollout " ++ k ]
    mainTag src =
      let parsed = either (\e -> error ("parse failed: " ++ show e)) id (tryParseProgram "test" src)
          rtyped = either (\e -> error ("rtype inference failed: " ++ show e)) id (tryAddRTypeInfo parsed)
      in case lookup "main" (functions (annotateEnumsProg rtyped)) of
           Just e -> case [mv | DiscreteValues mv <- tags (getTypeInfo e)] of
             [mv] -> Just mv
             _ -> Nothing
           Nothing -> error "no main"

-- | 'definitelyUntagged' lets the enum annotation refute a node from its shape
-- before forcing any operand's value set (task
-- plan-fold-mutual-recursion-blowup). The case that needs it is recursion
-- through two functions: at @oddSum ds@, the look-through continues into
-- @evenSum (rest ds)@ and only there meets the refused recursive call, so
-- before the fix it had already propagated @dig@ and @rest@ over the whole of
-- @ds@'s domain -- for an @of@ annotation, every enumerated list -- to reach a
-- verdict of "untagged". At barcode depth 6 that was 36 GB of allocation.
--
-- The first test pins the order: @ds@'s value set throws if forced, so it
-- passes only if the verdict is reached without it. The second pins
-- soundness across the corpus: wherever the shape check says "untagged", the
-- real pass must agree, or the short circuit would be dropping tags.
untaggedShortCircuitTests :: Corpus -> IO TestTree
untaggedShortCircuitTests corpus = do
  sweep <- corpusSweepAll corpus SweepSpec
    { sweepName = "Internals.enum annotation refutes a recursive fold without forcing its argument.every corpus node judged untagged by shape carries no DiscreteValues"
    , sweepTier = Default, sweepSlow = IgnoreSlow, sweepSelect = const True
    , sweepNote = "definitelyUntagged's shape check never contradicts the real enum annotation" } $ \es ->
      return (untaggedCorpusCase es)
  return $ testGroup "enum annotation refutes a recursive fold without forcing its argument"
    [ untaggedUnitCase, sweep ]

untaggedUnitCase :: TestTree
untaggedUnitCase =
    testCase "mutually recursive fold: untagged, argument's value set never forced" $ do
      let rtyped = either (\e -> error ("rtype inference failed: " ++ show e)) id
                     (tryAddRTypeInfo (either (\e -> error ("parse failed: " ++ show e)) id
                                         (tryParseProgram "test" mutualFoldSrc)))
          funEnv = functions rtyped
          call = case lookup "main" funEnv of
            Just (Expr _ (Lambda _ (Expr _ (InjF _ (c : _))))) -> c
            other -> error ("unexpected main shape: " ++ show other)
          poisoned = [("ds", [DiscreteValues (error "the argument's value set was forced")])]
          annotated = annotate (adts rtyped) funEnv poisoned call
      r <- try (evaluate (length [mv | DiscreteValues mv <- tags (getTypeInfo annotated)]))
      case r of
        Left (ErrorCall msg) -> assertFailure ("annotating oddSum ds forced its argument: " ++ msg)
        Right n -> assertEqual "DiscreteValues tags on oddSum ds" 0 n

untaggedCorpusCase :: [CorpusEntry] -> TestTree
untaggedCorpusCase entries =
    testCase "every corpus node judged untagged by shape carries no DiscreteValues" $ do
      judged <- forM entries $ \entry -> do
        let path = cePpl entry
        case tryAddRTypeInfo' (ceProgram entry) of
          Left _ -> return 0
          Right rtyped -> do
            let funEnv = functions rtyped
                annotated = annotateEnumsProg rtyped
                refuted = [e | (e, judged) <- concatMap (asJudged id . snd) (functions annotated), definitelyUntagged funEnv [] judged]
                wrong = [e | e <- refuted, not (null [() | DiscreteValues _ <- tags (getTypeInfo e)])]
            case wrong of
              [] -> return (length refuted)
              (e : _) -> assertFailure (path ++ ": judged untagged but tagged: " ++ show e) >> return 0
      -- Non-vacuity: the check has to say "untagged" somewhere for the
      -- implication to mean anything.
      assertBool "definitelyUntagged never answered True over the corpus" (sum judged > 0)
  where
    tryAddRTypeInfo' p = either (Left . show) Right (tryAddRTypeInfo p)
    -- Each node, beside the node the real pass judged in its place. The body
    -- of a `let` of a closed constant is annotated with the constant
    -- substituted and its tags carried back onto the body as written
    -- ('annotateIn'), so the pass judged the substituted node: @rollout k@
    -- under @draw k = 3 in ..@ was judged as @rollout 3@, which may unroll
    -- (task draw-intro-around-recursive-callee-argument-floored).
    asJudged subst e = (e, subst e) : case e of
      Expr _ (Apply l@(Expr _ (Lambda param lamBody)) v)
        | closedConstant (subst v) ->
            (l, subst l) : asJudged subst v ++ asJudged (substituteVar param (subst v) . subst) lamBody
      _ -> concatMap (asJudged subst) (getSubExprs e)

-- | No `of`, `of _`, a partly written clause and the fully written clause
-- denote one resolved annotation, so they must compile to the same module,
-- byte for byte (task of-annotation-and-auto-derived-enumeration-divergence).
-- Each group's programs differ only in the declaration line. Before, a written
-- clause alone tagged the read, which routed an under-budget domain to dense
-- enumeration and the rest to the plan engine; and listing a wide domain
-- through its accessors never finished compiling.
annotationSpellingTests :: TestTree
annotationSpellingTests = testGroup "neural annotation spellings compile identically"
  [ spelling "a Bool pair (dense, under budget)"
      ["(Bool, Bool))", "(Bool, Bool)) of _", "(Bool, Bool)) of ([True, False], _)", "(Bool, Bool)) of ([True, False], [True, False])"]
      (\decl -> [ "neural n :: (Symbol -> " ++ decl
                , "main s = draw x = n s in if fst x then 1 else (if snd x then 2 else 0)" ])
  , spelling "a depth-3 recursive ADT"
      ["Scene)", "Scene) of _", "Scene) of 3x.{Empty | SCons {NoObj | Obj {Red|Green|Blue}} x}", "Scene) of 3x.{Empty | SCons _ x}"]
      (\decl -> [ "data Color = Red | Green | Blue"
                , "data Object = NoObj | Obj color::Color"
                , "data Scene = Empty | SCons obj::Object, rest::Scene depth 3"
                , "neural readScene :: (Symbol -> " ++ decl
                , "numRed s = case s of { Empty -> 0.0; SCons o r -> (case o of { Obj c -> if isRed c then 1.0 else 0.0; NoObj -> 0.0 }) + numRed r }"
                , "main sym = draw scene = readScene sym in if numRed scene > 1.5 then 1 else 0" ])
  , spelling "a continuous leaf beside a discrete one"
      ["Either Bool Float)", "Either Bool Float) of _", "Either Bool Float) of ([True, False] | Real)", "Either Bool Float) of (_ | Real)", "Either Bool Float) of ([True, False] | _)"]
      (\decl -> [ "neural nn :: (Symbol -> " ++ decl
                , "main s = draw x = nn s in case x of { Left b -> (if b then 1 else 2); Right _ -> 0 }" ])
  , spelling "a 3^12-value tuple (over budget, through twelve accessors)"
      [wide, wide ++ " of _"]
      (\decl -> [ "data Color = Red | Green | Blue"
                , "neural readColor :: (Symbol -> " ++ decl
                , "main sym = draw s = readColor sym in if isRed (fst s) then 1 else (if isRed (fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd s))))))))))) then 1 else (if isRed (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd s))))))))))) then 1 else 0))" ])
  ]
  where
    wide = foldr (\_ t -> "(Color, " ++ t ++ ")") "Color" [1 .. 11 :: Int] ++ ")"
    spelling name decls mkSrc = testCase name $ do
      modules <- forM decls $ \decl -> do
        let src = unlines (mkSrc decl)
        r <- timeout 20000000 (evaluate (forceString (compiledPython src)))
        case r of
          Nothing -> assertFailure ("did not compile within 20s: " ++ decl) >> return ""
          Just m -> return m
      forM_ (zip decls modules) $ \(decl, m) ->
        assertEqual ("module for `" ++ decl ++ "` against `" ++ head decls ++ "`") (head modules) m
    forceString s = length s `seq` s
    compiledPython src = case either (Left . show) Right (tryParseProgram "test" src) >>= compile defaultCompilerConfig of
      Left e -> error ("compile failed: " ++ e)
      Right env -> unlines (SPLL.CodeGenPyTorch.generateFunctions True env)

-- | Analysis's structural rules ('structuralTag') act on a value set without
-- listing it; listing ('listedTag') is the reference they replace. At every
-- corpus node a rule answers with wholly discrete, listable operands and
-- listing answers too, the two must give the same set in the same canonical
-- form -- which is what keeps every corpus program's emitted module unchanged
-- by the rules.
--
-- Where listing answers nothing the rule may still answer: listing voids a
-- tag on any failed evaluation, so @fromRightPartial@ of a value set holding a
-- @Left@ has none, while the rule gives the Right arm's values -- the same
-- filtering listing already applies to an ADT field accessor. That is a
-- refinement, not a disagreement, and is not compared.
structuralPropagationTests :: Corpus -> IO TestTree
structuralPropagationTests corpus = corpusSweepAll corpus SweepSpec
  { sweepName = "Internals.structural enum propagation agrees with listing"
  , sweepTier = Default, sweepSlow = IgnoreSlow, sweepSelect = const True
  , sweepNote = "each structural enum rule agrees with listing at every listable corpus node" } $ \es ->
  return $ testGroup "structural enum propagation agrees with listing"
  [ testCase "every corpus node a structural rule answers" $ do
      (compared, wide, direct) <- compareStructuralWithListing es
      -- Non-vacuity: the corpus must exercise the rules, and the direct
      -- listing must be pinned against 'listedTag' somewhere before it
      -- stands in for it on a wide node.
      assertBool ("structural rules answered only " ++ show compared ++ " corpus nodes") (compared > 100)
      assertBool ("the direct listing agreed with listedTag at only " ++ show direct ++ " corpus nodes") (direct > 100)
      -- The wide half: if the corpus stops holding a node above the bound,
      -- the direct-listing path is unreached and this guard should go.
      assertBool "no corpus node lists above the bound" (wide > 0)
  ]

-- | How many tuples 'listedTag' may evaluate per node: the product of the
-- operands' value counts. It evaluates the forward function once per tuple
-- through the IR interpreter, ~50 us each, so this is ~3 s at worst. Above it
-- the reference is 'directListing' instead (task
-- structural-enum-propagation-test-is-the-critical-path). Every corpus node
-- but one is at or below 2^14; the exception is the 20-field @Face@
-- constructor of drawProductReadPerField20 (2^20 tuples, ~53 s through the
-- interpreter, ~1 s directly).
structuralListingBound :: Integer
structuralListingBound = 65536

-- | Past this many tuples a node is not listed at all, not even directly:
-- the listing is a materialized value list, and the 4-slot CLEVR scene of
-- neural/countConditionalComposedHelperSceneEdit (97^4, ~88M scenes) ran the
-- test binary out of 6 GB (task
-- count-conditional-composed-helper-edit-loses-probability). The widest node
-- compared is the 2^20 @Face@ of drawProductReadPerField20.
structuralListingCeiling :: Integer
structuralListingCeiling = 2 ^ (22 :: Int)

-- | Listing without the interpreter, for the ADT implicit functions
-- (constructors, constructor tests, field accessors): the same cross product,
-- filtered by 'implicitFunctionApplicable' and evaluated by
-- 'implicitFunctionImpl' -- which is what the interpreter itself dispatches
-- an implicit function to -- then put in canonical form exactly as
-- 'listedTag' (uncapped) does. 'Nothing' for any other InjF. Pinned equal to
-- 'listedTag' at every corpus node within the bound where it answers.
directListing :: [ADTDecl] -> String -> [MultiValue] -> Maybe (Maybe MultiValue)
directListing ds name operands
  | isImplicit = Just $
      -- Without the whole-value 'nubValues' 'listedTag' applies first: it
      -- cannot change 'valueListToMultiValue''s answer, which de-duplicates
      -- every leaf, and over 2^20 values it would be most of the cost.
      case concatMap evalAt (mapM multiValueToValueList operands) of
        [] -> Nothing
        vals -> Just (valueListToMultiValue vals)
  | otherwise = Nothing
  where
    -- The IR's accessor of a field reads it where the constructor has it. A total
    -- accessor answers that in a Just and Nothing elsewhere; the internal read
    -- ('fieldReads') is it as such.
    isTotal = isJust (PF.partialRead ds name)
    irName = case [ fst (fs !! i) | Just (c, i) <- [lookup name (fieldReads ds)], d <- ds, (c', fs) <- constructors d, c' == c ] of
      f : _ -> f
      [] -> name
    isImplicit = irName `elem` implicitFunctionNames (map irADTDecl ds)
    evalAt t
      | implicitFunctionApplicable (map irADTDecl ds) irName t =
          let v = implicitFunctionImpl (map irADTDecl ds) irName t in [ if isTotal then VEither (Right v) else v ]
      | otherwise = [ VEither (Left VUnit) | isTotal ]

-- | Compare each structural rule against listing at every corpus InjF node
-- whose operands are listable. The reference is 'listedTag' within
-- 'structuralListingBound' and 'directListing' above it; within the bound,
-- 'directListing' is also checked against 'listedTag' wherever it answers.
-- Returns the nodes compared, the nodes above the bound, and the nodes where
-- the two listings were checked against each other.
compareStructuralWithListing :: [CorpusEntry] -> IO (Int, Int, Int)
compareStructuralWithListing entries = do
  counts <- forM entries $ \entry -> do
    let path = cePpl entry
    case rtypedProgram (ceProgram entry) of
      Left _ -> return (0, 0, 0)
      Right rtyped -> do
        let annotated = annotateEnumsProg rtyped
            ds = adts rtyped
            nodes = [ (name, operands, structural', size)
                    | Expr _ (InjF (Named name) params) <- allNodes annotated
                    , Just rule <- [structuralTag ds name]
                    , Just operands <- [mapM tagOf params]
                    , all listable operands
                    , let size = product (mapMaybe enumeratedCount operands)
                    , size <= structuralListingCeiling
                    , Just structural' <- [rule operands] ]
            label name operands = path ++ ": " ++ name ++ " " ++ show operands
        results <- forM nodes $ \(name, operands, s, size) ->
          if size <= structuralListingBound
            then case listedTag ds Nothing name operands of
              Nothing -> return (0, 0, 0)
              Just l -> do
                assertEqual (label name operands) (Just l) s
                case directListing ds name operands of
                  Nothing -> return (1, 0, 0)
                  Just d -> do
                    assertEqual ("direct listing vs listedTag at " ++ label name operands) (Just l) d
                    return (1, 0, 1)
            else case directListing ds name operands of
              -- Listing answers nothing here; as within the bound, not compared.
              Just Nothing -> return (0, 1, 0)
              Just (Just d) -> do
                assertEqual (label name operands) (Just d) s
                return (1, 1, 0)
              Nothing -> assertFailure
                ("no listing within the bound for a non-implicit InjF: " ++ label name operands
                 ++ " lists " ++ show size ++ " tuples; raise structuralListingBound or list it directly")
        return (sum3 results)
  return (sum3 counts)
  where
    sum3 = foldr (\(a, b, c) (x, y, z) -> (a + x, b + y, c + z)) (0, 0, 0)
    tagOf e = case [mv | DiscreteValues mv <- tags (getTypeInfo e)] of
      [mv] -> Just mv
      _ -> Nothing
    listable mv = not (multiValueContainsContinuous mv) && maybe False (<= 5000) (enumeratedCount mv)

-- | The repro of plan-fold-mutual-recursion-blowup, minus the neural read:
-- @main@'s parameter stands in for the enumerated scene.
mutualFoldSrc :: String
mutualFoldSrc = unlines
  [ "data DigitList = DEnd | DCons dig::Int, rest::DigitList"
  , "evenSum ds = case ds of { DEnd -> 0; DCons d r -> 3*d + oddSum r }"
  , "oddSum ds = case ds of { DEnd -> 0; DCons d r -> d + evenSum r }"
  , "main ds = oddSum ds == 0"
  ]

-- | 'valueListToMultiValue' describes a value /set/: enumerating its result
-- must give back each input value exactly once, however deeply the values
-- nest (task structured-accessor-compile-blowup). Before, a tuple split its
-- values into component lists that kept one copy per tuple, and the product
-- enumeration repeated every tuple once per copy -- inference summed the
-- repeats (@p(1) = 2.0@ for a let-bound Bool pair) and the repeats compounded
-- with each level of nesting.
valueSetTests :: TestTree
valueSetTests = testGroup "valueListToMultiValue is a set at every level"
  [ testCase "a Bool pair enumerates its four values once each" $
      roundTrips (sequenceTuple [bools, bools])
  , testCase "a right-nested tuple of four Bools enumerates 16 values, not their duplicated product" $
      roundTrips (sequenceTuple (replicate 4 bools))
  , testCase "duplicate input values collapse" $
      map (length . multiValueToValueList . valueListToMultiValue)
        [[VTuple (VBool True) (VInt 1), VTuple (VBool True) (VInt 1)], [VInt 3, VInt 3, VInt 3]]
        @?= [1, 1]
  , testCase "tuples under Either and ADT fields are de-duplicated too" $ do
      let pairs = sequenceTuple [bools, bools]
      roundTrips (map (VEither . Right) pairs ++ [VEither (Left (VInt 0))])
      roundTrips [VADT "Box" [p, VInt 0] | p <- pairs]
  , testCase "the analysis tags each tuple construction with its true domain" $ do
      let parsed = either (\e -> error ("parse failed: " ++ show e)) id
                     (tryParseProgram "test" "main = (Uniform < 0.5, (Uniform < 0.3, Uniform < 0.2))")
          rtyped = either (\e -> error ("rtype inference failed: " ++ show e)) id
                     (tryAddRTypeInfo parsed)
      assertEqual "domain sizes of the two TCons nodes" [4, 8]
        (sort (map (length . multiValueToValueList) (discretesAt isTCons (annotateEnumsProg rtyped))))
  ]
  where
    bools = [VBool True, VBool False]
    sequenceTuple = foldr1 (\xs ys -> [VTuple x y | x <- xs, y <- ys])
    roundTrips vals = do
      let back = multiValueToValueList (valueListToMultiValue vals)
      assertEqual "enumeration length" (length vals) (length back)
      assertBool ("enumeration misses a value: " ++ show back) (all (`elem` back) vals)
    isTCons (Expr _ (InjF (Named n) _)) = n == "TCons"
    isTCons _ = False

-- Task nogenerate-keeps-neural-sampler: --noGenerate promises no generate
-- code at all, but every neural declaration's <net>_auto group still carried a
-- sampler. With Main.generate gone nothing can reach it, and at vocabulary
-- scale it dominated the emitted file. Under the flag every group, the
-- read-logits helpers included, has no genFun; without it the helper keeps one.
noGenerateNeuralSamplerTests :: TestTree
noGenerateNeuralSamplerTests = testGroup "--noGenerate drops the neural read-logits sampler"
  [ testCase "under --noGenerate no group, _auto helpers included, has a genFun" $ do
      CheckedEnv (IREnv groups _ _) <- compiled defaultCompilerConfig { noGenerate = True }
      let autos = autoGroups groups
      assertBool "expected a camNN_auto and a depthNN_auto group" (sort (map groupName autos) == ["camNN_auto", "depthNN_auto"])
      assertEqual "groups still carrying a genFun" [] [groupName g | g <- groups, isJust (genFun g)]
      assertBool "the helper's probability reader must survive" (all (isJust . probFun) autos)
  , testCase "without --noGenerate the _auto helper keeps its sampler" $ do
      CheckedEnv (IREnv groups _ _) <- compiled defaultCompilerConfig
      assertBool "an _auto group lost its genFun" (all (isJust . genFun) (autoGroups groups))
  ]
  where
    autoGroups = filter (("_auto" `isSuffixOf`) . groupName)
    src = unlines
      [ "neural camNN   :: (Symbol -> Int) of [0, 1, 2]"
      , "neural depthNN :: (Symbol -> Int) of [0, 1, 2]"
      , "main img depth ="
      , "  draw v = camNN img in"
      , "  draw w = depthNN depth in"
      , "  if v == w then right v else left ()"
      ]
    compiled conf = case tryParseProgram "<test>" src of
      Left err -> assertFailure ("Parse failed: " ++ show err)
      Right prog -> either (\e -> assertFailure ("compile refused: " ++ show e)) return (compile conf prog)

-- Task all-functions-flags-empty-main-class: -G -I -P on a main that only
-- calls a neural declaration leaves Main's group with no methods at all (no
-- writeLogits/normal_params either), and the scalar Python backend printed
-- `class Main(Module):` over blank lines -- an IndentationError on import.
-- The emitted module must parse under every one of those programs.
allVariantsOffEmptyClassTests :: TestTree
allVariantsOffEmptyClassTests = testGroup "-G -I -P emits a parseable Python module"
  [ testCase ("parses: " ++ name) $ do
      py <- case either (Left . show) Right (tryParseProgram "<test>" src) >>= compile allOff of
        Left e -> assertFailure ("compile refused: " ++ e) >> return ""
        Right env -> return (unlines (SPLL.CodeGenPyTorch.generateFunctions True env))
      assertBool "Main's class should still be emitted" ("class Main(Module):" `isInfixOf` py)
      (code, _, err) <- readProcessWithExitCode "python3" ["-c", "import ast, sys; ast.parse(sys.stdin.read())"] py
      case code of
        ExitSuccess -> return ()
        ExitFailure _ -> assertFailure ("emitted Python does not parse:\n" ++ err ++ "\n" ++ py)
  | (name, src) <-
      [ ("main calls one neural declaration", "neural n :: (Symbol -> Int) of [0, 1, 2]\nmain s = n s\n")
      , ("main draws from two neural declarations", unlines
          [ "neural camNN   :: (Symbol -> Int) of [0, 1, 2]"
          , "neural depthNN :: (Symbol -> Int) of [0, 1, 2]"
          , "main img depth ="
          , "  draw v = camNN img in"
          , "  draw w = depthNN depth in"
          , "  if v == w then right v else left ()" ])
      , ("non-neural main keeps its other methods", "main = Normal\n")
      ]
  ]
  where
    allOff = defaultCompilerConfig { noGenerate = True, noIntegrate = True, noProbability = True }

-- | Value-domain analysis at vocabulary scale (task
-- agreement-compile-time-quadratic-in-domain). Tagging @a == b@ over two
-- V-value operands used to evaluate all V^2 operand pairs, and every
-- de-duplication of a V-value domain was a V^2 'nub'; V = 10^4 did not compile
-- in 6 GB. The analysis now stops once the result type's whole domain has
-- turned up, and 'nubValues' de-duplicates in O(V log V).
domainScaleTests :: TestTree
domainScaleTests = testGroup "value-domain analysis scales linearly in the operand domains"
  [ testCase "a == b over two 5000-value operands is tagged {True, False}, promptly" $ do
      -- 25M pair evaluations before the fix (tens of seconds, GBs resident);
      -- a handful after. The limit leaves two orders of magnitude of slack.
      result <- timeout (10 * 1000000) (evaluate (forceTags (boolInjFTags (agreement 5000))))
      case result of
        Nothing -> assertFailure "tagging a == b over 5000-value operands took over 10 s"
        Just tgs -> tgs @?= [MultiDiscretes [VBool True, VBool False]]
  , testCase "an unbounded result type still enumerates every distinct value, in first-occurrence order" $ do
      let prog = parseRTyped "neural f :: (Symbol -> Int) of [0, 1, 2]\nneural g :: (Symbol -> Int) of [0, 10]\nmain x y =\n  draw a = f x in\n  draw b = g y in\n  a + b\n"
      [mv | e <- allNodes (annotateEnumsProg prog), isInjF e, rType (getTypeInfo e) == TInt
          , DiscreteValues mv <- tags (getTypeInfo e)]
        @?= [MultiDiscretes (map VInt [0, 10, 1, 11, 2, 12])]
  , testCase "nubValues agrees with nub, NaN and markers included" $
      -- Compared by 'show': a list holding NaN is not '==' to itself.
      forM_ nubCases $ \vs -> show (nubValues vs) @?= show (nub vs)
  , testProperty "nubValues agrees with nub on first-order values" $ \xs ->
      let vs = [ if b then VTuple (VInt i) (VEither (Left (VBool c))) else VADT "K" [VInt (i `mod` 3)]
               | (i, b, c) <- (xs :: [(Int, Bool, Bool)]) ] :: [Value]
      in nubValues vs === nub vs
  ]
  where
    agreement v = parseRTyped $ unlines
      [ "neural lmA :: (Symbol -> Int) of [" ++ intercalate ", " (map show [0 .. v - 1 :: Int]) ++ "]"
      , "neural lmB :: (Symbol -> Int) of [" ++ intercalate ", " (map show [0 .. v - 1 :: Int]) ++ "]"
      , "main x y ="
      , "  draw a = lmA x in"
      , "  draw b = lmB y in"
      , "  if a == b then right a else left ()" ]
    parseRTyped src =
      let parsed = either (\e -> error ("parse failed: " ++ show e)) id (tryParseProgram "test" src)
      in either (\e -> error ("rtype inference failed: " ++ show e)) id (tryAddRTypeInfo parsed)
    boolInjFTags prog =
      [mv | e <- allNodes (annotateEnumsProg prog), isInjF e, rType (getTypeInfo e) == TBool
          , DiscreteValues mv <- tags (getTypeInfo e)]
    forceTags tgs = length (show tgs) `seq` tgs
    isInjF (Expr _ (InjF _ _)) = True
    isInjF _ = False
    nan = 0 / 0 :: Double
    nubCases =
      [ [VInt 3, VInt 1, VInt 3, VInt 2, VInt 1]
      , [VFloat nan, VFloat 1, VFloat nan, VFloat 1]
      , [VFloat 0, VFloat (-0)]
      , [VAny, VInt 0, VAny, VUnit, VUnit]
      , [VList AnyList, VList EmptyList, VList AnyList, VList (ListCont (VInt 1) EmptyList), VList (ListCont (VInt 1) EmptyList)]
      , [VTuple (VFloat nan) (VInt 0), VTuple (VInt 0) (VInt 0), VTuple (VInt 0) (VInt 0)]
      , [VADT "A" [VSymbol "s"], VADT "A" [VSymbol "t"], VADT "A" [VSymbol "s"], VADT "B" []]
      ] :: [[Value]]

internalsTests :: Corpus -> IO TestTree
internalsTests corpus = do
  untagged <- untaggedShortCircuitTests corpus
  structuralSweep <- structuralPropagationTests corpus
  return (internalsGroup untagged structuralSweep)

-- | Every whole-corpus loop is a registered sweep (CorpusSweep): no test
-- module outside CorpusSweep calls a corpus loader. TestCaseParser defines
-- 'listCorpusPplFiles' and resolves single programs by name with it, so it is
-- exempt.
sweepBypassTests :: TestTree
sweepBypassTests = testCase "no corpus loader is called outside CorpusSweep" $ do
  let dirs = ["test", "test-corpus"]
  files <- concat <$> forM dirs (\d -> map (d </>) . filter ((== ".hs") . takeExtension) <$> listDirectory d)
  offenders <- fmap concat $ forM [ f | f <- files, f `notElem` ["test" </> "CorpusSweep.hs", "test" </> "TestCaseParser.hs"] ] $ \f -> do
    src <- readFile f
    return [ f ++ ":" ++ show i ++ ": " ++ name
           | (i, l) <- zip [1 :: Int ..] (lines src)
           , let code = codePart l
           , name <- sweepLoaderNames, name `elem` identifiers code ]
  assertBool ("corpus loaders called outside CorpusSweep; build the loop as a sweep there:\n" ++ unlines offenders)
             (null offenders)
  where
    codePart l = go l
      where go ('-' : '-' : _) = ""
            go (c : cs) = c : go cs
            go [] = ""
    identifiers l = case dropWhile (not . identChar) l of
      "" -> []
      rest -> let (w, more) = span identChar rest in w : identifiers more
    identChar c = isAlphaNum c || c == '_' || c == '\''

-- | The group, given its corpus sweeps.
internalsGroup :: TestTree -> TestTree -> TestTree
internalsGroup untaggedShortCircuit structuralPropagation = testGroup "Internals"
  [ testProperties "properties" $(allProperties)
  , testGroup "tensor builtins" tensorBuiltinTests
  , shapedNeuralInputTests
  , tensorGaussianHeadTests
  , scalarDiffusionSamplerTest
  , categoricalIndexTests
  , gatherPassTests
  , conformsToListElementTests
  , leafTablePassTests
  , untaggedShortCircuit
  , annotationSpellingTests
  , structuralPropagation
  , splitByStringTests
  , partialDestructorTests
  , fdeclNamespaceTests
  , classConstraintTests
  , forwardChainingCertTests
  , witnessedBindingTests
  , engineApplicabilityTests
  , sweepBypassTests
  , anyRefusalTests
  , testGroup "writeLogits"
      [ test_writeLogitsTupleGaussianParams
      , test_writeLogitsDiscreteSumsToOne
      , test_writeLogitsGaussianSigmaPositive
      , test_writeLogitsUsesStandaloneRegistration
      , test_writeLogitsMainAutoDerivedBool
      , test_writeLogitsMainIntViaRegistry
      , test_writeLogitsMainNotRepresentable
      , test_writeLogitsMainAndReadLogitsShareType
      , test_writeLogitsAuxEither
      , test_writeLogitsRoundtripNoop
      , test_writeLogitsBoolExactProbs
      , test_nnHoistedOutOfEnumSum
      , test_nnHoistedOutOfNestedEnumSum
      , test_splitReadFieldLeafTabulated
      , test_tabulatedLeafBackendIndependent
      , test_repeatedNeuralReadShared
      , test_networkShareScoping
      , test_neuralReadArgStaysUnderGuard
      , test_agreementFusesToElementwiseProduct
      , test_agreementPointQueryIndexes
      , test_agreementScalarPythonLowersTensorOps
      , test_nestedEnumerationHonoursBudget
      , test_sharedLatentFactorizesPerSlot
      , test_drawOfDeterministicIfBindsForward
      , test_drawProductReadFactorizesPerField
      , test_productReadSplitConditions
      , test_sharedFieldAcrossListIRNotExponential
      , test_sharedFieldAcrossListBudgetZeroIRSize
      ]
  , test_missingMainFunction
  , test_farTailEitherDensityNotZeroed
  , test_tinyConditionArmKeepsItsMass
  , test_tinyConditionArmScaledOnEveryBackend
  , test_underflowedTailKeepsDimension
  , test_structurallyImpossibleSampleIsFlagged
  , test_observeRenormalizesViaJustAny
  , test_uniformOffSupportIsImpossible
  , test_impossibleResultHasDimZero
  , test_injFImageIsImpossible
  , test_letBoundEitherDestructureUsesSample
  , test_setWitnessMergesComplementaryTupleFields
  , autoNeuralDerivationTests
  , enumContinuousRefusalTests
  , letBinderTagTests
  , recursionUnrollTagTests
  , valueSetTests
  , domainScaleTests
  , noGenerateNeuralSamplerTests
  , allVariantsOffEmptyClassTests
  , test_planEnumThreadedTopKAndBC
  , test_branchCountingDoesNotMultiplyIR
  , test_gaussianChainIRNotExponential
  , test_drawChainCompileTimePolynomial
  , test_totalReadsCompileTimePolynomial
  , test_openTailBesideOtherFieldAnswers
  , test_caseFieldBesideConstructorTestAnswers
  , test_shortGaussianTrajectoryVariantsCompact
  , test_nestedEqualityChainAnyArmConstant
  , test_setWitnessNestedDrawIfLinear
  , test_deepAccessorOverMixtureLinear
  , test_ifConditionProbabilityBoundOnce
  , test_foldConstProjectionsOffSharedTuple
  , test_wideConstructorPruneGuardLinear
  , test_witnessFoldOpenBodyShared
  , test_recursiveListMissedCSE
  , test_recursiveListBranchPruning
  , test_recursiveListBranchPruningContinuous
  , test_mixtureNegativeLogNormalScaleCompiles
  , test_nanConstantCompiles
  , test_wideTupleCompilesFast
  , test_wideProductSceneAccessorCompilesFast
  , test_wideProductSceneBatchedCompilesFast
  , test_wideProductSceneTopKQueryPolynomial
  , test_helperApplicationsCompileLinear
  , test_markovBranchRandomRateCompilePolynomial
  , test_recordSharedFieldGroupsCodeSizePolynomial
  , test_gridConstraintNetEliminated
  , test_listOfFieldReadsCompileFlat
  , test_neuralIntReadDomainCompileLinear
  , test_perValueVetoIndexedRead
  , test_perValueVetoGuardPairTwoTerms
  , test_enumeratedSumLowestDimWins
  , test_noisyProductOfReadsPerCell
  , test_planEnumBoolCtorPolynomial
  , test_planFlatSumOverProductPolynomial
  , test_setWitnessNoisyIfChainPolynomial
  , test_productSceneDiscreteCountPolynomial
  , test_sceneCountConditionalEditPolynomial
  , test_sceneSaturatingCountEditPolynomial
  , test_sceneCountComposedHelperEditPolynomial
  , test_drawnListPatternPolynomial
  , test_sceneProductDomainCodeSizeLinear
  , test_objectMeasureTableReadByGather
  , test_countFoldFieldTestedInTwoBranchesPolynomial
  , test_planSceneFloatPassthroughPolynomial
  , test_planEnumAccumulatorFoldPolynomial
  , test_planEnumSubtractionAccumulatorFoldPolynomial
  , test_planFoldDisjunctionPolynomial
  , planOverCouplingRefusalTests
  , planFactorExternalsTests
  , test_tstBackendsHeader
  , test_tstDimIsInt
  , test_tstExpectFailureHeader
  , optimizerPurityTests
  , stochasticCallTests
  , constantTestFoldingTests
  , batchedRefusalUnitTests
  , decomposabilityGateTests
  , materializationGuardTests
  , materializationTests
  , setWitnessIntBoundaryTests
  , tupleCdfCorrelatedRefusedTests
  , semiringMapTests
  , conditionPairTopKTests
  , enumeratedReadTopKTests
  , ifArmTopKTests
  , prunedEnumTermTopKTests
  , semiringSatisfiabilityTests
  , materializationVerdictTests
  , planEnumStructuralADTTests
  , planEnumStructuralPartialTests
  , sumTypeShowcaseTests
  , test_headHashDistinguishesConTagsAndAccessors
  , test_irConstructDestructInterpreterDispatch
  , test_neuralOracleInterpretation
  , test_hasTailDescentRecognisesNewShape
  , test_valueDependentRecursionSplits
  , test_batchedPureCallees
  , reservedNameTests
  ]

-- | Tests heavy enough (multiple full compiles of a depth-3/depth-10+ plan
-- enumeration program) to noticeably slow day-to-day `stack test`, and
-- unlikely to catch regressions outside plan-guided-lazy-enumeration work.
-- Opt in with NEST_SLOW_TESTS=1 (see Spec.hs's Slow group).
--
-- 'test_planEnumM4Polynomial' (depth 30), 'test_planEnumFusedJointStatePolynomial'
-- (depth-6 fused automaton) and 'test_planEnumStructuralGrouped' (depth-5
-- structural inversion) moved here from the fast 'internalsTests' group: each
-- pins asymptotic IR-size behaviour of an already-shipped milestone rather than
-- day-to-day compiler surface, and together they cost ~70s of the ~114s a plain
-- `stack test` used to take. 'test_planEnumBoolCtorPolynomial' stays in the fast
-- group -- its depth pair (8/12) was deliberately chosen to fail in about a
-- minute rather than OOM (see its own comment), and it is cheap (well under 1s).
slowInternalsTests :: TestTree
slowInternalsTests = testGroup "Internals (slow)"
    [ test_planEnumRecTopKAndBC
    , test_planEnumM4Polynomial
    , test_planEnumFusedJointStatePolynomial
    , test_planEnumStructuralGrouped
    , test_planHelperOnFoldResultMatchesDense
    , test_planSharedFoldValueMatchesDense
    ]

-- ===========================================================================
-- Tensor builtins: the general-rank interpreter semantics (ir-tensor-values)
-- ===========================================================================

-- The compiler only ever builds rank-1 tensors today (an enumeration is one
-- axis), and every backend emits rank 1 only. The interpreter, as the reference
-- semantics, implements the general rank -- so these are what keep that code
-- live and pin the layout convention the rest of the compiler is written
-- against. Without them the stride arithmetic would be unreachable code.

-- | Evaluate a closed IR expression with no neural networks or globals.
evalClosedIR :: IRExpr -> Either String IRValue
evalClosedIR = generateDet noNeurals (mustCheck (IREnv [] [] [])) []

-- | Sample a closed IR expression with no neural networks or globals.
sampleClosedIR :: IRExpr -> IRValue
sampleClosedIR e = evalRand (generateRand noNeurals (mustCheck (IREnv [] [] [])) [] e) (mkStdGen 0)

-- ===========================================================================
-- Inverse-CDF categorical index (neural-categorical-sampler-nests-v-deep)
-- ===========================================================================

-- | The interpreter is the reference semantics for 'BCategoricalIndex', which
-- the three runtimes ('pythonLib', 'pythonLibBatched', 'juliaLib') each
-- reimplement. These pin the contract stated on the constructor at the exact
-- CDF boundaries, where an off-by-one (@<@ against @<=@) or a wrong offset
-- would show, rather than statistically.
--
-- The fixture's weights sit at slots 1..4 of a six-slot vector whose outer
-- slots are large, so reading the wrong window changes every answer. Its
-- unnormalised weights are [1, 0, 3, 4], total 8, so the CDF steps are at
-- u = 1/8, 1/8 (the empty slot), 4/8 and 1 -- all exact in binary.
categoricalIndexTests :: TestTree
categoricalIndexTests = testGroup "categorical index (neural-categorical-sampler-nests-v-deep)"
  [ testCase "the draw lands on the slot whose CDF step first exceeds u times the total" $
      forM_ [ (0.0, 0), (0.124, 0)          -- inside slot 0's [0, 1/8)
            , (0.125, 2)                     -- the step itself belongs to the next non-empty slot
            , (0.49, 2), (0.5, 3), (0.99, 3) ] $ \(u, k) ->
        assertEqual ("u = " ++ show u) (Right (VInt k)) (idx u (weightList weights))
  , testCase "a zero-weight slot is never drawn, even at its own CDF step" $
      forM_ [0.0, 0.05, 0.125, 0.3, 0.6, 0.999] $ \u ->
        assertBool ("u = " ++ show u ++ " drew the empty slot")
                   (idx u (weightList weights) /= Right (VInt 1))
  , testCase "u at the very top of the CDF clamps to the last slot" $
      idx 1.0 (weightList weights) @?= Right (VInt 3)
  , testCase "all-zero weights fall to the last slot, as the if-chain lottery did" $
      idx 0.3 (weightList [0, 0, 0, 0, 0, 0]) @?= Right (VInt 3)
  , testCase "a rank-1 tensor of weights reads the same window as a list" $
      forM_ [0.0, 0.2, 0.5, 0.9] $ \u ->
        idx u (IRBuiltin (BTensor [EFixed 6]) (map (IRConst . VFloat) weights)) @?= idx u (weightList weights)
  ]
  where
    weights = [100, 1, 0, 3, 4, 100] :: [Double]
    weightList ws = IRConst (VList (foldr (ListCont . VFloat) EmptyList ws))
    idx :: Double -> IRExpr -> Either String IRValue
    idx u w = evalClosedIR (IRBuiltin (BCategoricalIndex 1 4) [IRConst (VFloat u), w])

-- ===========================================================================
-- One-hot point read as one gather (batched-mask-variant-neural-read-nests-v-deep)
-- ===========================================================================

-- | 'SPLL.IRGatherPass': a sum of @if k == x then raw[k + c] else 0.0@ over a
-- contiguous key range becomes one range-guarded indexed read, and nothing
-- else changes. The interpreter checks the rewrite is exact on keys inside,
-- at the edges of and outside the range.
-- | Task batched-enumeration-rereads-neural-leaf-per-world: under --batched a
-- neural leaf decode that a nested enumeration loop reads at its own variable
-- is computed once per domain value ahead of the outer loop, not once per
-- world. The corpus pair neuralLeafTableAscending checks the values.
leafTablePassTests :: TestTree
leafTablePassTests = testGroup "neural leaf decode tabulated out of enumeration loops (batched-enumeration-rereads-neural-leaf-per-world)"
  [ testCase "only the outermost draw is decoded inside a loop; y and z read a table" $
      case tryParseProgram "" ascSrc of
        Left err -> assertFailure (show err)
        Right p -> case compile defaultCompilerConfig{batched = True} p >>= generateFunctionsBatched True of
          Left err -> assertFailure err
          Right ls -> do
            let code = unlines (dropWhile (not . ("class Main" `isPrefixOf`)) ls)
                args = decodeArgs code
            assertBool ("no table in Main:\n" ++ code) ("l_leaftbl_" `isInfixOf` code)
            assertBool ("a decode still runs at an inner loop variable: " ++ show args)
              (not (null args) && all (\a -> a == "x" || "l_leafv_" `isPrefixOf` a) args)
  , testCase "a single loop's decode at its own variable is left alone" $
      let body = IRBuiltin (BReduce ROpAdd 0)
                   [IRBuiltin BMap [IRLambda "x" (decode "x"), dom]]
      in leafTablePassExpr decoders body @?= body
  , testCase "a nested decode reading a raw output bound inside the outer loop is left alone" $
      let body = IRBuiltin BMap [IRLambda "x" (IRLetIn "raw" (IRVar "x")
                   (IRBuiltin BMap [IRLambda "y" (decode "y"), dom])), dom]
      in leafTablePassExpr decoders body @?= body
  , testCase "a nested decode becomes a table bound around the outer loop" $
      let body = IRBuiltin BMap [IRLambda "x" (IRBuiltin BMap [IRLambda "y" (decode "y"), dom]), dom]
      in leafTablePassExpr decoders body @?=
           IRLetIn "l_leaftbl_0" (IRBuiltin BMap [IRLambda "l_leafv_1" (decode "l_leafv_1"), dom])
             (IRBuiltin BMap [IRLambda "x" (IRBuiltin BMap [IRLambda "y"
               (IRBuiltin (BIndex 0) [IRVar "l_leaftbl_0", IROp OpSub (IRVar "y") (IRConst (VInt 1))]), dom]), dom])
  ]
  where
    ascSrc = unlines
      [ "neural readDigit :: (Symbol -> Int) of [1, 2, 3]"
      , "main a b c = draw x = readDigit(a) in draw y = readDigit(b) in draw z = readDigit(c) in"
      , "  if x < y then (if y < z then True else False) else False" ]
    decoders = Set.singleton "readDigit_auto_prob"
    decode v = IRDestruct AcFst (IRApply (IRApply (IRVar "readDigit_auto_prob") (IRVar "raw")) (IRVar v))
    dom = IRBuiltin (BTensor [EFixed 3]) (map (IRConst . VInt) [1, 2, 3])
    -- The second argument of every emitted decode call.
    decodeArgs s = case breakOn "readDigit_auto.forward(" s of
      Nothing -> []
      Just rest -> let afterComma = drop 2 (dropWhile (/= ',') rest)
                   in takeWhile (\c -> isAlphaNum c || c == '_') afterComma : decodeArgs afterComma
    breakOn pat str
      | null str = Nothing
      | pat `isPrefixOf` str = Just (drop (length pat) str)
      | otherwise = breakOn pat (tail str)

gatherPassTests :: TestTree
gatherPassTests = testGroup "one-hot read as a gather (batched-mask-variant-neural-read-nests-v-deep)"
  [ testCase "a contiguous one-hot sum at a slot offset becomes one guarded read" $
      gatherPassExpr (chain [(k, k - 3) | k <- [3 .. 6]]) @?=
        IRIf (IROp OpAnd (IROp OpLessThan (IRConst (VInt 2)) x) (IROp OpLessThan x (IRConst (VInt 7))))
             (IRBuiltin BListIndex [raw, IROp OpPlus x (IRConst (VInt (-3)))])
             (IRConst (VFloat 0.0))
  , testCase "the rewrite agrees with the sum on keys inside, at the edge of and outside the range" $
      forM_ [-1, 0, 2, 3, 4, 6, 7, 100] $ \s ->
        let at e = evalClosedIR (IRLetIn "x" (IRConst (VInt s)) (IRLetIn "raw" rawList e))
            orig = chain [(k, k - 3) | k <- [3 .. 6]]
        in assertEqual ("x = " ++ show s) (at orig) (at (gatherPassExpr orig))
  , testCase "terms in any order and any + tree shape still match" $
      assertBool "not rewritten" (isGather (gatherPassExpr
        (IROp OpPlus (IROp OpPlus (term 2 2) (term 0 0)) (IROp OpPlus (term 1 1) (term 3 3)))))
  , testCase "non-contiguous keys, mixed offsets, two tensors or a non-zero default are left alone" $
      forM_ [ chain [(0, 0), (1, 1), (3, 3)]
            , chain [(0, 0), (1, 2), (2, 2)]
            , IROp OpPlus (term 0 0) (IRIf (IROp OpEq (IRConst (VInt 1)) x)
                                          (IRBuiltin BListIndex [IRVar "other", IRConst (VInt 1)]) (IRConst (VFloat 0.0)))
            , IROp OpPlus (term 0 0) (IRIf (IROp OpEq (IRConst (VInt 1)) x)
                                          (IRBuiltin BListIndex [raw, IRConst (VInt 1)]) (IRConst (VFloat 1.0)))
            ] $ \e -> gatherPassExpr e @?= e
  , testCase "the pin's (_, ANY) variant reads its network once, without a per-value chain" $
      case tryParseProgram "" pinSrc of
        Left err -> assertFailure (show err)
        Right p -> case compile defaultCompilerConfig{batched = True} p >>= generateFunctionsBatched True of
          Left err -> assertFailure err
          Right ls -> do
            let m01 = takeWhile (not . ("class Main__m11" `isPrefixOf`)) (dropWhile (not . ("class Main__m01" `isPrefixOf`)) ls)
            assertBool "Main__m01 missing" (not (null m01))
            -- The read is the plan engine's own indexed read since task
            -- per-value-neural-equality-unrolled-sum ('PLeafEq'), which the
            -- optimizer inlines the network call into; one call either way.
            assertBool "no nn_gather in Main__m01"
              (any (\l -> any (`isInfixOf` l) ["nn_gather(l_0_nn_raw, l_1_obs_slot)", "nn_gather(lmA(ctxA), l_1_obs_slot)"]) m01)
            let calls str
                  | null str = 0 :: Int
                  | "lmA(ctxA)" `isPrefixOf` str = 1 + calls (drop 9 str)
                  | otherwise = calls (tail str)
            assertEqual "network calls in Main__m01" 1 (sum (map calls m01))
            assertBool ("Main__m01 still reads constant slots:\n" ++ unlines m01) (not (any ("[..., " `isInfixOf`) m01))
  ]
  where
    x = IRVar "x"
    raw = IRVar "raw"
    rawList = IRConst (VList (foldr (ListCont . VFloat) EmptyList [0.1, 0.2, 0.3, 0.4]))
    term k j = IRIf (IROp OpEq (IRConst (VInt k)) x) (IRBuiltin BListIndex [raw, IRConst (VInt j)]) (IRConst (VFloat 0.0))
    chain kjs = foldr1 (IROp OpPlus) [term k j | (k, j) <- kjs]
    isGather (IRIf _ (IRBuiltin BListIndex [_, IRVar "x"]) _) = True
    isGather _ = False
    dom = "[" ++ intercalate ", " (map show [0 .. 249 :: Int]) ++ "]"
    pinSrc = unlines
      [ "neural lmA :: (Symbol -> Int) of " ++ dom
      , "neural lmB :: (Symbol -> Int) of " ++ dom
      , "main ctxA ctxB =", "  draw a = lmA ctxA in", "  draw b = lmB ctxB in", "  (a, a == b)" ]

-- ===========================================================================
-- Partial destructors out of their domain (fuzz-structured-type-bugs, item 1)
-- ===========================================================================

-- The surface has no such destructor on a list: @head@ and @tail@ are
-- @Maybe@-valued, and a @case@ reads behind its test. The internal
-- @headPartial (tailPartial [x])@ is well-typed, so nothing upstream rejects it. At run time the sampling interpreter answers it
-- with a 'VError' value; it used to kill the process with a Haskell 'error'.
-- An ill-*shaped* operand (head of a float) is a different thing, a compiler
-- inconsistency, and must keep failing loudly rather than pass for a program's
-- own run-time failure.
partialDestructorTests :: TestTree
partialDestructorTests = testGroup "partial destructors out of their domain"
  [ testCase "sampling the partial head of an empty list yields a VError, not an exception" $ do
      let p = makeMain (lheadPartial (ltailPartial (cons uniform nul)))
      env <- either (assertFailure . ("compile failed: " ++) . show) return (compile defaultCompilerConfig p)
      r <- try (evaluate (forceSampleOf p env))
      case r of
        Left (ErrorCall msg) -> assertFailure ("sampling threw: " ++ msg)
        Right v -> v @?= VError "head of an empty list"
  , testCase "each partial destructor raises on its missing case" $ do
      sampleClosedIR (IRDestruct AcHead emptyL) @?= VError "head of an empty list"
      sampleClosedIR (IRDestruct AcTail emptyL) @?= VError "tail of an empty list"
      -- A theta tree too small for the program is an argument outside its domain.
      let tree = IRConst (VThetaTree (ThetaTree [0.5] [ThetaTree [] []]))
      sampleClosedIR (IRDestruct (AcTheta 0) tree) @?= VFloat 0.5
      sampleClosedIR (IRDestruct (AcTheta 1) tree) @?= VError "the theta tree is too small: it has no theta @ 1, only 1"
      sampleClosedIR (IRDestruct (AcTheta 0) (IRDestruct (AcSubtree 0) tree)) @?= VError "the theta tree is too small: it has no theta @ 0, only 0"
      sampleClosedIR (IRDestruct (AcSubtree 3) tree) @?= VError "the theta tree is too small: it has no subtree @ 3, only 1"
      sampleClosedIR (IRDestruct AcFromLeft (IRConstruct TgRight [one])) @?= VError "fromLeft of a Right"
      sampleClosedIR (IRDestruct AcFromRight (IRConstruct TgLeft [one])) @?= VError "fromRight of a Left"
  , testCase "the failure propagates through an enclosing expression" $
      sampleClosedIR (IROp OpPlus one (IRDestruct AcHead emptyL)) @?= VError "head of an empty list"
  , testCase "evaluation is strict: a failing tuple component fails the program even under fst" $
      -- As the emitted backends do: the tuple is built before it is projected.
      sampleClosedIR (IRDestruct AcFst (IRConstruct TgTuple [one, IRDestruct AcHead emptyL]))
        @?= VError "head of an empty list"
  , testCase "the deterministic interpreter reports the same failure as a Left" $
      evalClosedIR (IRDestruct AcHead emptyL) @?= Left "head of an empty list"
  , testCase "an ill-shaped operand still throws in the sampling interpreter" $ do
      r <- try (evaluate (sampleClosedIR (IRDestruct AcHead one)))
      case r of
        Left (ErrorCall msg) -> assertBool msg ("head must be called on a list" `isInfixOf` msg)
        Right v -> assertFailure ("expected an exception, got " ++ show v)
  ]
  where
    emptyL = IRConst (VList EmptyList)
    one = IRConst (VFloat 1.0)
    forceSampleOf p env = let v = evalRand (runGenC p env []) (mkStdGen 0) in length (show v) `seq` v

-- | An InjF declaration's own variables and the global functions its body
-- calls live in disjoint namespaces (task
-- adt-field-name-collides-with-fdecl-var). The ADT-derived declarations call
-- the user's accessor/constructor functions through 'IRVar' under the user's
-- spelling, and used to name their sample variable @"a"@/@"b"@: a field called
-- @a@ or @b@ was renamed along with the sample, and the compiled program
-- applied the sample to itself.
fdeclNamespaceTests :: TestTree
fdeclNamespaceTests = testGroup "FDecl namespaces (adt-field-name-collides-with-fdecl-var)"
  [ testCase "every InjF declaration's locals are template-local names" $ do
      decls <- allDecls
      assertEqual "declarations with a local outside the template namespace" []
        [ (n, v) | (n, d) <- decls, v <- locals d, not (PF.isTemplateLocal v) ]
  , testCase "instantiation renames every local and leaves every global reference alone" $ do
      decls <- allDecls
      let freshen v = return ("fresh_" ++ v)
      forM_ [ (n, fp) | (n, fp) <- PF.globalFEnv collidingAdts' ] $ \(n, PF.FPair fwd invs) -> do
        let PF.FPair fwd' invs' = runIdentity (PF.instantiate freshen collidingAdts' n)
        forM_ (zip (fwd : invs) (fwd' : invs')) $ \(d, d') -> do
          assertEqual ("global references of an instance of " ++ n) (globalRefs d) (globalRefs d')
          assertEqual ("template-local names left in an instance of " ++ n) []
            (filter PF.isTemplateLocal (locals d' ++ Set.toList (declVars d')))
      assertBool "the colliding ADT contributes declarations" (any ((== "a") . fst) decls)
  , testCase "renameDecl refuses to rename a name outside the template namespace" $ do
      decls <- allDecls
      d <- maybe (assertFailure "no accessor declaration for field a") return (lookup "a" decls)
      r <- try (evaluate (length (show (PF.renameDecl "a" "x" d))))
      case r of
        Left (ErrorCall msg) -> assertBool msg ("not an FDecl-local name" `isInfixOf` msg)
        Right _ -> assertFailure "renaming the global accessor name was accepted"
  , testCase "a constructor with fields a and b answers like its p/q twin" $ do
      let src ab = unlines [ "data Shape = Dot v::Float | Pair " ++ fst ab ++ "::Float, " ++ snd ab ++ "::Float"
                           , "main = if Uniform < 0.3 then Dot Uniform else Pair Uniform Uniform" ]
          pair = VADT "Pair" [VFloat 0.5, VFloat 0.25]
      agree (src ("a", "b")) (src ("p", "q")) [] [pair, VADT "Pair" [VAny, VFloat 0.25], VADT "Dot" [VFloat 0.5]]
  , testCase "compile-time enumeration through accessors a and b matches the p/q twin" $ do
      -- 'propagateValues' let-binds the accessor's own input variable, which
      -- captured the accessor too: the enumerated domain was lost and
      -- probability compilation found no inference rule for the sum.
      let src (x, y) = unlines [ "data P = P " ++ x ++ "::Int, " ++ y ++ "::Int"
                               , "neural readP :: (Symbol -> P) of {P [0, 1] [2, 3]}"
                               , "main s = " ++ y ++ " (readP s) + " ++ x ++ " (readP s)" ]
      agree (src ("a", "b")) (src ("p", "q")) [VTuple (VInt 0) (VInt 3)] (map VInt [2, 3, 4, 5])
  , testCase "sampling a neural ADT through a field named a never errors" $ do
      p <- parseOrFail $ unlines
        [ "data Pair = Pair a::Bool, sndB::Bool | NoPair"
        , "neural readPair :: (Symbol -> Pair)"
        , "main sym = draw w = readPair sym in case w of { Pair x _ -> x; NoPair -> False }" ]
      env <- either (assertFailure . ("compile failed: " ++) . show) return (compile defaultCompilerConfig p)
      forM_ [0 .. 49 :: Int] $ \seed -> do
        r <- try (evaluate (let v = evalRand (runGenC p env [VTuple (VInt 0) (VInt 3)]) (mkStdGen seed) in length (show v) `seq` v))
        case r of
          Left (ErrorCall msg) -> assertFailure ("seed " ++ show seed ++ ": sampling threw: " ++ msg)
          Right (VBool _) -> return ()
          Right v -> assertFailure ("seed " ++ show seed ++ ": expected a Bool, got " ++ show v)
  ]
  where
    collidingSrc = unlines
      [ "data Shape = Dot v::Float | Pair a::Float, b::Float"
      , "data Odd = Odd f_a::Float, c::Float, f::Float"
      , "main = Pair 1.0 2.0" ]
    collidingAdts' = either (error . show) adts (tryParseProgram "<test>" collidingSrc)
    allDecls = return [ (n, d) | (n, PF.FPair fwd invs) <- PF.globalFEnv collidingAdts', d <- fwd : invs ]
    locals d = PF.inputVars d ++ PF.outputVars d
    -- Every name a declaration mentions through 'IRVar', in body, applicability
    -- and derivatives.
    declVars d = Set.fromList (concatMap irVarNames (PF.body d : PF.applicability d : map snd (PF.derivatives d)))
    -- The names that are not the declaration's own: a local's @^-1@/@^-1'@
    -- forms belong to it too.
    globalRefs d = Set.filter (\v -> v `notElem` [ l ++ sfx | l <- locals d, sfx <- ["", "^-1", "^-1'"] ]) (declVars d)
    irVarNames e = [ v | IRVar v <- [e] ] ++ concatMap irVarNames (getIRSubExprs e)
    agree srcAB srcPQ params queries = do
      pAB <- parseOrFail srcAB
      pPQ <- parseOrFail srcPQ
      envAB <- either (assertFailure . ("a/b compile failed: " ++) . show) return (compile defaultCompilerConfig pAB)
      envPQ <- either (assertFailure . ("p/q compile failed: " ++) . show) return (compile defaultCompilerConfig pPQ)
      forM_ queries $ \q -> do
        r <- try (evaluate (let v = runProbC pAB envAB params q in length (show v) `seq` v))
        case r of
          Left (ErrorCall msg) -> assertFailure ("a/b program threw at " ++ show q ++ ": " ++ msg)
          Right v -> assertEqual ("p" ++ show q) (runProbC pPQ envPQ params q) v

vfs :: [Double] -> [IRValue]
vfs = map VFloat

-- | A rank-2 tensor is flat and row-major, outermost axis first: shape [2,3]
-- over 1..6 means row 0 is [1,2,3]. Reducing axis 0 adds down the columns,
-- reducing axis 1 adds along the rows -- and the two disagree, which is the
-- point of pinning it.
test_tensorRank2Reduce :: TestTree
test_tensorRank2Reduce = testCase "tensorRank2Reduce" $ do
  let t = IRBuiltin (BTensor [EFixed 2, EFixed 3]) (map (IRConst . VFloat) [1,2,3,4,5,6])
  evalClosedIR (IRBuiltin (BReduce ROpAdd 0) [t])
    @?= Right (VTensor [EFixed 3] (vfs [5, 7, 9]))
  evalClosedIR (IRBuiltin (BReduce ROpAdd 1) [t])
    @?= Right (VTensor [EFixed 2] (vfs [6, 15]))

-- | Reducing the last remaining axis yields a scalar, not a rank-0 tensor:
-- rank 0 is not an inhabited shape (design tensors-in-core-language §2.3).
test_tensorReduceToScalar :: TestTree
test_tensorReduceToScalar = testCase "tensorReduceToScalar" $ do
  let t = IRBuiltin (BTensor [EFixed 3]) (map (IRConst . VFloat) [1,2,3])
  evalClosedIR (IRBuiltin (BReduce ROpAdd 0) [t]) @?= Right (VFloat 6)
  let t2 = IRBuiltin (BTensor [EFixed 2, EFixed 2]) (map (IRConst . VFloat) [1,2,3,4])
  evalClosedIR (IRBuiltin (BReduce ROpAdd 0) [IRBuiltin (BReduce ROpAdd 1) [t2]])
    @?= Right (VFloat 10)

-- | Indexing drops the indexed axis, and which axis it drops matters.
test_tensorRank2Index :: TestTree
test_tensorRank2Index = testCase "tensorRank2Index" $ do
  let t = IRBuiltin (BTensor [EFixed 2, EFixed 3]) (map (IRConst . VFloat) [1,2,3,4,5,6])
  -- row 1
  evalClosedIR (IRBuiltin (BIndex 0) [t, IRConst (VInt 1)])
    @?= Right (VTensor [EFixed 3] (vfs [4, 5, 6]))
  -- column 2
  evalClosedIR (IRBuiltin (BIndex 1) [t, IRConst (VInt 2)])
    @?= Right (VTensor [EFixed 2] (vfs [3, 6]))
  -- a rank-1 index is a scalar
  let t1 = IRBuiltin (BTensor [EFixed 3]) (map (IRConst . VFloat) [7,8,9])
  evalClosedIR (IRBuiltin (BIndex 0) [t1, IRConst (VInt 2)]) @?= Right (VFloat 9)

-- | A map preserves shape and touches every element, at any rank.
test_tensorMapPreservesShape :: TestTree
test_tensorMapPreservesShape = testCase "tensorMapPreservesShape" $ do
  let t = IRBuiltin (BTensor [EFixed 2, EFixed 2]) (map (IRConst . VFloat) [1,2,3,4])
      doubled = IRBuiltin BMap
        [IRLambda "x" (IROp OpMult (IRVar "x") (IRConst (VFloat 2))), t]
  evalClosedIR doubled @?= Right (VTensor [EFixed 2, EFixed 2] (vfs [2, 4, 6, 8]))

-- | log-sum-exp reduces with the right identity, and absorbs the log-space
-- zero (-inf) rather than producing a NaN through exp(-inf - -inf).
test_tensorLogSumExpZero :: TestTree
test_tensorLogSumExpZero = testCase "tensorLogSumExpZero" $ do
  let t = IRBuiltin (BTensor [EFixed 2])
            [IRConst (VFloat (-1/0)), IRConst (VFloat (-1/0))]
  evalClosedIR (IRBuiltin (BReduce ROpLogSumExp 0) [t]) @?= Right (VFloat (-1/0))
  let t2 = IRBuiltin (BTensor [EFixed 2]) [IRConst (VFloat (-1/0)), IRConst (VFloat 0)]
  evalClosedIR (IRBuiltin (BReduce ROpLogSumExp 0) [t2]) @?= Right (VFloat 0)

-- | An empty axis reduces to the operator's identity rather than failing.
test_tensorEmptyReduce :: TestTree
test_tensorEmptyReduce = testCase "tensorEmptyReduce" $ do
  let t = IRBuiltin (BTensor [EFixed 0]) []
  evalClosedIR (IRBuiltin (BReduce ROpAdd 0) [t]) @?= Right (VFloat 0)
  evalClosedIR (IRBuiltin (BReduce ROpLogSumExp 0) [t]) @?= Right (VFloat (-1/0))

tensorBuiltinTests :: [TestTree]
tensorBuiltinTests =
  [ test_tensorRank2Reduce
  , test_tensorReduceToScalar
  , test_tensorRank2Index
  , test_tensorMapPreservesShape
  , test_tensorLogSumExpZero
  , test_tensorEmptyReduce
  ]

-- | Task recursive-list-prob-missed-cse, second half: a BRANCHING recursive
-- list (two alternative symbols, each continuing the recursion) used to cost
-- 2x per list element, because the field-constructor product evaluated every
-- field regardless of whether an earlier field had already ruled the whole
-- construction out.
--
-- Mechanism, and why it is NOT the first half of that task: each arm of the
-- 'A : rec' / 'B : rec' mixture compiles to a two-field product (head
-- indicator, tail recursion). For a query word, the head indicator is false in
-- all but one arm -- but the tail recursion in the ruled-out arm was computed
-- anyway and only then multiplied into a product already known to be
-- impossible. Both recursive calls are genuinely distinct and each is emitted
-- exactly once, so this is a missed BRANCH PRUNING, not the duplicate
-- evaluation of one call that the task's first half fixed; CSE and the
-- sharing in 'anySafeShared' are both irrelevant to it. Two calls per level
-- compounds to 2^n in list length.
--
-- Measured on this exact program before the fix: exactly 2.0x per element
-- (length 12 0.15s, 13 0.31s, 14 0.63s), so a length-48 query would take on
-- the order of 10^7 seconds. Afterwards it is linear -- length 48 in ~2ms,
-- length 128 in ~6ms -- so the generous budget below fails promptly and
-- unambiguously on a regression rather than merely being slow.
--
-- The probability is checked relatively, not absolutely: 0.5^97 is far below
-- any absolute tolerance worth writing, so an absolute comparison would pass
-- against almost any wrong answer, including zero.
--
-- 'noIntegrate' is set because generating a CDF for this program hits a
-- separate, pre-existing gap unrelated to this task (a list-typed
-- 'compareValueExpr' reached with rType 'NullList'); the task document notes
-- the same '--noIntegrate' requirement for its own repro.
test_recursiveListBranchPruning :: TestTree
test_recursiveListBranchPruning = testCase "recursiveListBranchPruning" $
  branchingListAnswers 48
    [ "data Sym = A | B"
    , "rec = if Uniform < 0.5 then [] else (if Uniform < 0.5 then A : rec else B : rec)"
    , "main = rec" ]
    [ (VADT "A" [], 0) ]

-- The same for symbols that carry a continuous payload (task
-- impossible-branch-dimension-semantics). Their recursion was left unpruned
-- while an impossible product still reported the sum of its factors' dims: the
-- tail has a dim, which only the recursion itself could tell. The word mixes
-- both symbols, so each arm is the ruled-out one somewhere.
test_recursiveListBranchPruningContinuous :: TestTree
test_recursiveListBranchPruningContinuous = testCase "recursiveListBranchPruningContinuous" $
  branchingListAnswers 48
    [ "data Sym = A x::Float | B y::Float"
    , "rec = if Uniform < 0.5 then [] else (if Uniform < 0.5 then A Uniform : rec else B Uniform : rec)"
    , "main = rec" ]
    [ (VADT "A" [VFloat 0.25], 1), (VADT "B" [VFloat 0.75], 1) ]

-- | @p@ of the @n@-element word cycling through the given symbols (each with
-- the dim it adds) under a program that stops with probability 0.5 and picks
-- each symbol with probability 0.5, within a budget only a pruned recursion
-- meets.
branchingListAnswers :: Int -> [String] -> [(IRValue, Int)] -> IO ()
branchingListAnswers n src symbols = do
  prog <- case tryParseProgram "branchingListAnswers" (unlines src) of
    Left err -> assertFailure ("parse error: " ++ show err)
    Right p  -> return p
  let compiled = either (\e -> error ("compile error: " ++ show e)) id
                   (compile defaultCompilerConfig{noIntegrate=True} prog)
      element = take n (cycle symbols)
      -- p(one specific word of length n) = p(continue)^n * p(this symbol)^n * p(stop)
      expected = 0.5 ^^ (2 * n + 1) :: Double
  result <- timeout (10 * 1000000) (evaluate (probDimOfBP
              (runProbC prog compiled [] (VList (foldr (ListCont . fst) EmptyList element)))))
  case result of
    Nothing -> assertFailure
      ("probability query on a " ++ show n ++ "-element branching recursive-list \
       \sample did not finish within 10s -- this is the missed branch-pruning \
       \blowup (2x per element) task recursive-list-prob-missed-cse fixed; a \
       \pruning implementation answers this in single-digit milliseconds")
    Just (p, d) -> do
      assertBool ("probability " ++ show p ++ " does not match the expected " ++ show expected)
        (abs (p - expected) <= 1e-9 * abs expected)
      assertEqual "dim" (sum (map snd element)) d
  where
    probDimOfBP (Left e)  = error ("prob query error: " ++ show e)
    probDimOfBP (Right v) = let (p, d) = probDimOf v in p `seq` d `seq` (p, d)

-- ---------------------------------------------------------------------------
-- Reserved-name registry (design reserved-name-registry)

-- | One name per entry of 'SPLL.ReservedNames': an exact name, a member of
-- each reserved prefix, numbered prefix and suffix. Adding an entry to the
-- registry means adding a representative here.
reservedExamples :: [String]
reservedExamples =
  [ "sample", "acc_prob", "TOP_K_CUTOFF", "top_k_cutoff", "ACC_PROB_INIT"
  , "l_tmp", "cse_0", "_r0", "ast12", "p_d0", "p_ob3", "p_eta1"
  , "x_gen", "x_prob", "x_integ", "x_writeLogits", "x_normal", "x_prob_deriv"
  , "fromLeftPartial", "fromRightPartial", "headPartial", "tailPartial"
  ]

-- | Names that share a stem with a reserved one and must stay legal: the
-- checks are exact names, prefixes and suffixes, not substrings.
nearMissExamples :: [String]
nearMissExamples =
  [ "samples", "resample", "gen", "x_generic", "prob_x", "ast", "astro"
  , "p_data", "lx", "cse", "x_auto", "word_count", "id_map" ]

reservedNameTests :: TestTree
reservedNameTests = testGroup "reserved names"
  [ testGroup "the parser refuses every reserved name, naming the reason"
      [ testCase (pos ++ " " ++ name) $ refused name (mk name)
      | name <- reservedExamples
      , (pos, mk) <- positions ]
  , testCase "a name sharing a stem with a reserved one is accepted" $
      forM_ nearMissExamples $ \name ->
        forM_ positions $ \(pos, mk) ->
          case tryParseProgram "<test>" (mk name) of
            Left e -> assertFailure (pos ++ " " ++ name ++ " was refused: " ++ show e)
            Right prog -> assertEqual (pos ++ " " ++ name ++ " fails validation")
                                      (Right ()) (validateProgram prog)
  , testCase "the validator refuses a reserved binder in an AST built without the parser" $ do
      let prog = Program [("main", letIn "sample" uniform (var "sample"))] [] [] [] []
      case validateProgram prog of
        Left e -> assertBool ("unexpected refusal: " ++ e) ("'sample' uses a reserved name" `isInfixOf` e)
        Right () -> assertFailure "a binder named 'sample' passed validation"
  , testCase "the parser's own desugaring binders pass validation" $ do
      -- `(h, t)` binds p_d<n>, observe with a non-literal predicate binds
      -- p_ob<n>: the AST-level check must not refuse what the parser built.
      let src = unlines [ "isPos v = v > 0.0"
                        , "main = draw (h, t) = (1.0, 2.0) in observe (h + Normal) isPos" ]
      prog <- either (\e -> assertFailure (show e)) return (tryParseProgram "<test>" src)
      assertEqual "validation" (Right ()) (validateProgram prog)
      -- Probability mode cannot invert through a named predicate (see
      -- SPLL.Parser.pObserve), so only the generate variant is compiled.
      let conf = defaultCompilerConfig { noProbability = True, noIntegrate = True }
      assertBool "the program does not compile" (either (const False) (const True) (compile conf prog))
  , testCase "a definition landing on a neural declaration's read-logits group is refused" $
      collides "n_auto" (unlines [ "neural n :: (Symbol -> Int) of [0,1,2]", "n_auto s = 7", "main s = n s" ])
  , testCase "a definition landing on another definition's semiring group is refused" $ do
      collides "f_map" (unlines [ "f x = x + 1.0", "f_map = 2.0", "main = f f_map" ])
      collides "f_count" (unlines [ "f x = x + 1.0", "f_count = 2.0", "main = f f_count" ])
  , testCase "a definition sharing a neural declaration's name is refused, naming it" $
      case tryParseProgram "<test>" (unlines [ "neural n :: (Symbol -> Int) of [0,1,2]", "n s = 7", "main s = n s" ]) of
        Left e -> assertBool ("refused without naming the clash: " ++ show e)
                             ("'n' (a neural declaration and a definition)" `isInfixOf` show e)
        Right _ -> assertFailure "a definition and a neural declaration named 'n' were both accepted"
  , testCase "the distribution primitives are keywords" $
      assertBool "a distribution primitive is not a parser keyword"
                 (all (`elem` languageKeywords) distributionPrimitiveNames)
  , testCase "no escaped target name begins or ends with an underscore" $
      -- pyMangle/juliaMangle escape a reserved name followed by any run of
      -- underscores; their injectivity argument needs the images (`x_`, `x__`,
      -- ...) to be outside the reserved set, and a leading underscore is
      -- already refused in SPLL source, so such an entry would be dead or
      -- wrong.
      forM_ (pythonReservedIdentifiers ++ juliaReservedIdentifiers) $ \n ->
        assertBool (show n ++ " begins or ends with an underscore")
                   (not (null n) && head n /= '_' && last n /= '_')
  , testCase "every surface-reserved name but the parser's binders is reserved in the AST too" $
      forM_ reservedExamples $ \name ->
        assertEqual name (isJust (reservedIdentifierReason name) && not ("p_" `isPrefixOf` name))
                         (isJust (internalNameReason name))
  ]
  where
    positions =
      [ ("parameter",  \n -> unlines [ "f " ++ n ++ " = " ++ n ++ " + 1.0", "main = f 2.0" ])
      , ("definition", \n -> unlines [ n ++ " = 1.0", "main = " ++ n ++ " + 1.0" ])
      , ("draw",       \n -> unlines [ "main = draw " ++ n ++ " = Uniform in " ++ n ])
      , ("field",      \n -> unlines [ "data R = Mk " ++ n ++ "::Float", "main = Mk 1.0" ])
      ]
    refused name src = case tryParseProgram "<test>" src of
      Left e -> assertBool ("refused for another reason: " ++ show e)
                           (("reserved identifier '" ++ name ++ "'") `isInfixOf` show e)
      Right _ -> assertFailure ("'" ++ name ++ "' was accepted")
    collides name src = case tryParseProgram "<test>" src of
      Left e -> assertFailure ("parse failed: " ++ show e)
      Right prog -> case validateProgram prog of
        Left e -> assertBool ("refused for another reason: " ++ e)
                             (("the definition '" ++ name ++ "' collides") `isInfixOf` e)
        Right () -> assertFailure ("'" ++ name ++ "' passed validation")

-- | Task tensor-type-shaped-neural-inputs: the flat packing order of a neural
-- input (element-major, tuple fields left to right, tensor elements row-major),
-- as the forward declaration prints it and as the mock packs and reads it, and
-- the query-type guard's shape check.
shapedNeuralInputTests :: TestTree
shapedNeuralInputTests = testGroup "shaped neural inputs"
  [ testCase "a (Float, Float) input is laid out fst then snd" $ do
      inputSlots (Tuple TFloat TFloat) @?=
        [ InputSlot 0 1 TFloat Nothing "fst", InputSlot 1 1 TFloat Nothing "snd" ]
      let layout = inputLayoutString (Tuple TFloat TFloat)
      assertBool ("expected slot 0 to be fst in:\n" ++ layout) (any (\l -> "0 " `isPrefixOf` l && "fst" `isInfixOf` l) (lines layout))
      assertBool ("expected slot 1 to be snd in:\n" ++ layout) (any (\l -> "1 " `isPrefixOf` l && "snd" `isInfixOf` l) (lines layout))
  , testCase "a (Float, Float) input round-trips its printed layout through the mock" $ do
      -- the mock packs logits in layout order and reads them back in it: slot 0
      -- of the layout is the network's mu, slot 1 its sigma
      let ty = Tuple TFloat TFloat
          packed = mockInputFor ty [2.0, 0.5]
      packed @?= VTuple (VFloat 2.0) (VFloat 0.5)
      flattenMockInput ty packed @?= [2.0, 0.5]
      shapedMockLogits ty 2 (VTuple (VFloat 2.0) (VFloat 0.5)) @?= [2.0, 0.5]
  , testCase "a tensor is one row-major block, nested in a tuple by position" $ do
      let ty = Tuple (TTensor [EFixed 2, EFixed 3] TFloat) TFloat
      inputWidth ty @?= 7
      inputSlots ty @?=
        [ InputSlot 0 6 TFloat (Just [EFixed 2, EFixed 3]) "fst", InputSlot 6 1 TFloat Nothing "snd" ]
      let layout = inputLayoutString ty
      assertBool ("expected the 0..5 tensor row in:\n" ++ layout) (any ("0..5" `isPrefixOf`) (lines layout))
      flattenMockInput ty (mockInputFor ty [1, 2, 3, 4, 5, 6, 7]) @?= [1, 2, 3, 4, 5, 6, 7]
  , testCase "the shaped mock truncates a wide input and pads a narrow one with 1.0" $ do
      shapedMockLogits (TTensor [EFixed 4] TFloat) 2 (VTensor [EFixed 4] (map VFloat [9, 8, 7, 6])) @?= [9, 8]
      shapedMockLogits TFloat 2 (VFloat 3.0) @?= [3.0, 1.0]
  , testCase "a Symbol input prints as an opaque handle" $
      assertBool "" ("opaque handle" `isInfixOf` inputLayoutString TSymbol)
  , testCase "the query-type guard checks a tensor's shape and elements" $ do
      let conforms ty v = evalClosedIR (IRConformsTo ty (IRConst v))
          t3 = ITTensor [EFixed 3] ITFloat
      conforms t3 (VTensor [EFixed 3] (map VFloat [1, 2, 3])) @?= Right (VBool True)
      conforms t3 (VTensor [EFixed 2] (map VFloat [1, 2])) @?= Right (VBool False)
      conforms t3 (VTensor [EFixed 3] (map VInt [1, 2, 3])) @?= Right (VBool False)
      conforms (ITTensor [EFixed 3, EFixed 1] ITFloat) (VTensor [EFixed 3] (map VFloat [1, 2, 3])) @?= Right (VBool False)
      conforms t3 (VFloat 1) @?= Right (VBool False)
  ]

-- | Design diffusion-models-wishlist, M2: the toy 1-D diffusion's ancestral
-- sampler draws the trajectories whose density neural/diffusionToy1D pins.
-- The shaped-input mock makes mu (x, t) N(x, t), so the increments
-- x0, x1 - x0, x2 - x1 are independent N(0, 1), N(0, 2), N(0, 1). The corpus
-- sampling sweep does not reach this program (it is neural, of dimension 3).
scalarDiffusionSamplerTest :: TestTree
scalarDiffusionSamplerTest = testCase "the toy 1-D diffusion samples the trajectory its density describes" $ do
  src <- readFile "test/cases/neural/diffusionToy1D.ppl"
  prog <- either (\e -> assertFailure ("parse failed: " ++ show e)) return (tryParseProgram "<diffusionToy1D>" src)
  gen <- either (\e -> assertFailure ("generate refused: " ++ show e)) return
           (runGen defaultCompilerConfig prog [] :: Either CompilerError (Rand StdGen IRValue))
  let n = 4000 :: Int
      draws = evalRand (replicateM n gen) (mkStdGen 7)
      asStates v = case v of
        VList (ListCont (VFloat a) (ListCont (VFloat b) (ListCont (VFloat c) EmptyList))) -> Just (a, b, c)
        _ -> Nothing
  states <- case mapM asStates draws of
    Just ss -> return ss
    Nothing -> assertFailure ("a draw is not a three-state trajectory: " ++ show (take 3 draws))
  let mean xs = sum xs / fromIntegral (length xs)
      variance xs = let m = mean xs in mean [(x - m) ^ (2 :: Int) | x <- xs]
      corr xs ys = let mx = mean xs; my = mean ys
                   in mean (zipWith (\x y -> (x - mx) * (y - my)) xs ys) / sqrt (variance xs * variance ys)
      d0 = [a | (a, _, _) <- states]
      d1 = [b - a | (a, b, _) <- states]
      d2 = [c - b | (_, b, c) <- states]
      checkInc name xs sd = do
        assertBool (name ++ " mean " ++ show (mean xs)) (abs (mean xs) < 4 * sd / sqrt (fromIntegral n))
        assertBool (name ++ " variance " ++ show (variance xs) ++ ", expected " ++ show (sd * sd))
          (abs (variance xs / (sd * sd) - 1) < 0.1)
  checkInc "x0" d0 1
  checkInc "x1 - x0" d1 2
  checkInc "x2 - x1" d2 1
  assertBool ("x1 - x0 correlates with x0: " ++ show (corr d0 d1)) (abs (corr d0 d1) < 0.08)
  assertBool ("x2 - x1 correlates with x1: " ++ show (corr [b | (_, b, _) <- states] d2)) (abs (corr [b | (_, b, _) <- states] d2) < 0.08)

-- | Task tensor-gaussian-heads-rd-diffusion: a tensor-valued Gaussian head's
-- plan, its element-major layout, the plan-aware mock, and the reader's emitted
-- size, which must not grow with the tensor's.
tensorGaussianHeadTests :: TestTree
tensorGaussianHeadTests = testGroup "tensor Gaussian heads"
  [ testCase "a Tensor[n] Float plans as n Gaussian elements, 2n logits" $ do
      let plan = makePartitionPlan [] (TTensor [EFixed 3] TFloat) Nothing
      plan @?= TensorPlan [EFixed 3] Continuous
      SPLL.AutoNeural.getSize plan @?= 6
  , testCase "a tensor's layout is element-major, the layout of its tuple spelling" $ do
      -- D6: [mu_1, sigma_1, mu_2, sigma_2]; the tuple twin is laid out the same
      let layout = planLayoutString (makePartitionPlan [] (TTensor [EFixed 2] TFloat) Nothing)
      assertBool ("expected the element-major row in:\n" ++ layout)
        ("mu at 0 + 2k, sigma (> 0) at 1 + 2k" `isInfixOf` layout)
      SPLL.AutoNeural.getSize (makePartitionPlan [] (Tuple TFloat TFloat) Nothing) @?= 4
  , testCase "the plan-aware mock reads mu off input slot k, sigma 1/sqrt(2 pi), pads with 0" $ do
      let s = 1 / sqrt (2 * pi)
          plan = makePartitionPlan [] (TTensor [EFixed 2] TFloat) Nothing
      planAwareMockLogits (Tuple (TTensor [EFixed 2] TFloat) TFloat) plan
        (VTuple (VTensor [EFixed 2] [VFloat 3, VFloat 4]) (VFloat 9)) @?= [3, s, 4, s]
      planAwareMockLogits TFloat plan (VFloat 0.5) @?= [0.5, s, 0, s]
  , testCase "the emitted reader is O(1) in the tensor's size" $ do
      -- d = 4 and d = 64 differ only in the digits of the extent: the reader is
      -- one map over the element axis, not d inlined Gaussians
      let src d = unlines
            [ "neural mu :: ((Tensor[" ++ show d ++ "] Float, Float) -> Tensor[" ++ show d ++ "] Float)"
            , "neural prior :: (Float -> Tensor[" ++ show d ++ "] Float)"
            , "step t x = if t < 0.5 then [x] else x : step (t - 1.0) (mu (x, t))"
            , "main = step 100.0 (prior 0.0)" ]
          size d = case tryParseProgram "<test>" (src (d :: Int)) of
            Left err -> assertFailure ("parse failed: " ++ show err) >> return 0
            Right prog -> case compile defaultCompilerConfig prog of
              Left err -> assertFailure ("compile failed: " ++ show err) >> return 0
              Right env -> return (length (unlines (SPLL.CodeGenPyTorch.generateFunctions True env)))
      s4 <- size 4
      s64 <- size 64
      assertBool ("emitted Python grew from " ++ show s4 ++ " to " ++ show s64 ++ " bytes")
        (s4 > 0 && abs (s64 - s4) < 200)
  ]

-- | Task irfuzz-conforms-to-non-conforming-list-coverage: 'IRConformsTo' answers
-- False on a list holding a non-conforming element. The IR checker rejects such
-- a literal, so the IRFuzz rows cannot reach it; this calls the interpreter's
-- check on a hand-built value.
conformsToListElementTests :: TestTree
conformsToListElementTests = testGroup "IRConformsTo list elements"
  [ testCase "a well-typed list conforms" $
      assertBool "expected True" (valueConformsTo (ITList (ITADT "Rt")) (VList (ListCont (VADT "Ra" [VFloat 1.0]) (ListCont (VADT "Ra" [VFloat 2.0]) EmptyList)) :: IRValue))
  , testCase "a list mixing an ADT value and an Int does not conform" $
      assertBool "expected False" (not (valueConformsTo (ITList (ITADT "Rt")) (VList (ListCont (VADT "Ra" [VFloat 1.0]) (ListCont (VInt 0) EmptyList)) :: IRValue)))
  , testCase "a non-conforming first element does not conform" $
      assertBool "expected False" (not (valueConformsTo (ITList ITFloat) (VList (ListCont (VInt 0) EmptyList) :: IRValue)))
  ]


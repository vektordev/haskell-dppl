-- | The test harness's own catch sites: an allocation cap or a timeout must
-- end the capped action, never read as an answer, a crash or an agreement
-- (task cap-and-timeout-exceptions-swallowed-in-test-harness; principle
-- tests-fail-loudly). Each case uses a cap or a timeout far too small for
-- what runs under it.
module TestHarnessCaps (harnessCapTests) where

import Control.Concurrent (threadDelay)
import Data.List (isInfixOf)
import qualified Data.Map as Map
import System.IO.Unsafe (unsafePerformIO)
import System.Timeout (timeout)
import Test.QuickCheck (chatty, maxSuccess, output, quickCheckWithResult, stdArgs)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, assertBool, assertFailure, (@?=))

import BackendAgreement (AgreementCase(..), Query(..), prepareBatchedCase)
import CorpusSweep (CorpusEntry(..))
import End2EndTesting (interpreterMeasured)
import SPLL.CompilerConfig (defaultCompilerConfig)
import SPLL.IRTypeCheck (CheckedIR)
import SPLL.Lang.Types
import SPLL.Parser (tryParseProgram)
import SPLL.Prelude (compile)
import SPLL.StageDiff (StageDiffOpts(..), defaultStageDiffOpts, stageDiff)
import SPLL.TestKit.Answer (Answer(..))
import SPLL.TestKit.Runner (forcedSource)
import TestCaseParser (Backend(..), parseTestCasesFromString)
import TestCompileCost (EvalConfig(..), newEvalRun, evalMeasuredFigures)
import TestRewrites (ofToggleResults, stageReportWithin)

harnessCapTests :: TestTree
harnessCapTests = testGroup "HarnessCaps"
  [ testCase "of-toggle: two compiles that hit the cap are not identical" $ do
      results <- ofToggleResults 1000000 (60 * 1000000) neuralProgram
      assertBool "the program has toggles" (not (null results))
      assertBool ("a capped compile compared as identical: " ++ show results) (Right Nothing `notElem` results)
  , testCase "of-toggle: uncapped toggles compare as identical" $ do
      results <- ofToggleResults 8000000000 (60 * 1000000) neuralProgram
      results @?= map (const (Right Nothing)) results
  , testCase "batched arm: a timeout during the compile ends the case" $ do
      r <- timeout shortMicros (prepareBatchedCase [] (agreementCase (blocked "program") okEnv []))
      assertEnded (fmap (either id (const "a prepared case")) r)
  , testCase "batched arm: a timeout during a float32-rounded answer ends the case" $ do
      -- Only the rounded point's interpreter answer reads 'acEnv'.
      r <- timeout (20 * shortMicros)
             (prepareBatchedCase [] (agreementCase uniform (blocked "env") [(QProb (VFloat 0.1), Answered 1.0 1 False)]))
      assertEnded (fmap (either id (const "a prepared case")) r)
  , testCase "stage diff: a timeout ends the diff" $ do
      r <- timeout shortMicros (stageDiff (defaultStageDiffOpts defaultCompilerConfig) { sdQueries = [(blocked "query", [])] } uniform uniform)
      assertEnded (fmap (const "a report") r)
  , testCase "stage report: a hit cap is named, not reported as a stage's crash" $ do
      r <- stageReportWithin 1000000 (60 * 1000000) neuralProgram neuralProgram []
      case r of
        Left why -> assertBool why ("allocation cap" `isInfixOf` why)
        Right _ -> assertFailure "the cap was caught inside the diff, which returned a report"
  , testCase "backend harness: a timeout during codegen ends the case" $ do
      r <- timeout shortMicros (forcedSource (return [blocked "codegen"]))
      assertEnded (fmap (either id (const "a source")) r)
  , testCase "interpreter sweep: a row that passes records its query allocation" $ do
      (_, figures) <- measure "p(0.5) = (1.0, 1.0)"
      figures @?= [("harnessCaps", EvalO2)]
  , testCase "interpreter sweep: a failed row records no query allocation" $ do
      (out, figures) <- measure "p(True) = (1.0, 1.0)"
      assertBool out ("harnessCaps" `isInfixOf` out)
      figures @?= []
  ]
  where
    shortMicros = 100000
    assertEnded = maybe (return ()) (assertFailure . ("the timeout was swallowed, giving: " ++))
    -- One interpreter-sweep check of a program with one row: what QuickCheck
    -- printed, and which query allocations were recorded.
    measure row = do
      run <- newEvalRun Map.empty
      cases <- case parseTestCasesFromString "harnessCaps.tst" (row ++ "\n") of
        Right (_, _, _, cs) -> return cs
        Left e -> assertFailure (show e)
      let e = CorpusEntry "harnessCaps" "harnessCaps.ppl" "harnessCaps.tst" uniform [Interpreter] False Nothing False Nothing cases
      r <- quickCheckWithResult stdArgs { chatty = False, maxSuccess = 1 }
             (interpreterMeasured run EvalO2 e (compile defaultCompilerConfig uniform) cases)
      figures <- evalMeasuredFigures run
      return (output r, Map.keys figures)

-- | A value that is not there within any of these tests' timeouts: forcing it
-- blocks for 3 s and then raises. The label keeps each use its own thunk, as
-- the tests run in parallel.
blocked :: String -> a
blocked label = unsafePerformIO (threadDelay (3 * 1000 * 1000) >> error ("TestHarnessCaps: blocked " ++ label))
{-# NOINLINE blocked #-}

uniform, neuralProgram :: Program
uniform = parsed "main = Uniform"
neuralProgram = parsed "neural readBit :: (Symbol -> Bool)\nmain x = readBit x"

parsed :: String -> Program
parsed = either (error . ("TestHarnessCaps: " ++) . show) id . tryParseProgram "caps.ppl"

-- | A compared case of these parts, with no networks.
agreementCase :: Program -> CheckedIR -> [(Query, Answer)] -> AgreementCase
agreementCase p e qs = AgreementCase { acProgram = p, acEnv = e, acBackendArgs = [], acNets = [], acQueries = qs }

okEnv :: CheckedIR
okEnv = either (error . ("TestHarnessCaps: " ++)) id (compile defaultCompilerConfig uniform)

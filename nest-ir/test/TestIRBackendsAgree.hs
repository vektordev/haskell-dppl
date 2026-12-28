{-# LANGUAGE PatternSynonyms #-}
-- | The IR fuzz generator's backend agreement property, in the IR's own
-- suite: drawn IR runs on the interpreter, then on Python, Julia and the
-- batched backend, and every backend must answer what the interpreter
-- answers. Slow tier (@NEST_SLOW_TESTS=1@), as it was in the frontend's
-- @Slow.Fuzz@ group, under the same budgets ('SPLL.TestKit.FuzzBudget').
-- Moved from @test/TestFuzz.hs@ in the umbrella pass of design
-- ir-self-contained-test-suite.
module TestIRBackendsAgree (slowIRBackendsAgreeTests) where

import Data.Either (rights)
import Data.List (nub)
import Data.Maybe (isJust)
import System.Environment (lookupEnv)
import Test.QuickCheck
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.QuickCheck (testProperty)

import SPLL.IRTypeCheck (checkedEnv)
import SPLL.TestKit.Census (irEnvConstructs, inferenceBodies)
import SPLL.TestKit.FuzzBudget (fuzzCases, withinBudgetScaled, cachedTorchPython)
import SPLL.TestKit.IRFuzz (IRCase(..), InterpOutcome(..), genIRCase, shrinkIRCase, irCaseWellTyped, renderIRCase,
               interpretIRCase, refusalKey, knownRefusal, knownDisagreement, renderIRDisagreement, IRDisagreement(..),
               runIRCasesPython, runIRCasesJulia, checkedIRConstructs,
               BatchedIRCase(..), prepareBatchedIRCase, runIRCasesBatched)
import SPLL.TestKit.Runner (findJulia, noJulia, noTorch)

-- | The @Slow@ group: empty unless @NEST_SLOW_TESTS@ is set, as in the
-- frontend's suite. The test keeps its old name, so
-- @--ta '-p /prop_Fuzz_IRBackendsAgree/'@ still selects it.
slowIRBackendsAgreeTests :: IO TestTree
slowIRBackendsAgreeTests = do
  runSlow <- lookupEnv "NEST_SLOW_TESTS"
  return $ testGroup "Slow" $ case runSlow of
    Nothing -> []
    Just _ -> [testGroup "Fuzz" [testProperty "prop_Fuzz_IRBackendsAgree" prop_Fuzz_IRBackendsAgree]]

-- | The IR fuzz generator's agreement property (docs-repo design
-- @ir-fuzz-generator@, M1): batches of drawn deterministic-value 'IREnv's
-- ('IRFuzz.genIRCase'), each run through the interpreter and then through
-- one Python and one Julia process. A disagreement fails unless its family is
-- filed ('IRFuzz.knownDisagreements'); an interpreter refusal is tabulated by
-- reason and fails unless that reason is filed ('IRFuzz.knownRefusals').
--
-- Budget (the design's review decision (4)): about the SPLL-level agreement
-- property's 28-66 s; a batch takes ~3 s (M3, with helpers and builtins). @NEST_IRFUZZ_EXPLORE=<file>@
-- appends every unfiled disagreement and every refusal to the file and passes
-- regardless, for surveying a new production's findings in bulk (pair it with
-- @NEST_FUZZ_SCALE@).
irFuzzBatchSize, irFuzzBatches :: Int
irFuzzBatchSize = 60
irFuzzBatches = 20

prop_Fuzz_IRBackendsAgree :: Property
prop_Fuzz_IRBackendsAgree = withMaxSuccess (fuzzCases irFuzzBatches) $
  forAllShrink (vectorOf irFuzzBatchSize genIRCase) shrinkIRBatch $ \batch -> ioProperty $
    withinBudgetScaled "prop_Fuzz_IRBackendsAgree" 20 $
      case [ (c, e) | c <- batch, Left e <- [irCaseWellTyped c] ] of
        ((c, e) : _) -> return (counterexample ("the generator drew an ill-typed case: " ++ e ++ "\n" ++ renderIRCase c) False)
        [] -> do
          prepared <- mapM (\c -> (,) c <$> mapM (\a -> (,) a <$> interpretIRCase c a) (icArgs c)) batch
          (pyL, pyD) <- runIRCasesPython prepared
          julia <- findJulia
          -- No julia is a failure unless NEST_SKIP_JULIA=1 skips the arm.
          (noJuliaFailure, (jlL, jlD)) <- case julia of
            Just j -> (,) Nothing <$> runIRCasesJulia j prepared
            Nothing -> do
              why <- noJulia "prop_Fuzz_IRBackendsAgree julia arm"
              return (why, ([], []))
          -- The batched arm (M4): PResult bodies through the select pass and
          -- the batched backend, all in one torch process. No torch is a
          -- failure unless NEST_SKIP_TORCH=1 skips it, as for every other
          -- torch-dependent check.
          batchedPrep <- mapM prepareBatchedIRCase batch
          let bcases = rights batchedPrep
          torch <- cachedTorchPython
          (batchedArm, noTorchFailure, (bL, bD)) <- case torch of
            Just py -> (,,) "ran" Nothing <$> (if null bcases then return ([], []) else runIRCasesBatched py bcases)
            Nothing -> do
              why <- noTorch "prop_Fuzz_IRBackendsAgree batched arm"
              return (maybe "skipped (NEST_SKIP_TORCH=1)" (const "no torch python") why, why, ([], []))
          let refusals = [ refusalKey r | (_, qs) <- prepared, (_, InterpRefusal r) <- qs ]
              unknown = nub [ r | r <- refusals, not (isJust (knownRefusal r)) ]
          classified <- mapM (\d -> (,) d <$> knownDisagreement d) (pyD ++ jlD ++ bD)
          let knownD = [ idBackend d ++ ": " ++ t | (d, Just t) <- classified ]
              newD = [ d | (d, Nothing) <- classified ]
          explore <- lookupEnv "NEST_IRFUZZ_EXPLORE"
          case explore of
            Just path -> appendFile path (concatMap (\d -> "=====\n" ++ renderIRDisagreement d) newD
                                          ++ concat [ "=====REFUSAL " ++ r ++ "\n" ++ renderIRCase c | (c, qs) <- prepared, (_, InterpRefusal r) <- qs
                                                    , not (isJust (knownRefusal (refusalKey r))) ])
            Nothing -> return ()
          return
            $ tabulate "julia arm" [maybe (maybe "skipped (NEST_SKIP_JULIA=1)" (const "no julia") noJuliaFailure) (const "ran") julia]
            $ tabulate "interpreter refusal (reason)" refusals
            $ tabulate "known disagreement family (query; not a failure)" knownD
            $ tabulate "python query" pyL
            $ tabulate "julia query" jlL
            $ tabulate "batched arm" [batchedArm]
            $ tabulate "batched eligibility of a case" [ either id (const "compared") r | r <- batchedPrep ]
            $ tabulate "batched point" bL
            $ tabulate "IR construct in a batched-compared body" (concat [ irEnvConstructs inferenceBodies (checkedEnv (bicEnv b)) | b <- bcases ])
            $ maybe id (\msg -> const (counterexample msg False)) noTorchFailure
            $ maybe id (\msg -> const (counterexample msg False)) noJuliaFailure
            $ tabulate "IR construct in a drawn body" (concatMap checkedIRConstructs batch)
            $ counterexample (show (length newD) ++ " disagreement(s), " ++ show (length unknown)
                              ++ " unfiled interpreter refusal reason(s) " ++ show unknown
                              ++ " over " ++ show (length batch) ++ " cases; first:\n"
                              ++ concatMap renderIRDisagreement (take 2 newD))
            $ (isJust explore || (null newD && null unknown))

-- | Cut a failing batch to each case alone, then shrink the singleton
-- structurally ('shrinkIRCase'), as 'shrinkAgreementBatch' does.
shrinkIRBatch :: [IRCase] -> [[IRCase]]
shrinkIRBatch [c] = map (: []) (shrinkIRCase c)
shrinkIRBatch cs = map (: []) cs


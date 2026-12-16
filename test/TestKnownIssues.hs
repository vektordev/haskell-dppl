{-# LANGUAGE PatternSynonyms #-}
-- | Drives @test/cases/known-issues/@ (design testcases-corpus-restructure):
-- a folder of @.ppl@/@.tst@ pairs pinned to a *specific*, known compiler bug,
-- each carrying an @expect-failure:@ header naming the shape it demonstrates
-- (see 'TestCaseParser.ExpectFailure'). Unlike the rest of the corpus (whose
-- programs are all expected to compile and run correctly), every program here
-- is expected to keep failing exactly as documented -- so the suite fails
-- loudly, not silently, the day the underlying bug gets fixed and a case here
-- needs to move out (to the ordinary corpus, or to "TestRejection" if the fix
-- turned it into a deliberate, graceful refusal).
--
-- This folder is deliberately excluded from 'TestCaseParser.listCorpusPplFiles'
-- (and so from every ordinary corpus sweep -- End2End, the batched groups,
-- the @Corpus@ metamorphic properties, ...), since those all assume a program
-- compiles; a known issue by definition does not.
--
-- Coexists with "TestRejection" rather than replacing it: a bespoke,
-- multi-assertion regression (e.g. one that also checks a *different* variant
-- is unaffected) stays a hand-written HUnit group there. This module is for
-- the common single-diagnostic shape only, filed by dropping in a program
-- instead of writing new Haskell.
module TestKnownIssues (knownIssuesTests, performancePinHarnessTests, batchedCompileBudgetTests) where

import Control.Exception (SomeException, evaluate, try)
import Data.IORef (modifyIORef, newIORef, readIORef, writeIORef)
import GHC.Clock (getMonotonicTime)
import System.Mem (getAllocationCounter)
import CompileCap (CapOutcome(..), underCap)
import Control.Concurrent (threadDelay)
import Text.Megaparsec (errorBundlePretty)
import Control.Monad (filterM, when)
import Data.List (foldl', intercalate, isInfixOf)
import Data.Maybe (isJust, listToMaybe)
import System.Directory (doesDirectoryExist, getCurrentDirectory, listDirectory)
import System.Environment (lookupEnv)
import System.Exit (ExitCode(..))
import System.FilePath ((</>), isExtensionOf, takeBaseName)
import System.IO (hClose, hPutStr)
import System.IO.Temp (withSystemTempFile)
import System.Process (readProcessWithExitCode)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, testCaseInfo, assertBool, assertEqual, assertFailure)

import SPLL.Lang.Types (CompilerError, Program, GenericValue(..))
import SPLL.CompilerConfig (CompilerConfig(..), defaultCompilerConfig)
import SPLL.IntermediateRepresentation
  ( IREnv(..), IRValue, lookupIREnv
  , IRFunGroup(..), showRefusal
  )
import SPLL.IR.PResult (resultImpossible, pattern VProbDim)
import SPLL.Prelude (compile, runProbC, runIntegC)
import SPLL.Parser (tryParseProgram)
import SPLL.CodeGenPyTorch (generateFunctions)
import SPLL.CodeGenPyTorchBatched (generateFunctionsBatched)
import TestCaseParser
  ( Backend(..), ExpectFailure(..), CodeVariant(..), codeVariantName, TestCase(..), Expectation(..), corpusRoot
  , GrowthSpec(..), GrowthMetric(..), PointCap(..), CompileFlag(..), applyCompileFlags, isEvalMetric
  , defaultBackends, defaultPointCap, pointCapFor
  , parseProgram, parseTestCasesFromString
  )
import ScalingCheck (Point(..), Verdict(..), climb, expandTemplate)
import TestTolerances (probTolerance)
import End2EndTesting (networkMocks, pythonTestScript, resolveNeuralTestCase, shapeNeuralTestCase, programRuntimeFields,
                       batchedEligibility, batchedDriver, BatchGroup)
import SPLL.TestKit.Runner (findTorchPython, noTorch)
import ImpactManifest
import SPLL.IRTypeCheck (CheckedIR, checkedEnv)
import SPLL.IRUtil (irEnvNodeCount)
import TestCompileCost (checkPinLedger)

knownIssuesDir :: FilePath
knownIssuesDir = corpusRoot </> "known-issues"

-- | Every known-issues base name, found by a flat listing (unlike the rest of
-- the corpus, this folder is not itself subdivided into topics).
knownIssueBaseNames :: IO [String]
knownIssueBaseNames = do
  exists <- doesDirectoryExist knownIssuesDir
  if not exists
    then return []
    else do
      entries <- listDirectory knownIssuesDir
      return [ takeBaseName e | e <- entries, ".ppl" `isExtensionOf` e ]

-- | The @broken@ and @wrong-result@ pins record their passes in @manifest@
-- ('ImpactManifest'; see 'knownIssueKey').
knownIssuesTests :: Manifest -> IO TestTree
knownIssuesTests manifest = do
  names <- knownIssueBaseNames
  -- A `slow`-headered pin runs only under NEST_SLOW_TESTS, like the slow
  -- programs of the ordinary corpus. The header is read here, while the tree
  -- is built, so a skipped pin is absent rather than a passing no-op.
  runSlow <- maybe False (const True) <$> lookupEnv "NEST_SLOW_TESTS"
  kept <- filterM (\n -> (runSlow ||) . not <$> isSlow n) names
  return $ testGroup "KnownIssues" (map (knownIssueTest manifest) kept)
  where
    isSlow n = do
      let tstPath = knownIssuesDir </> (n ++ ".tst")
      src <- readFile tstPath
      (_, slow, _, _) <- either error return (parseTestCasesFromString tstPath src)
      length src `seq` return slow

knownIssueTest :: Manifest -> String -> TestTree
knownIssueTest manifest baseName = testCaseInfo baseName $ do
  let pplPath = knownIssuesDir </> (baseName ++ ".ppl")
      tstPath = knownIssuesDir </> (baseName ++ ".tst")
  tstSrc <- readFile tstPath
  (backends, _, mEf, tcs) <- either error return (parseTestCasesFromString tstPath tstSrc)
  case mEf of
    Nothing -> assertFailure (tstPath ++ " is a known-issues .tst but declares no \
                              \`expect-failure:` header -- every case here must name \
                              \which shape it pins")
    -- A growth pin's .ppl is a template, parsed once per knob value.
    Just (ExpectGrowthAbove spec) -> readFile pplPath >>= checkGrowthAbove baseName pplPath spec
    Just ef@ExpectCodeSizeAbove{} -> do
      prog <- parseProgram pplPath
      checkCodeSizeAbove baseName prog ef
    Just (ExpectHang flags cap) -> do
      prog <- parseProgram pplPath
      checkHang baseName prog flags cap
    -- The pins that run a compiled program (on the interpreter, or through
    -- the emitted Python) are skipped while what they run is unchanged. The
    -- rest are checks on the compile itself, which the manifest never skips.
    Just ef | executesProgram ef -> do
      prog <- parseProgram pplPath
      r <- cachedAction manifest "KnownIssues" baseName (knownIssueKey manifest prog backends ef tcs)
                        (checkExpectFailure baseName prog backends ef tcs)
      return (either ("skipped: unchanged since " ++) (const "") r)
    Just ef -> do
      prog <- parseProgram pplPath
      checkExpectFailure baseName prog backends ef tcs
      return ""
  where
    executesProgram ef = case ef of
      ExpectBroken      -> True
      ExpectWrongResult -> True
      _                 -> False

-- | Bump when the @broken@/@wrong-result@ checks' logic changes.
knownIssueCheckVersion :: String
knownIssueCheckVersion = "known-issue-v2"

-- | Key of a @broken@ or @wrong-result@ pin: the @expect-failure@ header and
-- the backends it is checked on, the compiled 'IREnv' with the program's
-- runtime fields and its rows (the interpreter half, with the interpreter
-- fingerprint), and on Python the exact script each row runs with the Python
-- runtime. This module's source joins the harness. A refused compile is keyed
-- by its message; one that crashes has no key, so the pin runs, which costs
-- only that compile again.
knownIssueKey :: Manifest -> Program -> [Backend] -> ExpectFailure -> [TestCase] -> IO (Maybe String)
knownIssueKey m prog backends ef tcs = do
  h <- harnessFingerprint m
  src <- sourcesFingerprint m ["test/TestKnownIssues.hs"]
  i <- interpreterFingerprint m
  let compiled = compile defaultCompilerConfig prog
      checked = filter (`elem` checkableBackends) backends
  pyPart <- case compiled of
    Right env | Python `elem` checked -> do
      projectDir <- getCurrentDirectory
      py <- pythonFingerprint m
      return (py : [ pythonTestScript projectDir (networkMocks prog) env
                       [resolveNeuralTestCase prog (shapeNeuralTestCase prog tc)]
                   | tc <- queryRows tcs ])
    _ -> return []
  -- The batched rows: the emitted module and batch groups each row runs, and
  -- the torch runtime. No torch means no key: the pin runs, and says so.
  batchedPart <- if Batched `notElem` checked then return (Just []) else do
    mpy <- findTorchPython
    case mpy of
      Nothing -> return Nothing
      Just py -> do
        torch <- torchFingerprint py
        rows <- mapM (\tc -> show <$> batchedEligibility prog [tc]) (queryRows tcs)
        return (Just (torch : rows))
  return $ fmap (\bPart -> hashKey
    ([knownIssueCheckVersion, h, src, i, show ef, show checked, show compiled, programRuntimeFields prog, show tcs
     , show probTolerance] ++ pyPart ++ bPart)) batchedPart

checkExpectFailure :: String -> Program -> [Backend] -> ExpectFailure -> [TestCase] -> IO ()
checkExpectFailure name _ _ ExpectGrowthAbove{} _ =
  assertFailure (name ++ ": internal: a growth pin is checked from its template, not a parsed program")
checkExpectFailure name _ _ ExpectCodeSizeAbove{} _ =
  assertFailure (name ++ ": internal: a code-size pin is checked by checkCodeSizeAbove")
checkExpectFailure name _ _ ExpectHang{} _ =
  assertFailure (name ++ ": internal: a hang pin is checked by checkHang")
checkExpectFailure name prog _ ExpectCrash _ =
  assertCrashes name (compile defaultCompilerConfig prog) Nothing
checkExpectFailure name prog _ (ExpectDiagnostic needle) _ =
  assertCrashes name (compile defaultCompilerConfig prog) (Just needle)
checkExpectFailure name prog _ (ExpectRefused needle) _ = do
  result <- forced (compile defaultCompilerConfig prog)
  case result of
    Left ex -> assertFailure (name ++ ": expected a refused variant, but compile crashed: " ++ show ex)
    Right _ -> case compile defaultCompilerConfig prog of
      Left err -> assertFailure (name ++ ": expected a refused variant, but the compile was \
                                 \refused outright: " ++ err)
      Right env ->
        let reasons = [ groupName g ++ "." ++ lbl ++ ": " ++ showRefusal r
                      | g <- envGroups (checkedEnv env), (lbl, r) <- refusedVariants g ]
        in assertBool (name ++ ": expected a variant refused with a reason containing \""
                       ++ needle ++ "\", but the recorded refusals are: "
                       ++ (if null reasons then "(none) -- the bug it pins may be fixed; if so, \
                                                \move or retire this known-issues case"
                           else intercalate "\n" reasons))
             (any (needle `isInfixOf`) reasons)
  where envGroups (IREnv gs _ _) = gs
checkExpectFailure name prog _ (ExpectNoCode variants) _ = do
  result <- forced (compile defaultCompilerConfig prog)
  case result of
    Left ex -> assertFailure (name ++ ": expected compile to succeed with a silently absent \
                              \variant, but it crashed instead: " ++ show ex)
    Right _ -> case compile defaultCompilerConfig prog of
      Left err -> assertFailure (name ++ ": expected compile to succeed with a silently \
                                 \absent variant, but it was refused outright: " ++ err)
      Right env -> do
        let m = lookupIREnv "main" env
            present v = case v of
              GenerateCode    -> isJust (genFun m)
              ProbabilityCode -> isJust (probFun m)
              IntegrateCode   -> isJust (integFun m)
            label v = case v of
              GenerateCode    -> "gen"
              ProbabilityCode -> "prob"
              IntegrateCode   -> "integ"
            compiled = [ codeVariantName v | v <- variants, present v ]
            reasoned = [ codeVariantName v ++ ": " ++ showRefusal r
                       | v <- variants, (lbl, r) <- refusedVariants m, lbl == label v ]
        assertBool (name ++ ": expected main's " ++ unwords (map codeVariantName variants)
                    ++ " to be silently absent, but main compiled " ++ unwords compiled
                    ++ " -- the bug it pins may be fixed; if so, move or retire this known-issues case")
          (null compiled)
        assertBool (name ++ ": expected main's " ++ unwords (map codeVariantName variants)
                    ++ " to be absent with no recorded reason, but the compiler now records one (an \
                       \`expect-failure: refused` pin may fit): " ++ intercalate "\n" reasoned)
          (null reasoned)
-- The rows below the header pin the (known-wrong) value the compiled program
-- produces today, on every backend the @backends:@ header declares that this
-- harness can evaluate (see 'checkableBackends'). Each row must still match:
-- a fix changes the number and fails the pin, and so does the wrong value
-- drifting. A compile that crashes or is refused, a query that crashes or is
-- refused, and a non-prob/dim result all fail too -- the pin documents a
-- program that compiles and answers, just wrongly.
checkExpectFailure name prog backends ExpectWrongResult tcs = do
  checked <- requireCheckable "wrong-result" name backends
  let rows = queryRows tcs
  if null rows
    then assertFailure (name ++ ": an `expect-failure: wrong-result` pin has no p()/cdf() rows, \
                        \so nothing pins the wrong value")
    else do
      result <- forced (compile defaultCompilerConfig prog)
      case result of
        Left ex -> assertFailure (name ++ ": expected a wrong-result pin to compile, but the \
                                  \compile crashed: " ++ show ex)
        Right _ -> case compile defaultCompilerConfig prog of
          Left err -> assertFailure (name ++ ": expected a wrong-result pin to compile, but it \
                                     \was refused outright: " ++ err)
          Right env -> mapM_ (\b -> mapM_ (assertStillWrong b name prog env) rows) checked
-- The mechanism is unpinned: the rows below state the *idealized* value, and
-- the case passes as long as the compiled program does not yet produce it
-- on any backend the @backends:@ header declares (read exactly as the rest
-- of the corpus reads it: no header means the three scalar backends). The
-- header names where the bug is pinned, so a Python-only bug is spelled
-- @backends: python@ and is not reported "may be fixed" merely because the
-- interpreter already gets it right.
checkExpectFailure name prog backends ExpectBroken tcs = do
  checked <- requireCheckable "broken" name backends
  result <- forced (compile defaultCompilerConfig prog)
  case result of
    Left _ -> return ()      -- crashed at compile time: still broken everywhere
    Right _ -> case compile defaultCompilerConfig prog of
      Left _ -> return ()    -- refused outright: still broken everywhere
      Right env -> mapM_ (\b -> mapM_ (assertStillBroken b name prog env) (queryRows tcs)) checked

-- | The backends a @broken@ or @wrong-result@ pin's rows can be run against
-- here: the interpreter in-process, the Python backend through the same
-- emitted script End2End runs, and the batched backend through the corpus's
-- own @batched-vs-expected@ driver (task backend-agreement-batched-arm, whose
-- disagreements are pinned this way). Batched needs a torch-enabled Python:
-- without one the row fails, unless @NEST_SKIP_TORCH=1@ skips it, as for
-- every torch-dependent check. Julia is not checkable (it is not installed
-- everywhere the suite runs, and a missing binary would read as "still
-- broken", i.e. a silently green pin), nor is dense. A pin declaring only
-- those fails loudly instead of passing vacuously.
checkableBackends :: [Backend]
checkableBackends = [Interpreter, Python, Batched]

-- | The declared backends this harness can evaluate, failing the pin when
-- there are none (it would otherwise pass without checking anything).
requireCheckable :: String -> String -> [Backend] -> IO [Backend]
requireCheckable shape name backends = do
  let checked = filter (`elem` checkableBackends) backends
  if null checked
    then assertFailure (name ++ ": an `expect-failure: " ++ shape ++ "` pin must declare at \
                        \least one backend the known-issues harness can evaluate (" ++
                        intercalate ", " (map show checkableBackends) ++
                        "); declared only " ++ intercalate ", " (map show backends) ++
                        ", so its rows would never be checked")
    else return checked

-- | The p()/cdf() rows: both checks only cover the two ordinary probability
-- query shapes, so anything else (argmax_p, writeLogits) is left unchecked.
queryRows :: [TestCase] -> [TestCase]
queryRows = filter isQuery
  where
    isQuery ProbTestCase{}  = True
    isQuery CumulTestCase{} = True
    isQuery _               = False

-- | One idealized row on one backend: assert the result does not yet match
-- the documented-correct value. A crash (at codegen, module load, or run
-- time), a refused query, or a non-prob/dim result are all still "broken";
-- only an exact (within-tolerance) match to the idealized row counts as "may
-- be fixed now".
assertStillBroken :: Backend -> String -> Program -> CheckedIR -> TestCase -> IO ()
assertStillBroken Interpreter name prog env (ProbTestCase caseName sample params expct _) =
  checkStillBroken name caseName expct (runProbC prog env params sample)
assertStillBroken Interpreter name prog env (CumulTestCase caseName sample params expct) =
  checkStillBroken name caseName expct (runIntegC prog env params sample)
assertStillBroken Python name prog env tc = do
  matched <- pythonRowMatches prog env tc
  assertBool
    (name ++ "/" ++ rowName tc ++ " [python]: the Python backend now matches the documented \
             \idealized value -- this known issue may be fixed; if so, tighten or move this \
             \case out of known-issues")
    (not matched)
assertStillBroken Batched name prog _ tc = do
  matched <- batchedRowMatches name prog tc
  assertBool
    (name ++ "/" ++ rowName tc ++ " [batched]: the batched backend now matches the documented \
             \idealized value -- this known issue may be fixed; if so, tighten or move this \
             \case out of known-issues")
    (matched /= Just True)
assertStillBroken _ _ _ _ _ = return ()

-- | One pinned (wrong) row on one backend: assert the result still matches
-- it. Anything else -- a different value, a crash, a refused query, a
-- non-prob/dim result -- means the bug moved or was fixed.
assertStillWrong :: Backend -> String -> Program -> CheckedIR -> TestCase -> IO ()
assertStillWrong Interpreter name prog env (ProbTestCase caseName sample params expct _) =
  checkStillWrong name caseName expct (runProbC prog env params sample)
assertStillWrong Interpreter name prog env (CumulTestCase caseName sample params expct) =
  checkStillWrong name caseName expct (runIntegC prog env params sample)
assertStillWrong Python name prog env tc = do
  matched <- pythonRowMatches prog env tc
  assertBool
    (name ++ "/" ++ rowName tc ++ " [python]: no longer produces the pinned wrong value \
             \(or failed to load/run) -- the bug may be fixed or may have moved; triage \
             \this known-issues case (move it to the corpus if fixed, re-pin if the wrong \
             \value changed)")
    matched
assertStillWrong Batched name prog _ tc = do
  matched <- batchedRowMatches name prog tc
  assertBool
    (name ++ "/" ++ rowName tc ++ " [batched]: no longer produces the pinned wrong value \
             \(or was refused, or failed to run) -- the bug may be fixed or may have moved; \
             \triage this known-issues case")
    (matched /= Just False)
assertStillWrong _ _ _ _ _ = return ()

-- | Run one row through the batched backend, as the corpus's
-- @batched-vs-expected@ does ('End2EndTesting.batchedEligibility' and
-- 'End2EndTesting.batchedDriver'): @Just True@ iff the program is batched-
-- eligible and the row matched within tolerance, @Just False@ for a
-- mismatch, a refusal or a crash, and 'Nothing' where the row was skipped
-- (no torch under @NEST_SKIP_TORCH=1@). No torch otherwise fails the pin. A
-- row batched mode cannot express (an @impossible@ row, which carries no
-- dimension, or a @VAnyExcept@ point) fails too: it would otherwise run
-- nothing and read as a match.
batchedRowMatches :: String -> Program -> TestCase -> IO (Maybe Bool)
batchedRowMatches name prog tc = do
  mpy <- findTorchPython
  case mpy of
    Nothing -> do
      why <- noTorch (name ++ "/" ++ rowName tc ++ " [batched]")
      maybe (return Nothing) assertFailure why
    Just py -> do
      eligible <- batchedEligibility prog [tc]
      case eligible of
        Left _ -> return (Just False)
        Right (src, groups, nets)
          | null (groups :: [BatchGroup]) -> assertFailure (name ++ "/" ++ rowName tc ++ " [batched]: the row \
                                          \has no batched form (an impossible row, or a VAnyExcept point); \
                                          \state a possible value or drop `batched` from the header")
          | otherwise -> do
              projectDir <- getCurrentDirectory
              let script = "import sys\nsys.path.insert(0, " ++ show projectDir ++ ")\n"
                           ++ batchedDriver False [(name, src, groups, nets)]
              withSystemTempFile "spll_known_issue_batched.py" $ \tmpPath h -> do
                hPutStr h script
                hClose h
                (code, _, _) <- readProcessWithExitCode py [tmpPath] ""
                return (Just (code == ExitSuccess))

checkStillWrong :: String -> String -> Expectation -> Either CompilerError IRValue -> IO ()
checkStillWrong name caseName expct er = do
  r <- try (evaluate (length (show er)) >> return er)
         :: IO (Either SomeException (Either CompilerError IRValue))
  let here = name ++ "/" ++ caseName ++ " [interpreter]: "
      triage = " -- the bug may be fixed or may have moved; triage this known-issues case \
               \(move it to the corpus if fixed, re-pin if the wrong value changed)"
  case r of
    Left ex -> assertFailure (here ++ "the query crashed instead of producing the pinned \
                                      \wrong value: " ++ show ex ++ triage)
    Right (Left err) -> assertFailure (here ++ "the query was refused instead of producing \
                                               \the pinned wrong value: " ++ err ++ triage)
    Right (Right res@(VProbDim outProb outDim)) ->
      assertBool (here ++ "got " ++ show res ++ ", not the pinned wrong value " ++ show expct ++ triage)
        (matchesExpectation expct outProb outDim res)
    Right (Right res) -> assertFailure (here ++ "got a non-prob/dim result " ++ show res ++ triage)

rowName :: TestCase -> String
rowName (ProbTestCase n _ _ _ _)  = n
rowName (CumulTestCase n _ _ _) = n
rowName _                       = "?"

-- | Run one row through the emitted Python module (End2End's own script, with
-- neural parameters resolved and identity network mocks, exactly as
-- 'End2EndTesting.testPython' does). True iff the script exits 0, i.e. the
-- module loaded and the row matched within tolerance. Output is captured, not
-- echoed: a still-broken pin failing to load is the expected outcome here.
-- A Haskell-side codegen crash counts as "does not match".
pythonRowMatches :: Program -> CheckedIR -> TestCase -> IO Bool
pythonRowMatches prog env tc = do
  projectDir <- getCurrentDirectory
  let script = pythonTestScript projectDir (networkMocks prog) env [resolveNeuralTestCase prog (shapeNeuralTestCase prog tc)]
  forcedScript <- try (evaluate (length script)) :: IO (Either SomeException Int)
  case forcedScript of
    Left _ -> return False
    Right _ -> withSystemTempFile "spll_known_issue.py" $ \tmpPath h -> do
      hPutStr h script
      hClose h
      (code, _, _) <- readProcessWithExitCode "python3" [tmpPath] ""
      return (code == ExitSuccess)

checkStillBroken :: String -> String -> Expectation -> Either CompilerError IRValue -> IO ()
checkStillBroken name caseName expct er = do
  r <- try (evaluate (length (show er)) >> return er)
         :: IO (Either SomeException (Either CompilerError IRValue))
  case r of
    Left _ -> return ()               -- runtime crash: still broken
    Right (Left _) -> return ()       -- query refused outright: still broken
    Right (Right res@(VProbDim outProb outDim)) ->
      assertBool
        (name ++ "/" ++ caseName ++ " [interpreter]: now matches the documented idealized value -- \
                 \this known issue may be fixed; if so, tighten or move this case out \
                 \of known-issues")
        (not (matchesExpectation expct outProb outDim res))
    Right (Right _) -> return ()      -- not a prob/dim result: still broken

matchesExpectation :: Expectation -> Double -> Int -> IRValue -> Bool
matchesExpectation (Possible (VFloat expectedProb) expectedDim mImp) outProb outDim res =
  abs (outProb - expectedProb) < probTolerance
    && outDim == expectedDim
    && matchesImposs mImp res
matchesExpectation (Possible {}) _ _ _ = False
matchesExpectation Impossible outProb _ res =
  abs outProb < probTolerance && matchesImposs (Just True) res

matchesImposs :: Maybe Bool -> IRValue -> Bool
matchesImposs Nothing _ = True
matchesImposs (Just expected) res = resultImpossible res == Just expected

-- | Force a compile result, catching either a genuine crash (an uncaught
-- exception thrown while forcing it) or an ordinary, non-crashing result
-- (a graceful 'Left', or a 'Right' that forces cleanly).
forced :: Show a => Either CompilerError a -> IO (Either SomeException Int)
forced = try . evaluate . length . show

-- | 'ExpectCrash'/'ExpectDiagnostic': the known issue must still crash at
-- compile time. A graceful @Left@ does not count -- that is an intended
-- refusal, not the bug this folder pins.
assertCrashes :: String -> Either CompilerError CheckedIR -> Maybe String -> IO ()
assertCrashes name compiled mNeedle = do
  result <- forced compiled
  case result of
    Left ex -> case mNeedle of
      Nothing -> return ()
      Just needle -> assertBool
        (name ++ ": crashed, but not with the pinned diagnostic \"" ++ needle
               ++ "\": " ++ show ex)
        (needle `isInfixOf` show ex)
    Right _ -> assertFailure
      (name ++ ": expected this known issue to still crash at compile time, but it did not \
              \-- the bug it pins may be fixed; if so, move or retire this known-issues case")

-- ---------------------------------------------------------------------------
-- Performance pins (task known-issues-performance-scaling-checks)
-- ---------------------------------------------------------------------------

-- | A code-size pin: the emitted Python must still be larger than the bound.
-- Returns the measured size, shown beside the passing test.
checkCodeSizeAbove :: String -> Program -> ExpectFailure -> IO String
checkCodeSizeAbove name prog (ExpectCodeSizeAbove bound flags cap) = do
  point <- measureCompile cap (applyCompileFlags flags defaultCompilerConfig) prog
  case point of
    PointFailed why -> assertFailure (name ++ ": a code-size pin must compile: " ++ why)
    PointCapped why ->
      assertFailure (name ++ ": the compile ran into the per-compile cap (" ++ why
                     ++ "), so its size could not be measured; a code-size pin \
                        \should be cheap -- shrink the program or raise `cap:`")
    PointBackstop why -> assertFailure (name ++ ": " ++ backstopMessage why)
    PointDone m -> do
      assertBool (name ++ ": emitted Python is " ++ show (mCodeBytes m) ++ " bytes, no longer above \
                         \the pinned " ++ show bound ++ " -- this known issue may be fixed; if so, \
                         \move the program to the corpus (and add a regression guard), or tighten \
                         \the bound if it only shrank")
        (mCodeBytes m > bound)
      ledger <- checkPinLedger name (mIRNodes m) (mAlloc m)
      return ("still " ++ show (mCodeBytes m) ++ " bytes > " ++ show bound ++ "; " ++ ledger)
checkCodeSizeAbove name _ ef =
  assertFailure (name ++ ": internal: not a code-size pin: " ++ show ef)

-- | A hang pin: the compile must still run into its cap. Finishing means the
-- bug may be fixed; throwing means it changed shape (a crash is a different
-- pin), and both fail.
checkHang :: String -> Program -> [CompileFlag] -> PointCap -> IO String
checkHang name prog flags cap = do
  r <- measureCompile cap (applyCompileFlags flags defaultCompilerConfig) prog
  case r of
    PointCapped why -> return ("still runs into the cap (" ++ why ++ ")")
    PointBackstop why -> return ("still unfinished at the wall-clock backstop (" ++ why ++ "); it does not allocate")
    PointDone _ -> assertFailure (name ++ ": the compile now finishes within the cap -- this known \
                                  \issue may be fixed; if so, move it out of known-issues and add \
                                  \a regression guard")
    PointFailed why -> assertFailure (name ++ ": expected the compile to hang, but it failed \
                                      \instead (the bug changed shape?): " ++ why)

-- | Why a point that hit the backstop is neither growth evidence nor "knob
-- values too large": it never allocated its way to the allocation cap.
backstopMessage :: String -> String
backstopMessage why = "the compile hit the wall-clock backstop (" ++ why ++ ") without reaching the \
  \allocation cap: it did not allocate its way there, so this is neither growth nor a cap hit (a \
  \heavily loaded machine, or a compile that stopped allocating)"

-- | Everything one capped compile measured.
data Measurement = Measurement
  { mCodeBytes :: Integer   -- ^ UTF-8 bytes of the emitted Python module
  , mIRChars   :: Integer   -- ^ characters of the shown IR environment (0 unless asked for)
  , mAlloc     :: Integer   -- ^ bytes allocated by this thread during compile + codegen
  , mSeconds   :: Double    -- ^ wall time of compile + codegen
  , mEvalAlloc :: Integer   -- ^ bytes allocated answering the eval query (0 without one)
  , mEvalSeconds :: Double  -- ^ wall time of answering it
  , mIRNodes   :: Integer   -- ^ IR nodes handed to the backends (what the compile-cost ledger records)
  }

data PointResult
  = PointDone Measurement
  | PointCapped String      -- ^ ran into the allocation cap
  | PointBackstop String    -- ^ ran into the wall-clock backstop without reaching the allocation cap
  | PointFailed String      -- ^ refused, crashed, or failed to parse

-- | Compile and emit Python under a hard cap: a 'timeout' on wall time and
-- GHC's per-thread allocation limit ('enableAllocationLimit') on the bytes
-- this thread allocates, so a runaway compile is killed and recorded rather
-- than hanging or exhausting the suite. The allocation counter is per Haskell
-- thread, so tests running in parallel do not pollute it; the compile is
-- forced on this thread, so its work is counted here. Bounding allocation
-- also bounds what the compile can retain.
measureCompile :: PointCap -> CompilerConfig -> Program -> IO PointResult
measureCompile = measureCompileWith False Nothing

-- | The query an @eval-alloc@/@eval-time@ point runs on the compiled program,
-- on the interpreter.
type EvalQuery = CheckedIR -> Either CompilerError IRValue

-- | 'measureCompile', optionally showing the IR, and optionally running one
-- query on the compiled program inside the same cap. The query's own
-- allocation and time are measured apart from the compile's.
measureCompileWith :: Bool -> Maybe EvalQuery -> PointCap -> CompilerConfig -> Program -> IO PointResult
measureCompileWith = measureCompileEmit (Right . generateFunctions True)

-- | 'measureCompileWith' with the emitter chosen: the scalar Python backend,
-- or the batched one ('generateFunctionsBatched').
measureCompileEmit :: (CheckedIR -> Either CompilerError [String]) -> Bool -> Maybe EvalQuery -> PointCap
                   -> CompilerConfig -> Program -> IO PointResult
measureCompileEmit emit wantIR mQuery cap conf prog = do
  r <- underCap cap $ do
    t0 <- getMonotonicTime
    outcome <- case compile conf prog of
      Left err -> return (Left ("refused: " ++ err))
      Right env -> case emit env of
        Left err -> return (Left ("emit refused: " ++ show err))
        Right ls -> do
          code <- evaluate (utf8Length (intercalate "\n" ls))
          nodes <- evaluate (toInteger (irEnvNodeCount env))
          ir <- if wantIR then evaluate (toInteger (length (show (checkedEnv env)))) else return 0
          tc <- getMonotonicTime
          ac <- getAllocationCounter
          evalOutcome <- case mQuery of
            Nothing -> return (Right (0, 0))
            Just query -> case query env of
              Left err -> return (Left ("the query was refused: " ++ err))
              Right v -> do
                _ <- evaluate (length (show v))
                te <- getMonotonicTime
                ae <- getAllocationCounter
                return (Right (toInteger (ac - ae), te - tc))
          return (fmap (\(ea, es) -> (code, ir, ea, es, tc - t0, nodes)) evalOutcome)
    return outcome
  return $ case r of
    CapHit -> PointCapped (showBytes (capAllocBytes cap) ++ " allocated")
    CapCrashed ex -> PointFailed ("crashed: " ++ show ex)
    CapBackstop -> PointBackstop (show (capSeconds cap) ++ " s")
    CapDone _ (Left why) -> PointFailed why
    CapDone allocated (Right (code, ir, ea, es, secs, nodes)) -> PointDone (Measurement code ir (allocated - ea) secs ea es nodes)
  where
    showBytes b = show (b `div` 1000000) ++ " MB"

-- | An arbitrary action under a cap, for the harness's own tests: 'PointDone'
-- with an empty measurement, or the cap or backstop that stopped it.
measureCapped :: PointCap -> IO () -> IO PointResult
measureCapped cap act = do
  r <- underCap cap act
  return $ case r of
    CapHit -> PointCapped "allocation cap"
    CapCrashed ex -> PointFailed ("crashed: " ++ show ex)
    CapBackstop -> PointBackstop (show (capSeconds cap) ++ " s")
    CapDone _ () -> PointDone (Measurement 0 0 0 0 0 0 0)

-- | Bytes of the UTF-8 encoding (the emitted module is ASCII in practice, but
-- this is what the CLI writes).
utf8Length :: String -> Integer
utf8Length = foldl' (\acc c -> acc + width (fromEnum c)) 0
  where
    width n | n < 0x80 = 1
            | n < 0x800 = 2
            | n < 0x10000 = 3
            | otherwise = 4

-- | The slope margin added to a growth pin's degree: none worth speaking of
-- for the deterministic metrics, a whole degree for wall time.
metricMargin :: GrowthMetric -> Double
metricMargin MetricCodeSize = 0.25
metricMargin MetricIRSize = 0.25
metricMargin MetricAlloc = 0.5
metricMargin MetricWallTime = 1.0
metricMargin MetricEvalAlloc = 0.5
metricMargin MetricEvalTime = 1.0

-- | The metric as the @metric:@ header spells it.
metricName :: GrowthMetric -> String
metricName MetricCodeSize = "code-size"
metricName MetricIRSize = "ir-size"
metricName MetricAlloc = "alloc"
metricName MetricWallTime = "wall-time"
metricName MetricEvalAlloc = "eval-alloc"
metricName MetricEvalTime = "eval-time"

metricValue :: GrowthMetric -> Measurement -> Double
metricValue MetricCodeSize = fromInteger . mCodeBytes
metricValue MetricIRSize = fromInteger . mIRChars
metricValue MetricAlloc = fromInteger . mAlloc
-- A floor keeps a sub-millisecond compile from reading as a huge ratio.
metricValue MetricWallTime = max 0.01 . mSeconds
metricValue MetricEvalAlloc = fromInteger . mEvalAlloc
metricValue MetricEvalTime = max 0.01 . mEvalSeconds

-- | A growth pin: expand the template at each knob value in turn and climb
-- (see "ScalingCheck"). Still exceeding the bound passes; staying within it
-- at every pair fails ("may be fixed"); a template, parse or compile failure
-- fails too, since the pin documents a family that compiles, just too
-- expensively.
checkGrowthAbove :: String -> FilePath -> GrowthSpec -> String -> IO String
checkGrowthAbove name pplPath spec src = do
  let conf = applyCompileFlags (growthFlags spec) defaultCompilerConfig
      metric = growthMetric spec
      bound = fromIntegral (growthDegree spec) + metricMargin metric
      boundName = if growthDegree spec == 1 then "linear" else "polynomial " ++ show (growthDegree spec)
      label n = growthKnob spec ++ "=" ++ show n
  failures <- newIORef []
  firstPoint <- newIORef Nothing
  verdict <- climb bound (growthValues spec) $ \n ->
    case expandTemplate (growthKnob spec) n pplPath src of
      Left err -> recordFail failures (label n ++ ": template: " ++ err)
      Right expanded -> case tryParseProgram (pplPath ++ "@" ++ label n) expanded of
        Left err -> recordFail failures (label n ++ ": parse: " ++ errorBundlePretty err)
        Right prog -> case evalQueryAt prog n of
         Left err -> recordFail failures (label n ++ ": query: " ++ err)
         Right mQuery -> do
          res <- measureCompileWith (metric == MetricIRSize) mQuery (growthCap spec) conf prog
          case res of
            PointDone m -> do
              when (Just n == listToMaybe (growthValues spec)) (writeIORef firstPoint (Just m))
              return (Measured (metricValue metric m))
            PointCapped why -> return (Capped why)
            PointBackstop why -> recordFail failures (label n ++ ": " ++ backstopMessage why)
            PointFailed why -> recordFail failures (label n ++ ": " ++ why)
  failed <- readIORef failures
  case (failed, verdict) of
    (f : _, _) -> assertFailure (name ++ ": a growth pin's family must compile at every point it \
                                        \measures; " ++ f)
    (_, Exceeds evidence) -> do
      -- The ledger line of the pin's first (cheap) point, from the measurement just made.
      first <- readIORef firstPoint
      ledger <- case (first, growthValues spec) of
        (Just m, n0 : _) -> checkPinLedger (name ++ "@" ++ label n0) (mIRNodes m) (mAlloc m)
        _ -> assertFailure (name ++ ": internal: no measurement of the first point") >> return ""
      return ("still above " ++ boundName ++ " in " ++ metricName metric ++ ": " ++ evidence ++ deprecation
              ++ "; first point " ++ ledger)
    (_, Unmeasurable why) -> assertFailure (name ++ ": " ++ why)
    (_, WithinBound table) ->
      assertFailure (name ++ ": " ++ metricName metric ++ " now grows within " ++ boundName ++ " over "
                     ++ growthKnob spec ++ " (" ++ table ++ ") -- this known issue may be fixed; \
                     \if so, move it out of known-issues and add a regression guard")
  where
    deprecation
      | growthMetric spec `elem` [MetricWallTime, MetricEvalTime] =
          " [DEPRECATED metric " ++ metricName (growthMetric spec) ++ ": wall time moves with machine \
          \load; use alloc / eval-alloc, docs/testing.md \"The cap\"]"
      | otherwise = ""
    -- A failed point stops the climb (as a cap would) and is reported above.
    recordFail ref msg = modifyIORef ref (++ [msg]) >> return (Capped "failed")
    -- An eval metric's query row at one knob value: the template expanded and
    -- read as a .tst row. Its value is not checked (the pin measures what
    -- answering costs), so the row is given a placeholder expectation.
    evalQueryAt prog n
      | not (isEvalMetric (growthMetric spec)) = Right Nothing
      | otherwise = case growthQuery spec of
          Nothing -> Left "an eval metric needs a `query:` line"
          Just tmpl -> do
            row <- expandTemplate (growthKnob spec) n (pplPath ++ " (query:)") tmpl
            (_, _, _, tcs) <- parseTestCasesFromString (pplPath ++ " (query:)") (row ++ "=(0.0, 0.0)\n")
            case map (shapeNeuralTestCase prog) tcs of
              [ProbTestCase _ sample params _ _] -> Right (Just (\env -> runProbC prog env params sample))
              [CumulTestCase _ sample params _] -> Right (Just (\env -> runIntegC prog env params sample))
              _ -> Left ("`query:` must be one p(...) or cdf(...) query, read as " ++ show tcs)

-- | The harness's own checks: the per-point cap really kills a runaway
-- compile (both limits), and the performance-pin header lines parse as
-- documented. The pure template/climb units are 'ScalingCheck.scalingCheckTests'.
performancePinHarnessTests :: TestTree
performancePinHarnessTests = testGroup "KnownIssuesHarness"
  [ testCase "the allocation cap kills a runaway compile" $ do
      prog <- wideRecord bigRecordWidth
      r <- measureCompile (pointCapFor 50000000) (applyCompileFlags [FlagOptimizer 0] defaultCompilerConfig) prog
      case r of
        PointCapped why -> assertBool why ("allocated" `isInfixOf` why)
        _ -> assertFailure ("expected the 50 MB allocation cap to stop a " ++ show bigRecordWidth ++ "-field -O0 compile")
  , testCase "the backstop stops a runaway compile, reported as a backstop, not a cap hit" $ do
      prog <- wideRecord bigRecordWidth
      r <- measureCompile (PointCap 0.05 100000000000) (applyCompileFlags [FlagOptimizer 0] defaultCompilerConfig) prog
      case r of
        PointBackstop why -> assertBool why (" s" `isInfixOf` why)
        _ -> assertFailure ("expected the 0.05 s backstop to stop a " ++ show bigRecordWidth ++ "-field -O0 compile")
  , testCase "a slow but non-allocating action hits the backstop, and is reported as such" $ do
      -- Sleeping allocates nothing: only the backstop can end it.
      r <- measureCapped (PointCap 0.05 8000000000) (threadDelay 5000000 >> return ())
      case r of
        PointBackstop why -> do
          assertBool why (" s" `isInfixOf` why)
          assertBool "the message says it did not allocate its way there"
            ("did not allocate its way there" `isInfixOf` backstopMessage why)
        PointCapped why -> assertFailure ("reported as an allocation cap hit: " ++ why)
        _ -> assertFailure "expected the backstop"
  , testCase "a cap line's backstop derives from its allocation cap at 100 MB/s; stated seconds win" $ do
      assertEqual "default cap" 80 (capSeconds defaultPointCap)
      assertEqual "derived" (Right (defaultBackends, False, Just (ExpectHang [] (PointCap 20 2000000000)), 0))
        (summary (parseTestCasesFromString "h.tst" "expect-failure: hang\ncap: 2000 MB\n"))
      assertEqual "stated" (Right (defaultBackends, False, Just (ExpectHang [] (PointCap 3 2000000000)), 0))
        (summary (parseTestCasesFromString "h.tst" "expect-failure: hang\ncap: 3 s, 2000 MB\n"))
  , testCase "a cheap compile is measured" $ do
      prog <- wideRecord 2
      r <- measureCompile defaultPointCap defaultCompilerConfig prog
      case r of
        PointDone m -> assertBool "positive size and allocation" (mCodeBytes m > 0 && mAlloc m > 0)
        _ -> assertFailure "expected a 2-field compile to be measured"
  , testCase "growth header: knob, metric, long flags, cap" $
      assertEqual "parsed"
        (Right (defaultBackends, False, Just (ExpectGrowthAbove (GrowthSpec 2 "N" [2, 4, 8] MetricAlloc
                  [FlagOptimizer 0, FlagNoIntegrate, FlagMaterializationBudget 0] (PointCap 2.5 300000000) Nothing)), 0))
        (summary (parseTestCasesFromString "h.tst"
          "-- comment\nexpect-failure: growth above polynomial 2\nflags: -O 0 --noIntegrate --materializationBudget 0\n\
          \knob: N = 2, 4, 8\ncap: 2.5 s, 300 MB\nmetric: alloc\n"))
  , testCase "growth header: linear and the defaults" $
      assertEqual "parsed"
        (Right (defaultBackends, False, Just (ExpectGrowthAbove (GrowthSpec 1 "depth" [1, 2] MetricCodeSize [] defaultPointCap Nothing)), 0))
        (summary (parseTestCasesFromString "h.tst" "expect-failure: growth above linear\nknob: depth = 1, 2\n"))
  , testCase "growth header: an eval metric and its query" $
      assertEqual "parsed"
        (Right (defaultBackends, False, Just (ExpectGrowthAbove (GrowthSpec 3 "D" [2, 3] MetricEvalAlloc []
                  defaultPointCap (Just "p(True{{for i in 1..D}}, {{i}}{{end}})"))), 0))
        (summary (parseTestCasesFromString "h.tst"
          "expect-failure: growth above polynomial 3\nknob: D = 2, 3\nmetric: eval-alloc\n\
          \query: p(True{{for i in 1..D}}, {{i}}{{end}})\n"))
  , testCase "an eval-alloc pin measures the query, not the compile" $ do
      -- A sum over a 2^N joint enumeration of N flips, compiled in about
      -- the same time at each N: the query's allocation grows with 2^N.
      let measureAt n = do
            let src = "main = " ++ intercalate " + " [ "(if Uniform < 0.5 then 1 else 0)" | _ <- [1 .. n :: Int] ] ++ "\n"
            prog <- either (fail . errorBundlePretty) return (tryParseProgram "flips.ppl" src)
            r <- measureCompileWith False (Just (\env -> runProbC prog env [] (VInt 0))) defaultPointCap defaultCompilerConfig prog
            case r of
              PointDone m -> return (mEvalAlloc m)
              _ -> assertFailure ("expected the " ++ show n ++ "-flip program to compile and answer")
      a <- measureAt 2
      b <- measureAt 10
      assertBool ("eval allocation " ++ show a ++ " at 2 flips, " ++ show b ++ " at 10") (a > 0 && b > 4 * a)
  , testCase "code-size header" $
      assertEqual "parsed"
        (Right (defaultBackends, False, Just (ExpectCodeSizeAbove 40000 [FlagPruneAnyChecks] defaultPointCap), 0))
        (summary (parseTestCasesFromString "h.tst" "expect-failure: code-size above 40 KB\nflags: --pruneAnyChecks\n"))
  , testCase "hang header" $
      assertEqual "parsed"
        (Right (defaultBackends, False, Just (ExpectHang [FlagOptimizer 0] (PointCap 2 500000000)), 0))
        (summary (parseTestCasesFromString "h.tst" "expect-failure: hang\nflags: -O 0\ncap: 2 s, 500 MB\n"))
  , testCase "malformed performance pins are parse errors" $
      mapM_ (\(what, src) -> case parseTestCasesFromString "h.tst" src of
                Left _ -> return ()
                Right r -> assertFailure (what ++ ": expected a parse error, got " ++ show (summary (Right r))))
        [ ("no knob", "expect-failure: growth above linear\n")
        , ("decreasing knob", "expect-failure: growth above linear\nknob: N = 4, 2\n")
        , ("single knob value", "expect-failure: growth above linear\nknob: N = 4\n")
        , ("knob on code-size", "expect-failure: code-size above 1 KB\nknob: N = 1, 2\n")
        , ("knob on hang", "expect-failure: hang\nknob: N = 1, 2\n")
        , ("unknown flag", "expect-failure: code-size above 1 KB\nflags: --noIntegrat\n")
        , ("eval metric without a query", "expect-failure: growth above linear\nknob: N = 1, 2\nmetric: eval-alloc\n")
        , ("query on a compile metric", "expect-failure: growth above linear\nknob: N = 1, 2\nquery: p(True)\n")
        , ("query on code-size", "expect-failure: code-size above 1 KB\nquery: p(True)\n")
        , ("two metric lines", "expect-failure: growth above linear\nknob: N = 1, 2\nmetric: alloc\nmetric: ir-size\n")
        , ("missing unit", "expect-failure: code-size above 40\n")
        ]
  ]
  where
    summary = fmap (\(bs, slow, ef, tcs) -> (bs, slow, ef, length tcs))
    -- The capped compiles need a program that is expensive by size alone,
    -- not by a bug: a 12-field record used to serve (its field prune guard
    -- was 2^N, task field-constructor-prune-guard-exponential-in-width), and
    -- fixing that bug left these tests with nothing to kill. A 300-field
    -- record compiles linearly in about a second at -O0, far past both caps.
    bigRecordWidth :: Int
    bigRecordWidth = 300
    wideRecord :: Int -> IO Program
    wideRecord n =
      let fields = intercalate ", " [ "f" ++ show i ++ "::Int" | i <- [1 .. n] ]
          args = unwords (map show [1 .. n])
          src = "data R = R " ++ fields ++ ", g::Int\n\nmain = R " ++ args ++ " (if Uniform < 0.5 then 1 else 2)\n"
      in either (fail . errorBundlePretty) return (tryParseProgram "wideRecord.ppl" src)

-- | Regression guard (task batched-int-sum-ladder-compile-ooms): a two-operand
-- Int sum walked onto the Float axis by an if-ladder over the sum domain
-- compiled under @--batched@ to gigabytes (OOM-kill at 10 digit classes)
-- because each tuple component re-inlined the whole inner ladder. A plain
-- corpus entry that regressed would take the whole run down, so it compiles
-- under the per-compile cap, and the module must stay far below the old size.
batchedCompileBudgetTests :: TestTree
batchedCompileBudgetTests = testGroup "BatchedCompileBudget"
  [ testCase "noisy MNIST sum, 10 classes: batched compile finishes under the cap, small" $ do
      let classes = 10 :: Int
          arm d | d == 2 * (classes - 1) = show (fromIntegral d :: Double)
                | otherwise = "if d == " ++ show d ++ " then " ++ show (fromIntegral d :: Double)
                              ++ " else " ++ arm (d + 1)
          src = unlines
            [ "neural readMNist :: (Symbol -> Int) of [" ++ intercalate ", " (map show [0 .. classes - 1]) ++ "]"
            , "toF d = " ++ arm 0
            , "main a b = (toF (readMNist(a) ++ readMNist(b))) + Normal * 0.5"
            ]
      prog <- either (assertFailure . ("fixture failed to parse: " ++) . show) return (tryParseProgram "" src)
      let conf = defaultCompilerConfig { batched = True }
      r <- measureCompileEmit (generateFunctionsBatched True) False Nothing (pointCapFor 4000000000) conf prog
      case r of
        PointDone m -> assertBool ("batched module is " ++ show (mCodeBytes m)
                                   ++ " bytes; budget 300000 (88 KB when fixed, gigabytes when broken)")
                                  (mCodeBytes m < 300000)
        PointCapped why -> assertFailure ("batched compile ran into the cap (" ++ why ++ "): the ladder blowup is back")
        PointBackstop why -> assertFailure ("batched compile: " ++ backstopMessage why)
        PointFailed why -> assertFailure ("batched compile failed: " ++ why)
  ]

-- | The @nest@ executable's command line, driven as a subprocess.
--
-- Everything else in the suite calls the library ('SPLL.Prelude.compile') with
-- a hand-built 'CompilerConfig', so it cannot see whether a CLI flag actually
-- reaches that config: @app/Main.hs@ built one with a hard-coded field until
-- task materialization-budget-cli-flag. This group runs the real binary
-- (@haskell-dppl-exe@, put on PATH by the test-suite's @build-tools@ entry).
module TestCLI (cliTests) where

import Data.List (isInfixOf)
import System.Directory (getFileSize, doesFileExist)
import System.Exit (ExitCode(..))
import System.FilePath ((</>))
import System.IO.Temp (withSystemTempDirectory)
import System.Process (readProcessWithExitCode)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, assertBool, assertFailure)

cliTests :: TestTree
cliTests = testGroup "CLI"
  [ testGroup "--materializationBudget (task materialization-budget-cli-flag)"
      [ testCase "default budget does not enumerate the 21845-value scene densely" $
          withCompile [] $ \code _ size ->
            -- The plan path compiles this to a module of tens of KB (task
            -- plan-path-coverage-for-over-budget-bodies; a refusal before
            -- it). A refusal would also pass: what must not happen is the
            -- multi-MB dense module.
            case (code, size) of
              (ExitFailure _, _) -> return ()
              (ExitSuccess, Just n) ->
                assertBool ("default compile emitted a dense-sized module (" ++ show n ++ " bytes)") (n < denseThreshold)
              (ExitSuccess, Nothing) -> assertFailure "compile succeeded but wrote no output file"
      , testCase "a budget above the domain size opts in to dense enumeration" $
          withCompile ["--materializationBudget", "30000"] $ \code err size ->
            case (code, size) of
              (ExitSuccess, Just n) ->
                assertBool ("expected the dense module (> " ++ show denseThreshold ++ " bytes), got " ++ show n) (n >= denseThreshold)
              (ExitSuccess, Nothing) -> assertFailure "compile succeeded but wrote no output file"
              (ExitFailure _, _) -> assertFailure ("compile with a raised budget failed:\n" ++ err)
      ]
  , testGroup "-v lists refused variants (task verbose-compile-omits-refused-variant-reasons)"
      [ testCase "an engine refusal is listed with its reason, a --noX absence with its flag" $
          -- An ADT-valued main: its CDF is refused by the result type alone
          -- ('adtCdfMessage'), a refusal by design rather than a known issue.
          withCompileSource adtProgram ["-v", "--noProbability"] $ \code err _ -> do
            assertBool ("expected exit 0:\n" ++ err) (code == ExitSuccess)
            mapM_ (\needle -> assertBool ("missing " ++ show needle ++ " in:\n" ++ err) (needle `isInfixOf` err))
              [ "=== Refused variants ==="
              , "main: integ  cdf(): no cumulative distribution is defined over the ADT 'C'"
              , "main: prob   suppressed by --noProbability (not an engine refusal)" ]
      , testCase "a program with every variant compiled says so" $
          withCompileSource "main = Normal + 1.0" ["-v"] $ \_ err _ ->
            assertBool err ("=== Refused variants ===\n  none: every variant was compiled" `isInfixOf` err)
      , testCase "without -v the section is not printed" $
          withCompileSource adtProgram [] $ \_ err _ ->
            assertBool err (not ("Refused variants" `isInfixOf` err))
      ]
  , testGroup "stagediff (task transformation-differential-testing-m4-isolation-automation)"
      [ testCase "an equivalent pair has no divergence and exits 0" $
          withStageDiff "main = 0.0 * Normal" "main = draw z = 0.0 in z * Normal" ["-x", "0.0"] $ \code out -> do
            assertBool ("expected exit 0:\n" ++ out) (code == ExitSuccess)
            assertBool out ("first divergence: none" `isInfixOf` out)
      , testCase "a divergence is placed at its stage and exits 1" $
          -- A live known divergence (known-issues/negationBehindHelperDropsDensity,
          -- docs task if-complement-drops-hidden-negation-density): every stage
          -- dump agrees, and the answers at -O0 differ. When that is fixed, pick
          -- another live known issue. (This pair was the `+ 0.0` under a zero
          -- factor until dirac-law-point-lost-under-plus-or-helper closed it.)
          withStageDiff "main = if not (Normal == 0.5) then 2 else 1" "g b = not b\nmain = if g (Normal == 0.5) then 2 else 1" ["-x", "1"] $ \code out -> do
            assertBool ("expected exit 1:\n" ++ out) (code == ExitFailure 1)
            assertBool out ("first divergence: Answers at -O0 (IR compilation)" `isInfixOf` out)
      ]
  , testGroup "sanity-check (task sanity-check-command-samples-match-density)"
      [ testCase "a correct program passes and exits 0, in memory that does not hold its draws" $
          -- About a million draws in three seconds, against a heap that holds
          -- some ten thousand comfortably and a hundred thousand not at all.
          withSanityCheck "main = Uniform < 0.3" ["-t", "3", "+RTS", "-N1", "-M16m"] $ \code out -> do
            assertBool ("expected exit 0:\n" ++ out) (code == ExitSuccess)
            assertBool out ("Samples against the density: ok" `isInfixOf` out)
      , testCase "a program with no density cannot pass" $
          withSanityCheck "main = Uniform + Normal" ["-t", "1"] $ \code out -> do
            assertBool ("expected exit 1:\n" ++ out) (code == ExitFailure 1)
            assertBool out ("NOT RUN" `isInfixOf` out)
      , testCase "a program that raises fails check 6, and --mayFail allows it" $ do
          let src = "main = head (if Uniform < 0.5 then [] else [Uniform])"
          withSanityCheck src ["-t", "1"] $ \code out -> do
            assertBool ("expected exit 1:\n" ++ out) (code == ExitFailure 1)
            assertBool out ("FAILED (check 6)" `isInfixOf` out)
          withSanityCheck src ["-t", "1", "--mayFail"] $ \code out ->
            assertBool ("expected exit 0:\n" ++ out) (code == ExitSuccess)
      , testCase "a program whose density does not finish exits 2" $
          withSanityCheck "g n = if Uniform < 0.5 then n else g (n + 1)\nmain = g 0" ["-t", "1"] $ \code out -> do
            assertBool ("expected exit 2:\n" ++ out) (code == ExitFailure 2)
            assertBool out ("INCOMPLETE (out of time: check 1" `isInfixOf` out)
      , testCase "a crash in the compile-time warnings is a finding, not a crash of the command" $ do
          -- known-issues/fuzzUnionMultiValuesOppositeEither. When it is fixed, any
          -- program that crashes the front end will do.
          src <- readFile "test/cases/known-issues/fuzzUnionMultiValuesOppositeEither.ppl"
          withSanityCheck src ["-t", "1"] $ \code out -> do
            assertBool ("expected exit 1:\n" ++ out) (code == ExitFailure 1)
            assertBool out ("computing the compile-time warnings crashes" `isInfixOf` out)
      ]
  ]

-- | Run @sanity-check@ on a program, with extra flags.
withSanityCheck :: String -> [String] -> (ExitCode -> String -> IO ()) -> IO ()
withSanityCheck program flags k = withSystemTempDirectory "nest-cli" $ \dir -> do
  let src = dir </> "prog.ppl"
  writeFile src program
  (code, out, err) <- readProcessWithExitCode "haskell-dppl-exe" (["-i", src, "sanity-check"] ++ flags) ""
  k code (out ++ err)

-- | Run @stagediff@ on two programs, with extra subcommand flags.
withStageDiff :: String -> String -> [String] -> (ExitCode -> String -> IO ()) -> IO ()
withStageDiff a b flags k = withSystemTempDirectory "nest-cli" $ \dir -> do
  let fa = dir </> "a.ppl"
      fb = dir </> "b.ppl"
  writeFile fa a
  writeFile fb b
  (code, out, _) <- readProcessWithExitCode "haskell-dppl-exe" (["-i", fa, "stagediff", "-j", fb] ++ flags) ""
  k code out

-- | The dense module for this program is ~6MB; the plan path's is tens of KB.
denseThreshold :: Integer
denseThreshold = 1000000

-- | Compile 'overBudgetTuple' to Python with the given extra global flags and
-- hand the exit code, stderr and emitted file size to the continuation.
withCompile :: [String] -> (ExitCode -> String -> Maybe Integer -> IO ()) -> IO ()
withCompile = withCompileSource overBudgetTuple

-- | 'withCompile' on a given program.
withCompileSource :: String -> [String] -> (ExitCode -> String -> Maybe Integer -> IO ()) -> IO ()
withCompileSource program flags k = withSystemTempDirectory "nest-cli" $ \dir -> do
  let src = dir </> "prog.ppl"
      out = dir </> "prog.py"
  writeFile src program
  (code, _, err) <- readProcessWithExitCode "haskell-dppl-exe"
    (["-i", src] ++ flags ++ ["compile", "-o", out, "-l", "python"]) ""
  exists <- doesFileExist out
  size <- if exists then Just <$> getFileSize out else return Nothing
  k code err size

-- | A program whose integrate variant is refused by design: an ADT result.
adtProgram :: String
adtProgram = unlines
  [ "data C = A | B"
  , "main = if Uniform < 0.5 then A else B" ]

-- | A repro of plan-path-coverage-for-over-budget-bodies: an @of@ enumeration
-- of 21845 scene values (over the default budget of 10000) whose body builds a
-- tuple. Kept inline so this group does not depend on the corpus layout.
--
-- The scene has ONE reader here on purpose. The task's headline repro,
-- @(numRed scene, numRed scene)@, reads it twice, which turns off the plan
-- path's value grouping (see 'psMerge' in IRCompiler) and so emits a module
-- the size of the dense one (~8MB) on either path; it is in the corpus as
-- plan-enumeration/planOverBudgetTuplePair, and its size is the follow-up
-- task plan-multi-reader-value-grouping.
overBudgetTuple :: String
overBudgetTuple = unlines
  [ "data Color = Red | Green | Blue"
  , "data Object = NoObj | Obj color::Color"
  , "data Scene = Empty | SCons obj::Object, rest::Scene depth 7"
  , "neural readScene :: (Symbol -> Scene) of 7x.{Empty | SCons {NoObj | Obj {Red|Green|Blue}} x}"
  , "numRed s = if isEmpty s then 0.0 else (if isObj (obj s) then (if isRed (color (obj s)) then 1.0 else 0.0) else 0.0) + numRed (rest s)"
  , "main sym = draw scene = readScene sym in (numRed scene, 0.0)"
  ]

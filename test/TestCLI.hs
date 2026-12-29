-- | The @nest@ executable's command line, driven as a subprocess.
--
-- Everything else in the suite calls the library ('SPLL.Prelude.compile') with
-- a hand-built 'CompilerConfig', so it cannot see whether a CLI flag actually
-- reaches that config: @app/Main.hs@ built one with a hard-coded field until
-- task materialization-budget-cli-flag. This group runs the real binary
-- (@haskell-dppl-exe@, put on PATH by the test-suite's @build-tools@ entry).
module TestCLI (cliTests) where

import Control.Concurrent (threadDelay)
import Data.List (isInfixOf, isPrefixOf, isSuffixOf)
import System.Directory (createDirectory, doesFileExist, findExecutable, getFileSize, listDirectory)
import System.Environment (getEnv, getEnvironment, lookupEnv)
import System.Exit (ExitCode(..))
import System.FilePath ((</>))
import System.IO.Temp (withSystemTempDirectory)
import System.Process
  ( CreateProcess(cwd, env, std_err, std_out), StdStream(..), callProcess, getPid, proc, readCreateProcessWithExitCode, readProcess, readProcessWithExitCode
  , waitForProcess, withCreateProcess )
import System.Timeout (timeout)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, assertBool, assertEqual, assertFailure)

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
            passes code out
            assertBool out ("Samples against the density: ok" `isInfixOf` out)
      , testCase "both Python backends are compared, wherever the command is called from" $
          withSystemTempDirectory "nest-elsewhere" $ \dir ->
            withSanityCheckIn (Just dir) "main = Uniform < 0.3" ["-t", "1"] $ \code out -> do
              skipTorch <- (== Just "1") <$> lookupEnv "NEST_SKIP_TORCH"
              let compared name = any (\l -> all (`isInfixOf` l) ["  ok  ", name, "queries"]) (lines out)
              assertBool out (compared "check 3 (Python)" && any ("ok            check 12" `isInfixOf`) (lines out))
              assertBool out (skipTorch || compared "check 3 (--batched)")
              passes code out
      -- The interpreter the command runs is one that spoils the module first, so the whole
      -- way from an answer to the exit code is under test.
      , testCase "a wrong answer of the emitted Python exits 1" $
          withSpoiledPython "main.forward = lambda x, *a: T(0.123, T(0, False))" $ \code out ->
            assertBool out (code == ExitFailure 1 && "FAILED (check 3 (Python))" `isInfixOf` out && "the module VTuple (VFloat 0.123)" `isInfixOf` out)
      , testCase "a wrong cumulative answer of the emitted Python exits 1" $
          withSpoiledPython "main.integrate = lambda x, *a: T(0.123, T(0, False))" $ \code out ->
            assertBool out (code == ExitFailure 1 && "FAILED (check 3 (Python))" `isInfixOf` out && "cdf(" `isInfixOf` out)
      , testCase "an emitted module that crashes the Python process exits 1" $
          withSpoiledPython "main.forward = lambda *a: __import__('os').abort()" $ \code out ->
            assertBool out (code == ExitFailure 1 && "the Python process ended" `isInfixOf` out)
      , testCase "an emitted module that does not load exits 1" $
          withSpoiledPython "raise Exception('spoiled')" $ \code out ->
            assertBool out (code == ExitFailure 1 && "loading the module raises Exception: spoiled" `isInfixOf` out)
      , testCase "an emitted module that does not answer exits 2" $
          withSpoiledPython "def _forever(*a):\n  while True: pass\nmain.forward = _forever" $ \code out ->
            assertBool out (code == ExitFailure 2 && "out of time: check 3 (Python)" `isInfixOf` out)
      -- Task sanity-check-command-backend-check-review-fixes, by its cases.
      , testCase "1: a Symbol in a record is a column of handles, and a correct program passes" $
          sequence_ [ withSanityCheck src ["-t", "1", "--seed", seed] $ \code out -> do
                        passes code out
                        skipTorch <- skippingTorch
                        assertBool out (skipTorch || all (`elem` checked "check 3 (--batched)" out) parts)
                    | seed <- ["1", "2"]
                    , (parts, src) <-
                             [ (,) ["densities", "draws"] "data Scene = Scene img::Symbol\nneural net :: (Symbol -> Int) of [0, 1, 2]\nmain o = net (img o)"
                             -- The runtime groups the values by their shape, and a column has to fit its group.
                             , (,) ["densities"] "data Scene = Scene img::Symbol\nneural net :: (Symbol -> Int) of [0, 1, 2]\nmain o = if Uniform < 0.5 then left (net (img o)) else right Normal"
                             , (,) ["densities", "draws"] "data Scene = Empty | Scene img::Symbol, w::Float, rest::Scene\nneural net :: (Symbol -> Int) of [0, 1, 2]\n\
                               \main :: Scene -> (Int, Float)\nmain o = if isEmpty o then (0, Normal) else (net (img o), Normal + w o)" ] ]
      , testCase "2: at a topK tie only an answer from beside the cutoff passes" $ do
          let tie = "main = if Uniform < 0.1 then 1 else 2"
          withSpoiled tie ["-k", "0.1"] ["-t", "1"] [] "_f = main.forward\nmain.forward = lambda x, *a: T(0.77, T(0, False)) if x == 1 else _f(x, *a)" $ \code out ->
            assertBool out (code == ExitFailure 1 && "the module VTuple (VFloat 0.77)" `isInfixOf` out)
          -- The other side of the tie.
          withSpoiled tie ["-k", "0.1"] ["-t", "1"] [] "_f = main.forward\nmain.forward = lambda x, acc, cutoff, *a: _f(x, acc, cutoff * (1 + 1e-12), *a)" $ \_ out ->
            assertBool out (not ("FAILED" `isInfixOf` out))
      , testCase "3: a generate that raises, or draws what its own density excludes, exits 1" $
          sequence_ [ withSpoiled src [] ["-t", "1"] [] ("main.generate = lambda *a: " ++ body) $ \code out ->
                        assertBool out (code == ExitFailure 1 && "FAILED (check 3 (Python))" `isInfixOf` out && why `isInfixOf` out)
                    | (src, body, why) <-
                        [ (coin, "1 / 0", "the module's generate raises ZeroDivisionError")
                        , (coin, "5.0", "the module draws VFloat 5.0, and its own density there raises")
                        , ("main = Uniform", "5.0", "the module draws VFloat 5.0, and its own density there is 0.0, and its log is -Infinity")
                        , ("main = if Uniform < 0.3 then 1 else 2", "3", "the module draws VInt 3, and its own density there is 0.0") ] ]
      , testCase "4: without a usable temporary directory checks 3 and 12 are not run, and it exits 2" $
          withSpoiled coin [] ["-t", "1"] [("TMPDIR", "/nonexistent")] "" $ \code out ->
            assertBool out (code == ExitFailure 2 && all (`isInfixOf` out) ["check 3 (Python) not run: no temporary directory", "check 12 not run: Python: no temporary directory"])
      , testCase "5: no process and no directory is left behind, however it ends" $
          sequence_ [ leavesNothing seconds signal | (seconds, signal) <- [("60", "TERM"), ("60", "HUP"), ("60", "INT"), ("60", "TERM HUP"), ("1", "")] ]
      , testCase "6: at picked arguments, a raise by the module does not hide a wrong answer" $ do
          let raising = "raise_ = IndexError('InferenceList index out of range')\ndef _f(x, *a):\n  if x == True: raise raise_\n  return T(0.123, T(0, False))\nmain.forward = _f"
              src = "main :: Float -> Bool\nmain p = Uniform < p"
          withSpoiled src [] ["-t", "1", "--seed", "1"] [] raising $ \code out ->
            assertBool out (code == ExitFailure 1 && "the module VTuple (VFloat 0.123)" `isInfixOf` out)
      , testCase "7: a module that answers where the interpreter raises exits 1, --mayFail or not" $ do
          let src = "main :: [Float] -> Bool\nmain xs = if Uniform < 0.5 then (case xs of { x : _ -> x == 1.0; [] -> error \"mine\" }) else False"
          withSanityCheck src ["-t", "1", "--mayFail", "-p", "[]"] $ \code out ->
            assertBool out (code /= ExitFailure 1)
          withSpoiled src [] ["-t", "1", "--mayFail", "-p", "[]"] [] "_f = main.forward\ndef _g(x, *a):\n  try: return _f(x, *a)\n  except Exception: return T(0.5, T(0, False))\nmain.forward = _g" $ \code out ->
            assertBool out (code == ExitFailure 1 && "the interpreter does not answer (Error during interpretation: mine), the module does" `isInfixOf` out)
      , testCase "8: a network with a Tensor[2,2] input is checked" $
          withSanityCheck "neural net :: (Tensor[2,2] Float -> Int) of [0, 1, 2]\nmain x = net x" ["-t", "1"] $ \code out -> do
            passes code out
            assertBool out (all (`elem` checked "check 3 (Python)" out) ["densities", "cumulative", "draws"])
      , testCase "11: an error that a helper holds for a case nobody reaches is no violation" $
          withSanityCheck "nothing = error \"unreachable\"\nmain = Uniform < 0.3" ["-t", "1"] passes
      , testCase "11: only a batched module is excused for reading past the end of a picked tree" $ do
          let src = "main ths = if theta ths @ 0 > 5.0 then Normal + (theta ths @ 20000) else Normal"
          withSanityCheck src ["-t", "1"] $ \code out ->
            assertBool out (code == ExitFailure 2 && not ("FAILED" `isInfixOf` out))
          withSpoiled src [] ["-t", "1"] [] "def _f(*a): raise IndexError('list index out of range')\nmain.forward = _f" $ \code out ->
            assertBool out (code == ExitFailure 1 && "FAILED (check 3 (Python))" `isInfixOf` out)
      , testCase "a program that a backend refuses exits 0, and the headline names the check" $
          withSanityCheck "data PR = Fail | Ok pos::Int\nmain = finish (if Uniform < 0.5 then Ok 1 else Ok 2)\nfinish a = if isFail a then Fail else (if pos a == 1 then a else Fail)" ["-t", "1", "-I"] $ \code out ->
            assertBool out (code == ExitSuccess && "ok; no verdict: check 3 (--batched)" `isInfixOf` out && "outside the tensor fragment" `isInfixOf` out)
      , testCase "a Python that cannot run the module exits 2" $
          withPython "exit 1" $ \code out ->
            assertBool out (code == ExitFailure 2 && "check 3 (Python) not run: no python3" `isInfixOf` out)
      , testCase "a program with no density cannot pass" $
          withSanityCheck "main = Uniform + Normal" ["-t", "1"] $ \code out -> do
            assertBool ("expected exit 1:\n" ++ out) (code == ExitFailure 1)
            assertBool out ("NOT RUN" `isInfixOf` out)
      , testCase "a program that raises fails check 6, and --mayFail allows it" $ do
          let src = "data Obj = Nil | Obj size :: Float\nmain = size (if Uniform < 0.5 then Nil else Obj Uniform)"
          withSanityCheck src ["-t", "1"] $ \code out -> do
            assertBool ("expected exit 1:\n" ++ out) (code == ExitFailure 1)
            assertBool out ("FAILED (check 6)" `isInfixOf` out)
          withSanityCheck src ["-t", "1", "--mayFail"] $ \code out ->
            passes code out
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
  , testGroup "sanity-check as a whole (task sanity-check-command)"
      [ testCase "a neural program passes all twelve checks, and a warning alone leaves the exit code at 0" $
          withSanityCheck (twiceApplied ++ copied) ["-t", "1"] $ \code out -> do
            passes code out
            holdsAll [] out
            -- A fast machine gets as far as the rewrite that crashes, and warns of it too.
            assertBool out ("  WARNING       duplication" `isInfixOf` out
              && any (`isInfixOf` last (lines out)) ["warnings: duplication", "warnings: rewrites, duplication"])
      , testCase "a rewrite that crashes the compiler is a warning, and leaves the exit code at 0" $
          withSanityCheck twiceApplied ["-t", "1"] $ \code out -> do
            passes code out
            assertBool out ("  WARNING       rewrites" `isInfixOf` out && "warnings: rewrites" `isInfixOf` last (lines out))
        -- "BackendTier" puts this one in Slow: the duplicated code makes each rewrite slow.
      , testCase "both warnings in one run" $
          withSanityCheck (twiceApplied ++ copied) ["-t", "60"] $ \code out -> do
            passes code out
            holdsAll [] out
            assertBool out (all (`isInfixOf` out) ["  WARNING       duplication", "  WARNING       rewrites"])
      , testCase "topK, branch counting and a per-value signature go through every check" $
          withSanityCheckOf ["-k", "0.1", "-c"] Nothing
              "neural net :: (Symbol -> Int) of [0, 1, 2]\nmain :: Symbol -> (Enumerated Int, Bool)\n\
              \main s = draw k = net s in (k, if k == 1 then Uniform < 0.2 else Uniform < 0.7)" ["-t", "1"] $ \code out -> do
            passes code out
            holdsAll ["topK at threshold 0", "topK never raises", "branch counting", "per-value queries"] out
      , testCase "1 says that a check failed: what cannot be checked at all exits 3" $ do
          let nothingChecked what (code, out) = assertBool (what ++ ": " ++ show code ++ "\n" ++ out) (code == ExitFailure 3 && not ("=== sanity-check" `isInfixOf` out))
              run src flags = withSanityCheck src flags (\code out -> nothingChecked (unwords (src : flags)) (code, out))
          run "main = = 3" []
          mapM_ (run coin) [["--bogus"], ["-t", "0"], ["-p", "1.0 junk"], ["-p", "\"a\""]]
          (code, out, err) <- readProcessWithExitCode "haskell-dppl-exe" ["-i", "/nonexistent.ppl", "sanity-check"] ""
          nothingChecked "no file" (code, out ++ err)
          -- The other commands keep their exit code, and help is no failure.
          (other, _, _) <- readProcessWithExitCode "haskell-dppl-exe" ["-i", "/nonexistent.ppl", "generate"] ""
          assertEqual "generate" (ExitFailure 1) other
          withSanityCheck coin ["--help"] $ \help text -> assertBool text (help == ExitSuccess && "Exit codes" `isInfixOf` text)
      , testCase "parameters that do not fit main are the caller's mistake, and exit 2" $ do
          let src = "main :: Symbol -> Float -> Float\nmain s f = Normal * f"
          mapM_ (\ps -> withSanityCheck src ["-t", "1", "-p", ps] $ \code out ->
                    assertBool (ps ++ ": " ++ show code ++ "\n" ++ out) (code == ExitFailure 2 && "main has Symbol, Float" `isInfixOf` last (lines out)))
                ["(0, 7)", "(0, 7), 2", "(0, 7), 2.0, 1.0"]
          withSanityCheck src ["-t", "1", "-p", "(0, 7), 2.0"] passes
          let net = "neural net :: (Symbol -> Int) of [0, 1, 2]\nmain s = net s"
          mapM_ (\ps -> withSanityCheck net ["-t", "1", "-p", ps] $ \code out ->
                    assertBool (ps ++ ": " ++ show code ++ "\n" ++ out) (code == ExitFailure 2 && all (`isInfixOf` last (lines out)) ["(0, SEED)", "(1, (VALUE, SEED))", "(2, [P, ...])"]))
                ["7", "2.0", "(0, 7.0)", "(5, 7)", "(2, [0.2, 0.3])"]
          mapM_ (\ps -> withSanityCheck net ["-t", "1", "-p", ps] passes) ["(1, (2, 7))", "(2, [0.2, 0.3, 0.5])"]
          mapM_ (\flags -> withSanityCheck "main :: (Float -> Float) -> Float\nmain f = f 1.0 + Normal" (["-t", "1"] ++ flags) $ \code out ->
                    assertBool out (code == ExitFailure 2 && "a parameter of function type cannot be given with -p" `isInfixOf` last (lines out))) [["-p", "1.0"], []]
          withSanityCheck coin ["--help"] $ \_ text -> assertBool text (all (`isInfixOf` unwords (words text)) ["(0, SEED)", "(1, (VALUE, SEED))", "(2, [P, ...])"])
      , testCase "a program that does not compile fails, with a report before the subcommand or without" $
          mapM_ (\before -> withSanityCheckOf before Nothing "main = if 3 then 1.0 else Normal" ["-t", "1"] $ \code out ->
                    assertBool (unwords before ++ ": " ++ show code ++ "\n" ++ out) (code == ExitFailure 1 && "=== sanity-check: FAILED" `isInfixOf` last (lines out)))
                [[], ["--duplicationCensus"], ["--marginals"]]
      ]
  ]

-- | A program that passes, and that the helper-extract rewrite makes the compiler crash on
-- (docs task promote-helper-extract-rewrite-family-to-hard-failure). When that is fixed, any
-- other that warns of its rewrites will do.
twiceApplied :: String
twiceApplied = "neural net :: (Symbol -> Int) of [0, 1, 2]\nmain s = (\\f -> f (f (net s))) (\\x -> x + 1)\n"

-- | A function whose cumulative variant holds many copies of a path into the list.
copied :: String
copied = "wide = " ++ show [1 .. 48 :: Int] ++ "\n"

-- | Every check from 1 to 12 held, and so did these others; no part of any did not.
holdsAll :: [String] -> String -> IO ()
holdsAll others out = do
  skipTorch <- skippingTorch
  let judged = takeWhile (not . ("=== Never" `isPrefixOf`)) (drop 1 (dropWhile (not . ("=== Other" `isPrefixOf`)) (lines out)))
      held name = any (\l -> "  ok  " `isPrefixOf` l && name `isInfixOf` l) judged
      open = [ l | l <- judged, not ("  ok  " `isPrefixOf` l), not (skipTorch && "--batched" `isInfixOf` l) ]
  assertBool out ("Samples against the density: ok" `isInfixOf` out)
  assertEqual out [] [ name | name <- ["check " ++ show n | n <- [2 .. 12 :: Int]] ++ others, not (held name) ]
  assertEqual out [] open

-- | Run @sanity-check@ on a program, with extra flags.
withSanityCheck :: String -> [String] -> (ExitCode -> String -> IO ()) -> IO ()
withSanityCheck = withSanityCheckIn Nothing

-- | Run @sanity-check@ on a coin whose emitted scalar module has this appended.
withSpoiledPython :: String -> (ExitCode -> String -> IO ()) -> IO ()
withSpoiledPython = withSpoiled coin [] ["-t", "1"] []

coin :: String
coin = "main = Uniform < 0.3"

-- | The same for this program, with these flags before and after the subcommand, and these
-- environment variables.
withSpoiled :: String -> [String] -> [String] -> [(String, String)] -> String -> (ExitCode -> String -> IO ()) -> IO ()
withSpoiled src before after vars text k = spoiler text >>= \script ->
  inPython script src before after vars (\p -> readCreateProcessWithExitCode p "" >>= \(code, out, err) -> k code (out ++ err))

-- | A shell script that appends this to the module, and runs Python.
spoiler :: String -> IO String
spoiler text = findExecutable "python3" >>= \found -> case found of
  Nothing -> assertFailure "no python3"
  Just python -> return (unlines
    [ "for a in \"$@\"; do case \"$a\" in */module.py) printf '\\n%s\\n' " ++ quoted text ++ " >> \"$a\";; esac; done"
    , "exec " ++ quoted python ++ " \"$@\"" ])
  where quoted t = "'" ++ concatMap (\c -> if c == '\'' then "'\\''" else [c]) t ++ "'"

-- | The parts of a check that were judged and held.
checked :: String -> String -> [String]
checked name out = [ part | l <- lines out, "  ok  " `isPrefixOf` l, name `isInfixOf` l, "queries)" `isSuffixOf` l
                          , part <- ["densities", "cumulative", "draws"], ("(" ++ part ++ ")") `isInfixOf` l ]

-- | A run whose emitted module never answers is sent these signals, one right after the
-- other, or none; its Python and its temporary directories must be gone.
leavesNothing :: String -> String -> IO ()
leavesNothing seconds signals = withSystemTempDirectory "nest-signal" $ \dir -> do
  let pidFile = dir </> "pid"
      tmp = dir </> "tmp"
      said = "after " ++ (if null signals then "a time-out" else signals) ++ ": "
  createDirectory tmp
  script <- spoiler ("def _forever(*a):\n  import os\n  with open(" ++ show pidFile ++ ", 'w') as f: f.write(str(os.getpid()))\n  while True: pass\nmain.forward = _forever")
  inPython script coin [] ["-t", seconds] [("TMPDIR", tmp)] $ \p ->
    withCreateProcess p { std_out = CreatePipe, std_err = CreatePipe } $ \_ _ _ ph -> do
      running <- getPid ph
      let busy n = doesFileExist pidFile >>= \there -> if there then return () else if n == 0 then assertFailure "the module was never asked" else threadDelay 100000 >> busy (n - 1 :: Int)
      busy 1200
      threadDelay 200000
      sequence_ [ callProcess "sh" ["-c", "for s in " ++ signals ++ "; do kill -$s " ++ show pid ++ " 2>/dev/null; sleep 0.05; done; true"] | not (null signals), Just pid <- [running] ]
      ended <- timeout 60000000 (waitForProcess ph)
      assertBool (said ++ show ended) (maybe False (/= ExitSuccess) ended)
      python <- readFile pidFile
      (alive, _, _) <- readProcessWithExitCode "sh" ["-c", "kill -0 " ++ python] ""
      assertBool (said ++ "its Python is still there") (alive /= ExitSuccess)
      left <- listDirectory tmp
      assertEqual (said ++ "directories left behind") [] left

-- | Run @sanity-check@ on the coin, with this shell script for the only Python there is.
withPython :: String -> (ExitCode -> String -> IO ()) -> IO ()
withPython script k = inPython script coin [] ["-t", "1"] [] (\p -> readCreateProcessWithExitCode p "" >>= \(code, out, err) -> k code (out ++ err))

inPython :: String -> String -> [String] -> [String] -> [(String, String)] -> (CreateProcess -> IO a) -> IO a
inPython script program before after vars k = withSystemTempDirectory "nest-python3" $ \dir -> do
  let fake = dir </> "python3"
      src = dir </> "prog.ppl"
  sh <- maybe "/bin/sh" id <$> findExecutable "sh"
  -- Written by another process: a fork by a test beside this one could hold a handle of
  -- ours for a moment, and a file open for writing cannot be run ("Text file busy").
  _ <- readProcess sh ["-c", "cat > \"$0\" && chmod +x \"$0\"", fake] ("#!" ++ sh ++ "\n" ++ script ++ "\n")
  writeFile src program
  others <- getEnvironment
  path <- getEnv "PATH"
  let own = ("PATH", dir ++ ":" ++ path) : ("HOME", dir) : vars
      environment = own ++ [ e | e@(n, _) <- others, n `notElem` ("NEST_TORCH_PYTHON" : map fst own) ]
  k (proc "haskell-dppl-exe" (["-i", src] ++ before ++ ["sanity-check"] ++ after)) { env = Just environment }

-- | Exit code 0; or 2 for want of a torch alone, where the suite was told to do without
-- one (@NEST_SKIP_TORCH@).
passes :: ExitCode -> String -> IO ()
passes code out = do
  skipTorch <- skippingTorch
  let withoutTorch = any ("INCOMPLETE (check 3 (--batched) not run" `isInfixOf`) (lines out)
  assertBool ("expected exit 0:\n" ++ out) (code == ExitSuccess || (skipTorch && code == ExitFailure 2 && withoutTorch))

skippingTorch :: IO Bool
skippingTorch = (== Just "1") <$> lookupEnv "NEST_SKIP_TORCH"

-- | Run @sanity-check@ on a program, from another directory.
withSanityCheckIn :: Maybe FilePath -> String -> [String] -> (ExitCode -> String -> IO ()) -> IO ()
withSanityCheckIn = withSanityCheckOf []

-- | The same with options for all commands, which go before the subcommand.
withSanityCheckOf :: [String] -> Maybe FilePath -> String -> [String] -> (ExitCode -> String -> IO ()) -> IO ()
withSanityCheckOf before from program flags k = withSystemTempDirectory "nest-cli" $ \dir -> do
  let src = dir </> "prog.ppl"
  writeFile src program
  (code, out, err) <- readCreateProcessWithExitCode (proc "haskell-dppl-exe" (["-i", src] ++ before ++ ["sanity-check"] ++ flags)) { cwd = from } ""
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

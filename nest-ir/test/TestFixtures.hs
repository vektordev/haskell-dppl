-- | The fixture sweep (design ir-self-contained-test-suite, S5): the
-- compiler's IR for corpus programs, checked in under @test/fixtures/@, on
-- every backend against the interpreter's recorded answers
-- ("SPLL.TestKit.Fixtures"). The fixtures are written by the frontend's
-- @scripts/export-ir-fixtures.sh@.
module TestFixtures (fixtureTests, rankTwoInputTests) where

import Data.List (isInfixOf)
import System.FilePath ((</>))
import System.IO.Temp (withSystemTempDirectory)
import Test.Tasty (TestTree)
import Test.Tasty.HUnit (testCase, assertBool, assertEqual, assertFailure)

import SPLL.IR.Serialize
import SPLL.IR.Value
import SPLL.IROptimizer (defaultOptimizerConfig)
import SPLL.TestKit.Fixtures (fixtureSweepTests, fixtureFromIR, openFixtureRun, runFixtures)
import SPLL.TestKit.Runner (runtimeDir)

fixtureTests :: TestTree
fixtureTests = fixtureSweepTests "Fixtures" ("test" ++ "/fixtures")

-- | The harness writes a rank-2 network input as a literal of its own. The
-- sweep counts a refused fixture as passing, so this checks that the fixture
-- with such an input runs on the scalar backends, and that a wrong expected
-- answer and a wrong table key both fail it there.
rankTwoInputTests :: TestTree
rankTwoInputTests = testCase "a rank-2 network input runs on python and julia, and its rows are compared" $ do
  root <- runtimeDir
  text <- readFile (root </> "test" </> "fixtures" </> "corpus" </> "neural" </> "tensorInputRank2Discrete.fixture")
  fx <- either assertFailure return (parseFixture text)
  withSystemTempDirectory "nest-rank2-fixture" $ \dir -> do
    run <- openFixtureRun "rank2" (dir </> "manifest")
    let check f = runFixtures run defaultOptimizerConfig [(fixtureFromIR "rank2" f, ["python", "julia"])]
        -- Julia may be skipped by NEST_SKIP_JULIA; python may not.
        failingBackends = map (takeWhile (/= ':') . snd)
    (ok, summary) <- check fx
    assertEqual "failures" [] ok
    assertBool ("not run: " ++ summary) (words summary `startsWith` ["python:", "1", "run,"])
    assertBool ("refused: " ++ summary) ("refused" `notElem` words summary)
    let expected = if "julia: skipped" `isInfixOf` summary then ["python"] else ["python", "julia"]
    -- The last p() row (the generate queries after them are replayed, not
    -- compared with a recorded answer), so the rows before it were reached.
    let (rows, rest) = span ((== QProbability) . fqKind) (fxQueries fx)
        lastQuery = "query " ++ show (length rows - 1) ++ " "
    assertEqual "p() rows" 6 (length rows)
    (wrongAnswer, _) <- check fx { fxQueries = onLast bumpAnswer rows ++ rest }
    assertEqual "a wrong expected value" expected (failingBackends wrongAnswer)
    assertBool (show wrongAnswer) (all ((lastQuery `isInfixOf`) . snd) wrongAnswer)
    -- Without the generate queries: they are replayed on the interpreter,
    -- which would miss the altered key itself and fail the fixture before any
    -- backend's lookup is judged.
    (wrongKey, _) <- check fx { fxQueries = rows
                              , fxNeurals = [ tn { tnTable = onFirst bumpKey (tnTable tn) } | tn <- fxNeurals fx ] }
    assertEqual "a wrong table key" expected (failingBackends wrongKey)
    assertBool (show wrongKey)
      (and [ all (`isInfixOf` why) ["the backend raises", "no table entry"] | (_, why) <- wrongKey ])
  where
    startsWith xs prefix = take (length prefix) xs == prefix
    onFirst f (x : xs) = f x : xs
    onFirst _ [] = []
    onLast f = reverse . onFirst f . reverse
    bumpAnswer q = case fqAnswer q of
      VTuple (VFloat p) rest -> q { fqAnswer = VTuple (VFloat (p + 0.25)) rest }
      a -> error ("unexpected answer shape: " ++ show a)
    -- The last element, so in the second row of the 2x3 input.
    bumpKey (k, v) = case k of
      VTensor sh xs@(_ : _) -> (VTensor sh (init xs ++ [VFloat 7.0]), v)
      _ -> error ("unexpected table key: " ++ show k)

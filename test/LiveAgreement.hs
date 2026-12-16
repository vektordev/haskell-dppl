-- | The live agreement sweep (design ir-self-contained-test-suite, S6): every
-- backend against the interpreter on the current compiler's IR of the corpus.
--
-- The compiler's suite tests the interpreter alone; whether a backend answers
-- what the interpreter answers on checked IR is the IR suite's question
-- (@nest-ir-test@: the fuzzer, the checked-in fixtures, the runtime tests).
-- This sweep is where the two meet: it builds a fixture of each corpus
-- program from the compiler as it is now, exactly as the fixture export does
-- ("ExportIRFixtures".'programFixture': the handover IR, the interpreter's
-- answers, the networks as tables), and hands it to the test kit
-- ("SPLL.TestKit.Fixtures".'runFixtures'), which runs Python, Julia and the
-- batched backend on it. So it catches any construct combination the fixtures
-- and the fuzzer have not seen yet. A disagreement found here is an IR-side
-- bug: file it, and export the program as a fixture with an expected failure.
--
-- The coupling to @nest-ir@ is the fixture: an 'IRFixture' value and the test
-- kit's run over it. Nothing of the test kit's drivers, answer protocol or
-- toolchains is used here.
--
-- Per program, two fixtures: the scalar one (handover IR of the default
-- configuration, every query) for Python and Julia, and the batched one
-- (handover IR of the batched configuration, which differs where enumeration
-- lays out tables for the batched backend; only the p()/cdf() queries of
-- @main@, all the batched backend answers) for the batched backend. And for
-- the programs of 'unoptimizedCodegenSmoke', the scalar fixture through the
-- -O0 passes on Python and Julia.
--
-- Two sweeps, two keys (design decision 2: a default-tier slice for the
-- programs whose IR changed, kept because it costs seconds; the figures are in
-- the docs-repo task):
--
-- * The default tier's slice ('liveAgreementTests', the non-@slow@ programs)
--   keys a program on its IR alone: the compiles of the configurations its
--   fixtures come from (the digests the other sweeps share, "CompileStore"),
--   its rows and networks, this module and the export's, and which backends
--   have a toolchain (a pass made without one is not a pass). A change to the
--   IR package (a backend, a runtime, the interpreter) does not rerun it; that
--   is the IR suite's to check, on its fixtures, and the Slow sweep's.
-- * The Slow sweep ('slowLiveAgreementTests', every program) adds the
--   interpreter's fingerprint and the test kit's (its harness, the IR
--   package's source, every toolchain and runtime), so it reruns a program on
--   any change that could change its answers.
--
-- Under both, the test kit keeps its own manifest per (backend, fixture), so
-- a program whose fixture builds to the same modules runs no backend again.
module LiveAgreement
  ( liveAgreementTests
  , slowLiveAgreementTests
  , liveFixtureManifestFile
  , unoptimizedCodegenSmoke
  ) where

import Control.Monad (forM)
import qualified Data.Set as Set
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCaseInfo, assertFailure)

import SPLL.CompilerConfig (CompilerConfig(..), defaultCompilerConfig)
import SPLL.OptimizerProjection (optimizerConfig)
import SPLL.TestKit.Fixtures (FixtureRun, fixtureFromIR, runFixtures, fixtureRunFingerprint, fixtureRunPresence)
import CompileStore (CompileRegistry, compileDigest)
import CorpusSweep
import ImpactManifest
import TestCaseParser (TestCase(..))
import End2EndTesting (shapedCases, programRuntimeFields)
import ExportIRFixtures (programFixture, FixtureQueries(..))

-- | The test kit's own manifest for this sweep (per (backend, fixture) slot,
-- under the frontend's @.stack-work@, apart from the IR suite's).
liveFixtureManifestFile :: FilePath
liveFixtureManifestFile = ".stack-work/nest-live-agreement-manifest"

-- | Bump when the sweep's logic changes.
liveCheckVersion :: String
liveCheckVersion = "live-agreement-v1"

-- | The default tier's slice: the non-@slow@ programs whose IR changed.
liveAgreementTests :: CompileRegistry -> Corpus -> Manifest -> FixtureRun -> IO TestTree
liveAgreementTests reg corpus manifest run =
  liveSweep reg corpus manifest run "LiveAgreement" Default SkipSlow IROnly 4

-- | Every program, rerun on any change to the compiler, the interpreter, the
-- backends or the toolchains.
slowLiveAgreementTests :: CompileRegistry -> Corpus -> Manifest -> FixtureRun -> IO TestTree
slowLiveAgreementTests reg corpus manifest run =
  liveSweep reg corpus manifest run "Slow.LiveAgreement" Slow IgnoreSlow Everything 8

-- | What a program's key holds beyond its IR.
data KeyScope = IROnly | Everything
  deriving (Eq, Show)

liveSweep :: CompileRegistry -> Corpus -> Manifest -> FixtureRun -> String -> Tier -> SlowHeader -> KeyScope -> Int -> IO TestTree
liveSweep reg corpus manifest run name tier slowH scope shards = corpusSweepAll corpus SweepSpec
  { sweepName = name, sweepTier = tier, sweepSlow = slowH
  , sweepSelect = \e -> notSlowForCompileCost e && not (null (shapedCases e))
  , sweepNote = case scope of
      IROnly -> "Python, Julia and batched against the interpreter on the programs whose IR changed"
      Everything -> "Python, Julia and batched against the interpreter on every program's current IR" } $ \entries -> do
  let smoke = [ e | e <- entries, ceName e `elem` unoptimizedCodegenSmoke ]
      shardOf k = [ e | (i, e) <- zip [0 :: Int ..] entries, i `mod` shards == k ]
  return $ testGroup (reverse (takeWhile (/= '.') (reverse name))) $
    [ shardTest ("shard " ++ show (k + 1) ++ "/" ++ show shards) Optimized (shardOf k) | k <- [0 .. shards - 1] ]
    ++ [ shardTest "unoptimized codegen smoke" Unoptimized smoke | not (null smoke) ]
  where
    shardTest label variant es = testCaseInfo label $ do
      (skipped, (failures, summaries)) <- cachedItems manifest (check variant)
        [ (ceName e, key variant e, e) | e <- es ] ([], []) $ \todo -> do
          results <- mapM (runChunk variant) (chunksOf chunkSize todo)
          return (concatMap fst results, (concatMap (fst . snd) results, map (snd . snd) results))
      let summary = show skipped ++ " unchanged" ++ concat [ "\n  " ++ s | s <- summaries ]
      if null failures then return summary
      else assertFailure (unlines (map ("  " ++) failures) ++ summary) >> return summary
    check variant = (if scope == IROnly then "" else "Slow.") ++ case variant of
      Optimized -> "LiveAgreement"
      Unoptimized -> "LiveAgreement Unoptimized"
    configs variant = case variant of
      Optimized -> [scalarConf, batchedConf]
      Unoptimized -> [unoptConf]
    key variant e = do
      h <- harnessFingerprint manifest
      src <- sourcesFingerprint manifest ["test/LiveAgreement.hs", "test/ExportIRFixtures.hs"]
      ds <- mapM (\c -> compileDigest reg c (ceName e) (ceProgram e)) (configs variant)
      beyondIR <- case scope of
        IROnly -> (: []) <$> fixtureRunPresence run
        Everything -> sequence [interpreterFingerprint manifest, fixtureRunFingerprint run]
      return (Just (hashKey ([liveCheckVersion, h, src, programRuntimeFields (ceProgram e), show (shapedCases e)] ++ beyondIR ++ ds)))
    -- One chunk of programs: their fixtures built, run on the backends in
    -- one process each, and per program whether it passed.
    runChunk variant es = do
      built <- forM es $ \e -> do
        let p = ceProgram e
            rows = shapedCases e
        scalar <- programFixture AllQueries (ceName e) scalarConf p rows []
        batchedFx <- case variant of
          Optimized | any isMainQuery rows -> Just <$> programFixture MainQueries (ceName e) batchedConf p rows []
          _ -> return Nothing
        return (e, scalar, batchedFx)
      let prefix = case variant of
            Optimized -> ""
            Unoptimized -> "O0/"
          slotOf e = prefix ++ ceName e
          items = [ (fixtureFromIR (slotOf e) fx, ["python", "julia"]) | (e, Right fx, _) <- built ]
               ++ [ (fixtureFromIR (slotOf e ++ "@batched") fx, ["batched"]) | (e, _, Just (Right fx)) <- built ]
          buildFailures = [ (ceName e, "no fixture: " ++ why) | (e, Left why, _) <- built ]
                       ++ [ (ceName e, "no batched fixture: " ++ why) | (e, _, Just (Left why)) <- built ]
          optConf = optimizerConfig (if variant == Optimized then scalarConf else unoptConf)
      (runFailures, summary) <- if null items then return ([], "nothing to run") else runFixtures run optConf items
      let programOf path = takeWhile (/= '@') (drop (length prefix) path)
          failed = Set.fromList (map fst buildFailures ++ [ programOf path | (path, _) <- runFailures ])
          passed = [ ceName e `Set.notMember` failed | e <- es ]
          messages = [ n ++ ": " ++ why | (n, why) <- buildFailures ] ++ [ path ++ ": " ++ why | (path, why) <- runFailures ]
      return (passed, (messages, summary))
    isMainQuery tc = case tc of
      ProbTestCase {} -> True
      CumulTestCase {} -> True
      _ -> False

data Variant = Optimized | Unoptimized
  deriving (Eq, Show)

scalarConf, batchedConf, unoptConf :: CompilerConfig
scalarConf = defaultCompilerConfig
batchedConf = defaultCompilerConfig{batched = True}
unoptConf = defaultCompilerConfig{optimizerLevel = 0}

-- | How many programs share one backend process.
chunkSize :: Int
chunkSize = 16

chunksOf :: Int -> [a] -> [[a]]
chunksOf _ [] = []
chunksOf n xs = let (a, b) = splitAt n xs in a : chunksOf n b

-- | The programs whose scalar fixture also runs through the -O0 passes.
--
-- The optimizer is meant to be a rewrite, and the backends are where that is
-- testable: a value the optimizer would have folded away reaches codegen at
-- -O0 and is evaluated for real. Investigation
-- any-placeholder-reconstruction-fragility is the worked example: inference
-- of @head@/@tail@/@fst@/@snd@ reconstructs a container around a placeholder
-- only to take it apart again; at -O0 the placeholder reached Julia, and
-- every such program died with a MethodError (the interpreter, dynamically
-- typed, never saw it). These are the programs whose inference rebuilds a
-- container around an any-hole (list, tuple, Either and ADT fields). A smoke
-- list, not the corpus: widening it is a runtime budget, not a correctness
-- boundary.
unoptimizedCodegenSmoke :: [String]
unoptimizedCodegenSmoke =
  [ "head", "tail", "fst", "sndCall"
  , "listConsDeconstruction", "listLiteralDeconstruction"
  , "either_prob_inner", "eitherIntegral", "letBoundEitherDestructure"
  , "maybeFromLeftNested"
  , "adt", "adtMixedFieldTypes", "adtMixedArityCtors", "adtFloatChainDeep" ]

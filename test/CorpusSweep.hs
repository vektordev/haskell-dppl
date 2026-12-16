{-# LANGUAGE ScopedTypeVariables #-}
-- | The registry of whole-corpus sweeps (docs-repo task corpus-sweep-registry):
-- every check that iterates over the programs of @test/cases/@ is built here,
-- through 'corpusSweep' or 'corpusSweepAll', from a 'SweepSpec' that names it,
-- tiers it and selects its programs.
--
-- The suite costs roughly (corpus programs) x (sweeps), and a sweep written as
-- a hand-rolled loop looks as cheap as a unit test. Routing every sweep
-- through one combinator buys three things:
--
-- * Tiering in one place. A sweep's 'Tier' decides which environment variable
--   it needs; a sweep whose tier is off builds an empty group. The @.tst@
--   @slow@ header is applied here too, by each spec's 'SlowHeader' policy.
-- * Cost reporting. Every test of a sweep runs under a clock, and
--   'reportSweeps' prints one line per sweep after the run: tier, programs,
--   tests run, build time (the 'IO' that built the tree, e.g. batched
--   eligibility) and the summed run time of its tests.
-- * Visibility. A new sweep is a new @SweepSpec {@ value, and the bypass
--   check in "TestInternals" fails if a corpus loader ('getAllTestFiles',
--   'TestCaseParser.listCorpusPplFiles') is called anywhere else.
--
-- The corpus is loaded once per test binary ('loadCorpus') and shared by every
-- sweep. It holds the parsed programs and the raw @.tst@ rows; what a sweep
-- derives from them (compiles, mock-shaped rows) is the sweep's own business.
module CorpusSweep
  ( Tier(..)
  , SlowHeader(..)
  , slowForCompileCost
  , ClaimConfig(..)
  , ClaimAction(..)
  , CostClaim(..)
  , slowForCompileCostClaims
  , notSlowForCompileCost
  , backendLimitStressor
  , tierEnabled
  , SweepSpec(..)
  , CorpusEntry(..)
  , Corpus
  , corpusEntries
  , loadCorpus
  , corpusSweep
  , corpusSweepAll
  , timeWholeRun
  , timelineWholeRun
  , reportSweeps
  , sweepLoaderNames
  ) where

import Control.Concurrent.MVar (newMVar, withMVar)
import Control.Exception (evaluate, finally)
import Control.Monad (forM, when)
import Data.IORef
import Data.List (intercalate, sortOn)
import Data.Maybe (fromJust, isJust)
import Data.Tagged (Tagged, retag)
import Data.Time.Clock.POSIX (getPOSIXTime)
import GHC.Clock (getMonotonicTime)
import System.IO (BufferMode(LineBuffering), IOMode(WriteMode), hPutStrLn, hSetBuffering, openFile)
import System.Environment (lookupEnv)
import System.FilePath (stripExtension, takeBaseName, takeDirectory, takeFileName)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Options (OptionDescription)
import Test.Tasty.Providers (IsTest(..))
import Test.Tasty.Runners (TestTree(..))
import Text.Printf (printf)

import SPLL.Lang.Types (Program)
import TestCaseParser (Backend(Batched), ExpectFailure, TestCase, TstFile(..), parseProgram, parseTstFile, listCorpusPplFiles)

-- | Which run a sweep belongs to (docs/testing.md, "Slow and Aspirational
-- tests"). 'Default' always builds; 'Slow' needs @NEST_SLOW_TESTS@ and
-- 'Aspirational' @NEST_ASPIRATIONAL_TESTS@.
data Tier = Default | Slow | Aspirational
  deriving (Eq, Show)

-- | How a sweep treats a program whose @.tst@ carries the @slow@ header.
-- 'SkipSlow' leaves it out (the usual policy: those programs are slow to
-- compile or run); 'OnlySlow' takes nothing else (the slow twins of the
-- End2End groups); 'IgnoreSlow' takes it like any other, for static checks that
-- neither run the program nor compile it past its verdict.
data SlowHeader = SkipSlow | OnlySlow | IgnoreSlow
  deriving (Eq, Show)

-- | The corpus programs that are @slow@ for their own compile or run cost (up
-- to minutes each in a whole-corpus sweep), as opposed to the ones demoted
-- because the default tier already executes every tick they do (docs-repo
-- task demote-tick-redundant-corpus-programs-to-slow). A sweep that reads the
-- @slow@ programs to see the whole corpus ('IgnoreSlow') leaves these out
-- with 'notSlowForCompileCost'. A name that is not a @slow@ corpus program
-- fails 'loadCorpus', so the list cannot rot past a rename or a promotion.
slowForCompileCost :: [String]
slowForCompileCost = map claimName slowForCompileCostClaims

-- | The compile configuration a claim is measured at.
data ClaimConfig = ClaimO2 | ClaimO0 | ClaimB0
  deriving (Eq, Show)

-- | What a cost exemption's claim measures: the compile to the IR handed to
-- the backends, or that compile and the interpreter's p()/cdf()/writeLogits
-- rows, at one configuration (@B0@: @--materializationBudget 0@).
data ClaimAction = Compile ClaimConfig | Queries ClaimConfig
  deriving (Eq, Show)

-- | An exemption granted for cost is a claim about cost: running @action@ on
-- the program allocates more than @claimBytes@ (task
-- cost-exemptions-checked-claims). @End2End.CostClaims@ runs each action under
-- that allocation as a cap and fails once it finishes inside it, so an
-- exemption cannot outlive the cost that justified it.
data CostClaim = CostClaim
  { claimName :: String
  , claimAction :: ClaimAction
  , claimBytes :: Integer
  }

-- | The claims behind 'slowForCompileCost'. These programs have no ledger line
-- (the compile-cost sweep skips them); the claims check is their coverage.
slowForCompileCostClaims :: [CostClaim]
slowForCompileCostClaims =
  [ CostClaim "planEnumRecAlternatingWeightCount" (Queries ClaimO2) 2000000000  -- measured 5.1G
  , CostClaim "planEnumRecWeightedCount" (Queries ClaimO2) 2000000000           -- 5.1G
  , CostClaim "planEnumRecJointState" (Compile ClaimO2) 1500000000              -- 3.5G
  , CostClaim "planFoldDisjunctionBoundOnce" (Compile ClaimO2) 1000000000       -- 12G
  , CostClaim "planFoldDisjunctionOfComparisons" (Compile ClaimO2) 1000000000   -- 12G
  , CostClaim "planHelperOnFoldResult" (Compile ClaimO2) 1000000000             -- 2.1G
  , CostClaim "planHelperOnFoldResultBool" (Compile ClaimO2) 1000000000         -- 12G
  , CostClaim "planHelperOnFoldResultCmp" (Compile ClaimO2) 1500000000          -- 4.3G
  , CostClaim "planOverBudgetInnerDrawShared" (Compile ClaimO2) 1000000000      -- over 20G
  , CostClaim "planOverBudgetPlusIf" (Compile ClaimO2) 1000000000               -- over 20G
  , CostClaim "planOverBudgetTuplePair" (Compile ClaimO2) 1000000000 ]          -- over 20G

notSlowForCompileCost :: CorpusEntry -> Bool
notSlowForCompileCost e = ceName e `notElem` slowForCompileCost

-- | The folder of programs that push the backends against CPython's static
-- limits (docs-repo task python-nesting-limits-stress-test): a 250-deep @if@
-- or @&&@ chain, a 101-wide tuple, 22 chained enumerated draws.
backendLimitsFolder :: FilePath
backendLimitsFolder = "python-limits"

-- | A program of 'backendLimitsFolder'. Its size is the point, and the checks
-- it exists for (End2End, @End2End.PythonLimits@, the duplication census)
-- run it once per compile. The sweeps that run a program many times over
-- leave it out ('rewritePool' in "TestRewrites": every rewrite family at
-- every site, so a 250-site chain is about a thousand compiles, all held at
-- once; @Slow.BatchedPython (slow)@: the 22-draw chain enumerates 2^22
-- worlds per row in torch; @Slow.Corpus (slow)@, which runs each program's
-- rows once per config). Each of the first two alone drove its group past
-- 8 GB (docs-repo task slow-tier-memcg-oom-2026-12-06-dispatch). 'loadCorpus'
-- fails if the folder holds no program, so the rule cannot rot past a rename.
backendLimitStressor :: CorpusEntry -> Bool
backendLimitStressor e = takeFileName (takeDirectory (cePpl e)) == backendLimitsFolder

data SweepSpec = SweepSpec
  { sweepName   :: String
    -- ^ The sweep's path as @--ta '-l'@ prints it, without the main binary's
    -- @Tests.@ root (e.g. @End2End.Interpreter@, @Corpus.ValidPrograms@). Its
    -- last component is the tasty name of the sweep's node, group or single
    -- test, so no component may contain a @.@.
  , sweepTier   :: Tier
  , sweepSlow   :: SlowHeader
  , sweepSelect :: CorpusEntry -> Bool
    -- ^ Routing and eligibility, applied after 'sweepSlow'.
  , sweepNote   :: String
    -- ^ One line: what it checks, and why per program.
  }

-- | One corpus program: its @.ppl@ parsed, its @.tst@ parsed but unshaped
-- (End2EndTesting's 'End2EndTesting.shapeNeuralTestCase' is per sweep).
data CorpusEntry = CorpusEntry
  { ceName          :: String      -- ^ base name, unique across the corpus
  , cePpl           :: FilePath
  , ceTst           :: FilePath
  , ceProgram       :: Program
  , ceBackends      :: [Backend]
  , ceSlow          :: Bool
  , ceExpectFailure :: Maybe ExpectFailure
  , ceNoNormalization :: Bool      -- ^ the @no-normalization@ header line
  , ceIrContract    :: Maybe String -- ^ the @ir-contract: violated@ header line
  , ceCases         :: [TestCase]
  }

-- | Time and count accumulated by the tests under one clock.
type Clock = IORef (Int, Double)

data SweepRecord = SweepRecord
  { srSpec     :: SweepSpec
  , srEnabled  :: Bool
  , srPrograms :: Int
  , srBuild    :: Double
  , srClock    :: Clock
  }

data Corpus = Corpus
  { corpusEntries  :: [CorpusEntry]
  , corpusRegistry :: IORef [SweepRecord]
  , corpusTotal    :: Clock
  }

-- | The loader names the bypass check looks for outside this module (and
-- outside "TestCaseParser", which defines 'listCorpusPplFiles' and resolves
-- single programs by name with it).
sweepLoaderNames :: [String]
sweepLoaderNames = ["getAllTestFiles", "listCorpusPplFiles", "loadEnd2EndCases"]

-- | Every ordinary corpus @.ppl@ with its @.tst@ sibling, in directory-walk
-- order (which the Julia shards' round robin depends on).
getAllTestFiles :: IO [(FilePath, FilePath)]
getAllTestFiles = do
  pplFullPath <- listCorpusPplFiles
  let testCaseFiles = map ((++ ".tst") . (fromJust . stripExtension ".ppl")) pplFullPath
  return (zip pplFullPath testCaseFiles)

-- | Parse the whole corpus, once per test binary.
loadCorpus :: IO Corpus
loadCorpus = do
  files <- getAllTestFiles
  entries <- forM files $ \(ppl, tst) -> do
    prog <- parseProgram ppl
    t <- parseTstFile tst
    return (CorpusEntry (takeBaseName ppl) ppl tst prog (tstBackends t) (tstSlow t) (tstExpectFailure t)
                        (tstNoNormalization t) (tstIrContract t) (tstCases t))
  let stale = [ n | n <- slowForCompileCost, n `notElem` [ ceName e | e <- entries, ceSlow e ] ]
  when (not (null stale)) $
    error ("CorpusSweep.slowForCompileCost names no slow corpus program: " ++ intercalate ", " stale)
  when (not (any backendLimitStressor entries)) $
    error ("CorpusSweep.backendLimitsFolder: no corpus program lives in a folder named " ++ backendLimitsFolder)
  -- Batched admission is universal (docs-repo task batched-admission-universal):
  -- every corpus program is asserted batched eligible, so a `batched` routing
  -- token on one says nothing. Only known-issues pins name that backend.
  let routedBatched = [ ceName e | e <- entries, Batched `elem` ceBackends e ]
  when (not (null routedBatched)) $
    error ("corpus programs name `batched` in their backends: line, which only a known-issues pin may: "
           ++ intercalate ", " routedBatched)
  reg <- newIORef []
  total <- newIORef (0, 0)
  return (Corpus entries reg total)

tierEnabled :: Tier -> IO Bool
tierEnabled Default = return True
tierEnabled Slow = isJust <$> lookupEnv "NEST_SLOW_TESTS"
tierEnabled Aspirational = isJust <$> lookupEnv "NEST_ASPIRATIONAL_TESTS"

nodeName :: SweepSpec -> String
nodeName = reverse . takeWhile (/= '.') . reverse . sweepName

selectFor :: SweepSpec -> [CorpusEntry] -> [CorpusEntry]
selectFor spec = filter (\e -> slowOk (ceSlow e) && sweepSelect spec e)
  where
    slowOk slow = case sweepSlow spec of
      SkipSlow   -> not slow
      OnlySlow   -> slow
      IgnoreSlow -> True

-- | A sweep with one tasty node per selected program, grouped under the
-- sweep's node name.
corpusSweep :: Corpus -> SweepSpec -> (CorpusEntry -> TestTree) -> IO TestTree
corpusSweep c spec perProgram =
  corpusSweepAll c spec (return . testGroup (nodeName spec) . map perProgram)

-- | A sweep that builds its node from the whole selected slice at once (a
-- batch, a few aggregate properties, a single test looping over it). The
-- builder's node must carry the sweep's node name.
corpusSweepAll :: Corpus -> SweepSpec -> ([CorpusEntry] -> IO TestTree) -> IO TestTree
corpusSweepAll c spec build = do
  enabled <- tierEnabled (sweepTier spec)
  clock <- newIORef (0, 0)
  if not enabled
    then do
      register (SweepRecord spec False 0 0 clock)
      return (testGroup (nodeName spec) [])
    else do
      t0 <- getMonotonicTime
      let selected = selectFor spec (corpusEntries c)
      n <- evaluate (length selected)
      tree <- build selected
      t1 <- getMonotonicTime
      case rootName tree of
        Just r | r /= nodeName spec ->
          error ("corpusSweepAll: sweep " ++ sweepName spec ++ " built a node named " ++ show r)
        _ -> return ()
      register (SweepRecord spec True n (t1 - t0) clock)
      return (timeTree clock tree)
  where
    register r = atomicModifyIORef' (corpusRegistry c) (\rs -> (r : rs, ()))

rootName :: TestTree -> Maybe String
rootName t = case t of
  SingleTest n _       -> Just n
  TestGroup n _        -> Just n
  PlusTestOptions _ t' -> rootName t'
  _                    -> Nothing

-- | A test that adds its run time to a clock.
data Timed t = Timed Clock t

instance IsTest t => IsTest (Timed t) where
  run opts (Timed clock t) progress = do
    t0 <- getMonotonicTime
    run opts t progress `finally` do
      t1 <- getMonotonicTime
      atomicModifyIORef' clock (\(k, s) -> ((k + 1, s + (t1 - t0)), ()))
  testOptions = retag (testOptions :: Tagged t [OptionDescription])

timeTree :: Clock -> TestTree -> TestTree
timeTree clock = go
  where
    go t = case t of
      SingleTest n test   -> SingleTest n (Timed clock test)
      TestGroup n ts      -> TestGroup n (map go ts)
      PlusTestOptions f u -> PlusTestOptions f (go u)
      WithResource r f    -> WithResource r (go . f)
      AskOptions f        -> AskOptions (go . f)
      After d e u         -> After d e (go u)

-- | Clock every test of the binary's whole tree, so the report can say what
-- share of the run the sweeps are.
timeWholeRun :: Corpus -> TestTree -> TestTree
timeWholeRun c = timeTree (corpusTotal c)

-- | With @NEST_TEST_TIMELINE=<file>@, every test of the tree writes a line to
-- the file when it starts (@S <posix seconds> <path>@) and when it ends
-- (@E ...@), plus one @T@ line when the tree is built. Tasty's console output
-- is in tree order, so under @-j@ it cannot say which tests ran at once;
-- this can. @scripts/test-memory/test_memory.py timeline@ joins it with the
-- cgroup's memory samples (docs/testing.md, "Test suite memory"). Off, the
-- tree is unchanged.
timelineWholeRun :: TestTree -> IO TestTree
timelineWholeRun tree = do
  target <- lookupEnv "NEST_TEST_TIMELINE"
  case target of
    Nothing -> return tree
    Just path -> do
      h <- openFile path WriteMode
      hSetBuffering h LineBuffering
      lock <- newMVar ()
      let emit tag name = do
            t <- getPOSIXTime
            withMVar lock $ \_ ->
              hPutStrLn h (tag ++ " " ++ printf "%.3f" (realToFrac t :: Double) ++ " "
                           ++ map (\ch -> if ch == '\n' then ' ' else ch) name)
          go p t = case t of
            SingleTest n test   -> SingleTest n (Logged emit (p ++ n) test)
            TestGroup n ts      -> TestGroup n (map (go (p ++ n ++ ".")) ts)
            PlusTestOptions f u -> PlusTestOptions f (go p u)
            WithResource r f    -> WithResource r (go p . f)
            AskOptions f        -> AskOptions (go p . f)
            After d e u         -> After d e (go p u)
      emit "T" "tree-built"
      return (go "" tree)

-- | A test that reports its start and end ('timelineWholeRun').
data Logged t = Logged (String -> String -> IO ()) String t

instance IsTest t => IsTest (Logged t) where
  run opts (Logged emit name t) progress = do
    emit "S" name
    run opts t progress `finally` emit "E" name
  testOptions = retag (testOptions :: Tagged t [OptionDescription])

-- | One line per sweep that ran a test, after the tree has run. Times are
-- summed over a sweep's tests, which run in parallel, so they add up to more
-- than the wall time.
reportSweeps :: Corpus -> IO ()
reportSweeps c = do
  recs <- reverse <$> readIORef (corpusRegistry c)
  rows <- forM [ r | r <- recs, srEnabled r ] $ \r -> do
    (k, s) <- readIORef (srClock r)
    return (r, k, s)
  (totalK, totalS) <- readIORef (corpusTotal c)
  let ran = [ row | row@(_, k, _) <- rows, k > 0 ]
      off = [ sweepName (srSpec r) | r <- recs, not (srEnabled r) ]
      sweepS = sum [ s | (_, _, s) <- ran ]
      sweepK = sum [ k | (_, k, _) <- ran ]
  when (not (null ran)) $ do
    putStrLn ("Corpus sweeps -- " ++ show (length ran) ++ " ran"
              ++ (if null off then "" else ", " ++ show (length off) ++ " off (tier not enabled)")
              ++ "; test time is summed over each sweep's tests, which run in parallel")
    putStrLn "  tier          progs  tests  build s   test s  sweep"
    mapM_ (\(r, k, s) -> putStrLn (printf "  %-12s %6d %6d %8.1f %8.1f  %s"
                                    (show (sweepTier (srSpec r))) (srPrograms r) k (srBuild r) s
                                    (sweepName (srSpec r))))
          (sortOn (\(_, _, s) -> negate s) ran)
    putStrLn (printf "  all sweeps: %d tests, %.1f s of the %.1f s summed over all %d tests run (%.0f%%)"
                     sweepK sweepS totalS totalK
                     (if totalS > 0 then 100 * sweepS / totalS else 0 :: Double))
    when (not (null off)) $
      putStrLn ("  off: " ++ intercalate ", " off)

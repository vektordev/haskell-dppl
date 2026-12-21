{-# LANGUAGE RankNTypes, ScopedTypeVariables #-}
-- | Per-test HPC tick attribution in one process, for the coverage-tiering
-- tool (@scripts/coverage-tiering/coverage_tiering.py@, docs/testing.md,
-- "Coverage-informed tiering").
--
-- The main binary spends most of a minute building its tree, so running it
-- once per unit of the default tier costs hours. With
-- @NEST_COV_PER_TEST=<dir>@ (an HPC-instrumented build, run with @-j 1@) the
-- tool runs it once per shard instead, and this wrapper records what each test
-- executed: before a test it snapshots and clears the tick counters (what ran
-- since the last test: the tree build, a resource's acquisition, tasty itself)
-- into @<dir>/between-<i>/@, and after it into @<dir>/test-<i>/@, with the
-- test's path in @name@ and its run time in seconds in @time@. A lock around each test keeps the counters one
-- test's even if tests run concurrently. Files a test's subprocesses left in
-- @$NEST_COV_DIR@ (the executable's tix, the Python runtimes' line traces)
-- move into the same directory.
--
-- With @NEST_COV_ONLY=<file>@ (test paths, one per line) only the listed
-- tests run; every other test passes without running. That selects a shard
-- whose list is too long for a @-p@ argument.
--
-- A value one test forced and a later one reuses (a shared compile, a lazily
-- parsed program) counts for the first test only. The cover stays sound: a
-- tick credited to a test is one that test executes whenever it runs first.
--
-- Off (the variable unset, as in every ordinary run), the tree is unchanged.
module CoverageAttribution (coverageWholeRun) where

import Control.Concurrent.MVar (newMVar, withMVar)
import Control.Exception (finally)
import Control.Monad (forM_, unless)
import Data.IORef (atomicModifyIORef', newIORef)
import Data.List (intercalate)
import qualified Data.Set as Set
import Data.Tagged (Tagged, retag)
import GHC.Clock (getMonotonicTime)
import System.Directory (createDirectoryIfMissing, doesDirectoryExist, listDirectory, renameFile)
import System.Environment (lookupEnv)
import System.FilePath ((</>), takeFileName)
import Test.Tasty.Options (OptionDescription)
import Test.Tasty.Providers (IsTest(..), testPassed)
import Test.Tasty.Runners (TestTree(..))
import Trace.Hpc.Reflect (clearTix, examineTix)
import Trace.Hpc.Tix (Tix(..), TixModule(..))

-- | A test whose ticks are recorded on their own ('coverageWholeRun').
data Attributed t = Attributed (forall a. String -> IO a -> IO a) String t

instance IsTest t => IsTest (Attributed t) where
  run opts (Attributed around name t) progress = around name (run opts t progress)
  testOptions = retag (testOptions :: Tagged t [OptionDescription])

-- | A test left out of the shard ('coverageWholeRun', @NEST_COV_ONLY@).
newtype Skipped t = Skipped t

instance IsTest t => IsTest (Skipped t) where
  run _ _ _ = return (testPassed "not in this coverage shard")
  testOptions = retag (testOptions :: Tagged t [OptionDescription])

coverageWholeRun :: TestTree -> IO TestTree
coverageWholeRun tree = do
  target <- lookupEnv "NEST_COV_PER_TEST"
  case target of
    Nothing -> return tree
    Just dir -> do
      createDirectoryIfMissing True dir
      side <- lookupEnv "NEST_COV_DIR"
      only <- lookupEnv "NEST_COV_ONLY" >>= traverse (fmap (Set.fromList . lines) . readFile)
      counter <- newIORef (0 :: Int)
      lock <- newMVar ()
      let snapshot sub = do
            Tix ms <- examineTix
            clearTix
            let rows = [ unwords [n, show h, show k, intercalate "," (map show hit)]
                       | TixModule n h k cs <- ms
                       , let hit = [ i | (i, c) <- zip [0 :: Int ..] cs, c /= 0 ]
                       , not (null hit) ]
            strays <- case side of
              Nothing -> return []
              Just s -> do
                there <- doesDirectoryExist s
                if there then map (s </>) <$> listDirectory s else return []
            unless (null rows && null strays) $ do
              createDirectoryIfMissing True sub
              writeFile (sub </> "hs.txt") (unlines rows)
              forM_ (zip [0 :: Int ..] strays) $ \(j, f) ->
                renameFile f (sub </> (show j ++ "-" ++ takeFileName f))
          around :: forall a. String -> IO a -> IO a
          around name act = withMVar lock $ \_ -> do
            i <- atomicModifyIORef' counter (\k -> (k + 1, k))
            let here = dir </> ("test-" ++ show i)
            snapshot (dir </> ("between-" ++ show i))
            t0 <- getMonotonicTime
            act `finally` do
              t1 <- getMonotonicTime
              snapshot here
              createDirectoryIfMissing True here
              writeFile (here </> "name") name
              writeFile (here </> "time") (show (t1 - t0))
          go p t = case t of
            SingleTest n test
              | maybe True (Set.member (p ++ n)) only -> SingleTest n (Attributed around (p ++ n) test)
              | otherwise -> SingleTest n (Skipped test)
            TestGroup n ts      -> TestGroup n (map (go (p ++ n ++ ".")) ts)
            PlusTestOptions f u -> PlusTestOptions f (go p u)
            WithResource r f    -> WithResource r (go p . f)
            AskOptions f        -> AskOptions (go p . f)
            After d e u         -> After d e (go p u)
      return (go "" tree)

-- | Entry point for the @haskell-dppl-test-corpus@ test-suite: just the
-- @Corpus@ tasty group (see 'TestCorpus''s module haddock), run as its own
-- OS process/executable rather than as part of @haskell-dppl-test@'s single
-- process. Splitting it out means its full-corpus-times-eight compiled
-- footprint is reclaimed by the OS when this process exits, instead of
-- staying resident (via tasty's own TestTree retention) for whatever else
-- shares its process -- which is what drove a combined @stack test@ to an
-- OOM kill. @stack test@ still runs this test-suite automatically, as a
-- separate process from @haskell-dppl-test@.
module Main (main) where

import Test.Tasty (defaultMain)
import System.Environment (lookupEnv, setEnv)
import Data.Maybe (isNothing)
import Control.Exception (finally)
import TestCorpus (corpusTests)
import CorpusSweep (loadCorpus, timeWholeRun, timelineWholeRun, reportSweeps)
import ImpactManifest (openManifest, flushManifest, fullTestsRequested)
import CompileStore (newCompileRegistry, flushCompileRegistry, verifyCompileRegistry, compileDigestCacheFile)
import TestCompileCost (newCostRun, finishCostRun)

main :: IO ()
main = do
  -- Mirrors Spec.hs's own default: quiet-on-success unless overridden.
  hideSuccesses <- lookupEnv "TASTY_HIDE_SUCCESSES"
  if isNothing hideSuccesses then setEnv "TASTY_HIDE_SUCCESSES" "true" else return ()
  -- The impact-analysis manifest (ImpactManifest) of this binary's keyed
  -- sweeps. It is its own file, not the main binary's: the two processes may
  -- run at once, and each writes its manifest back whole.
  manifest <- fullTestsRequested >>= openManifest corpusManifestFile
  corpus <- loadCorpus
  -- The compile-cost ledger's run state: its report and, in update mode, the
  -- ledger rewrite happen once, after the tree has run (TestCompileCost).
  costRun <- newCostRun
  -- The compile digests the keyed sweeps read persist in this binary's own
  -- cache file (CompileStore's DigestCache), for the same reason.
  compiles <- newCompileRegistry (compileDigestCacheFile "-corpus")
  tree <- corpusTests compiles corpus manifest costRun
  -- The per-sweep cost table (CorpusSweep), printed once the tree has run.
  flip finally (flushManifest manifest >> flushCompileRegistry compiles >> reportSweeps corpus >> finishCostRun costRun >> verifyCompileRegistry compiles) $ defaultMain =<< timelineWholeRun (timeWholeRun corpus tree)

-- | Beside 'ImpactManifest.manifestFile', under @.stack-work@.
corpusManifestFile :: FilePath
corpusManifestFile = ".stack-work/nest-impact-manifest-corpus"

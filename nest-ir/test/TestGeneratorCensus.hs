-- | The IR fuzz generator's census, the half whose reference is the generator
-- alone (design @ir-self-contained-test-suite@, S3): the construct list the
-- impact analysis certifies by ('SPLL.TestKit.Census.certifiedConstructs')
-- is exactly what the generator's fixed-seed sample reaches. The other half
-- (which corpus constructs the generator misses) needs the compiler and stays
-- in the frontend's @BackendCoverage.irGeneratorCoverageTests@.
module TestGeneratorCensus (generatorCensusTests) where

import Data.List (nub, sort, (\\))
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, assertFailure)

import SPLL.TestKit.Census (certifiedConstructs)
import SPLL.TestKit.IRFuzz (irGeneratorConstructs)

generatorCensusTests :: TestTree
generatorCensusTests = testGroup "IRGeneratorCensus"
  [ testCase "certifiedConstructs is exactly what the IR generator reaches" $ do
      -- M2 of impact analysis (SPLL.TestKit.Census): a corpus program whose
      -- census lies in this list has no per-program Python or Julia check.
      let reached = sort (nub irGeneratorConstructs)
          listed = sort (nub certifiedConstructs)
          missing = reached \\ listed
          stale = listed \\ reached
      if null missing && null stale then return () else assertFailure $ unlines $
        [ "certifiedConstructs is out of date." ]
        ++ (if null missing then [] else "Reached by the IR generator, not listed (add them):" : map ("  " ++) missing)
        ++ (if null stale then [] else "Listed, but the IR generator no longer reaches them (remove them):" : map ("  " ++) stale)
  ]

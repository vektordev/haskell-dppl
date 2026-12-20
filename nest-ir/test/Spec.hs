module Main (main) where

import Test.Tasty (defaultMain, testGroup)
import TestIRTypeCheck (irTypeCheckTests)
import TestPResult (presultTests)
import TestSerialize (serializeTests)
import TestTestKit (testKitTests)
import TestRuntimeNames (runtimeNameTests)
import TestSamplingPrimitives (samplingPrimitiveTests)
import SPLL.TestKit.IRFuzz (irFuzzGeneratorTests)
import TestGeneratorCensus (generatorCensusTests)
import TestFixtures (fixtureTests)
import TestPythonPrelude (pythonPreludeTests)
import TestIRBackendsAgree (slowIRBackendsAgreeTests)
import TestOptimizerFold (optimizerFoldTests)

main :: IO ()
main = do
  slow <- slowIRBackendsAgreeTests
  defaultMain (testGroup "nest-ir" [irTypeCheckTests, presultTests, serializeTests, testKitTests, runtimeNameTests, samplingPrimitiveTests, irFuzzGeneratorTests, generatorCensusTests, fixtureTests, pythonPreludeTests, optimizerFoldTests, slow])

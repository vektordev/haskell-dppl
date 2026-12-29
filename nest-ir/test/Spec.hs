module Main (main) where

import Test.Tasty (defaultMain, testGroup)
import TestIRTypeCheck (irTypeCheckTests)
import TestPResult (presultTests)
import TestSerialize (serializeTests)
import TestTestKit (testKitTests)
import TestTorchWorker (torchWorkerTests)
import TestRuntimeNames (runtimeNameTests)
import TestSamplingPrimitives (samplingPrimitiveTests)
import SPLL.TestKit.IRFuzz (irFuzzGeneratorTests)
import TestGeneratorCensus (generatorCensusTests)
import TestFixtures (fixtureTests, rankTwoInputTests)
import TestPythonPrelude (pythonPreludeTests)
import TestIRBackendsAgree (slowIRBackendsAgreeTests)
import TestOptimizerCost (optimizerCostTests)
import TestOptimizerFold (optimizerFoldTests)
import TestOptimizerCapture (optimizerCaptureTests)

main :: IO ()
main = do
  slow <- slowIRBackendsAgreeTests
  defaultMain (testGroup "nest-ir" [irTypeCheckTests, presultTests, serializeTests, testKitTests, torchWorkerTests, runtimeNameTests, samplingPrimitiveTests, irFuzzGeneratorTests, generatorCensusTests, fixtureTests, rankTwoInputTests, pythonPreludeTests, optimizerFoldTests, optimizerCaptureTests, optimizerCostTests, slow])

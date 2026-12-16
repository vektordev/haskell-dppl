module Main (main) where

import Test.Tasty (defaultMain, testGroup)
import TestIRTypeCheck (irTypeCheckTests)
import TestPResult (presultTests)
import TestTestKit (testKitTests)

main :: IO ()
main = defaultMain (testGroup "nest-ir" [irTypeCheckTests, presultTests, testKitTests])

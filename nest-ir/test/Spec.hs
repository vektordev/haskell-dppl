module Main (main) where

import Test.Tasty (defaultMain, testGroup)
import TestIRTypeCheck (irTypeCheckTests)
import TestPResult (presultTests)

main :: IO ()
main = defaultMain (testGroup "nest-ir" [irTypeCheckTests, presultTests])

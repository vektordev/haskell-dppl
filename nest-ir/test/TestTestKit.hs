module TestTestKit (testKitTests) where

-- The pure half of @nest-ir:testkit@ (design ir-self-contained-test-suite,
-- S2): reading a driver's output lines back, and when two answers agree.
-- The process half (running a batch on a backend) is exercised by every
-- agreement property that uses it.

import SPLL.TestKit.Answer
import SPLL.TestKit.Runner (answerLookup)

import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, assertEqual, assertBool)

testKitTests :: TestTree
testKitTests = testGroup "TestKit"
  [ testCase "parseAnswerLine reads every kind of driver line" $ do
      assertEqual "R" (Just (0, Just 1, Answered 0.5 0 False)) (parseAnswerLine "R 0 1 0.5 0 False")
      assertEqual "V" (Just (2, Just 0, AnsweredVec [Just 1.0, Just 2.5])) (parseAnswerLine "V 2 0 1.0 2.5")
      assertEqual "S" (Just (1, Just 3, Sampled ["t", "f1.0", "b1"])) (parseAnswerLine "S 1 3 t f1.0 b1")
      assertEqual "E" (Just (0, Just 2, Raised "ValueError: bad thing")) (parseAnswerLine "E 0 2 ValueError: bad thing")
      assertEqual "L" (Just (4, Nothing, Raised "module did not load: SyntaxError: x")) (parseAnswerLine "L 4 SyntaxError: x")
      assertEqual "noise" Nothing (parseAnswerLine "something else")
  , testCase "a dim that is not an integer is a raise, not a number (task presult-dim-as-int)" $
      assertEqual "" (Just (0, Just 0, Raised "the dim is not an integer: 0.0")) (parseAnswerLine "R 0 0 0.5 0.0 false")
  , testCase "readNum reads Python's and Julia's float reprs" $ do
      assertEqual "1e-05" (Just 1e-5) (readNum "1e-05")
      assertEqual "1.5e+10" (Just 1.5e10) (readNum "1.5e+10")
      assertEqual "Inf" (Just (1 / 0)) (readNum "Inf")
      assertEqual "-inf" (Just (-1 / 0)) (readNum "-inf")
      assertBool "nan" (maybe False isNaN (readNum "NaN"))
  , testCase "probAgrees: NaN only with NaN, infinities exactly, relative above 1" $ do
      assertBool "nan" (probAgrees (0 / 0) (0 / 0))
      assertBool "nan vs 0" (not (probAgrees (0 / 0) 0))
      assertBool "inf" (probAgrees (1 / 0) (1 / 0))
      assertBool "inf vs -inf" (not (probAgrees (1 / 0) (-1 / 0)))
      assertBool "relative" (probAgrees 1e4 (1e4 + 0.5))
      assertBool "absolute below 1" (not (probAgrees 0.5 0.501))
  , testCase "answersAgree compares the dim and the impossibility flag exactly, and skips Nothing slots" $ do
      assertBool "dim" (not (answersAgree (Answered 0.5 0 False) (Answered 0.5 1 False)))
      assertBool "flag" (not (answersAgree (Answered 0 0 True) (Answered 0 0 False)))
      assertBool "slot" (answersAgree (AnsweredVec [Nothing, Just 1]) (AnsweredVec [Just 7, Just 1]))
  , testCase "answerLookup: a module that did not load answers every query with that" $ do
      let out = ["L 0 boom", "E 0 0 UndefVarError: Prog0", "R 1 0 0.25 0 false"]
          look = answerLookup "julia" "tail" out
      assertEqual "load error first" (Raised "module did not load: boom") (look 0 0)
      assertEqual "other case" (Answered 0.25 0 False) (look 1 0)
      assertEqual "missing line" (Raised "no answer from the julia process; stderr: tail") (look 1 1)
  ]

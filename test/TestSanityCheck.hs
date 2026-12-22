-- | The @sanity-check@ command: the lifted invariants (the groups "judgements" and
-- "every check", docs-repo task sanity-check-command-lifted-invariants), and check
-- 1, samples against the density
-- ("SPLL.SanityCheck.SampleDensity", "SPLL.SanityCheck"; docs-repo task
-- sanity-check-command-samples-match-density). The closed-form cases and what they
-- must show come from the design's prototype
-- (@prototypes/sanity-check-command/smooth_check_sim.py@ in the docs repo). Seeds
-- are fixed, so a case is as reproducible as any other test.
module TestSanityCheck (sanityCheckTests) where

import Control.Concurrent (threadDelay)
import Control.Exception (ErrorCall(..), toException, try)
import Control.Monad (forever)
import Data.List (isInfixOf, unfoldr)
import System.Mem (performMajorGC)
import System.Timeout (timeout)
import System.Random (StdGen, mkStdGen, random, randomR, split)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertBool, assertEqual, assertFailure, testCase)
import Text.Printf (printf)

import SPLL.CompileCap (HeapLimitExceeded(..), PointCap(..), withHeapLimit)
import SPLL.CompilerConfig (CompilerConfig(..), defaultCompilerConfig)
import SPLL.IntermediateRepresentation (IREnv(..), IRExpr(..), IRFunGroup(..), IRValue, Operand(..))
import SPLL.IR.PResult (ResultField(..), ResultLayout(..), packFields)
import SPLL.IR.Value (GenericMultiValue(..), GenericValue(..), constructVList)
import SPLL.IRTypeCheck (CheckedIR, passOver)
import SPLL.Lang.Types (CompilerError, Program)
import SPLL.Parser (tryParseProgram)
import SPLL.PartitionPlan (PartitionPlan(..))
import SPLL.Prelude (StageSnapshot(..), StageValue(..), compile, compileStagesChecked)
import SPLL.SanityCheck
import SPLL.SanityCheck.Admission
  ( AdmissionOpts(..), AdmissionReport(..), admissionCheck, admissionReport, admissionVerdicts, renderViolation, violations )
import qualified SPLL.SanityCheck.Admission as Admission
import SPLL.SanityCheck.Invariants
import SPLL.SanityCheck.SampleDensity
import SPLL.Typing.RType (RType(..))

sanityCheckTests :: TestTree
sanityCheckTests = testGroup "SanityCheck"
  [ testGroup "closed-form densities"
      [ testCase (name ++ ", " ++ show d ++ "-D") $ matchAfter [2000, 8000] (subject d) >>= verdict
      | (name, subject, verdict) <-
          [ ("normal", continuous normals (normal 1), high)
          , ("uniform", continuous uniforms unitCube, high)
          , ("mixture", continuous mixtureDraw (mixture 0.5), high)
          , ("wrong sigma", continuous normals (normal 1.2), low)
          , ("density 1.1 times too high", continuous normals (\xs -> 1.1 * normal 1 xs), low)
          , ("wrong mixture weights", continuous mixtureDraw (mixture 0.6), low) ]
      , d <- [1, 4, 8] ]
  , testGroup "density doubled on a 5% tail"
      [ testCase (show d ++ "-D") $ matchAfter ns (continuous normals doubledTail d) >>= low
      | (d, ns) <- [(1, [2000, 8000]), (8, [2000, 32000])] ]
  , testGroup "two scales in one density" $
      -- A uniform point rarely lands in the narrow part, which may hold most of a box.
      [ testCase (printf "correct: %g at %g, the rest at %g" w narrow wide) $ do
          ms <- mapM (\seed -> map scMatch <$> checkRounds (twoScales w narrow wide w) seed [500, 2000, 8000]) [1 .. 6]
          assertBool (show ms) (minimum (concat ms) > 0.2 && minimum (map last ms) > 0.5)
      | (w, narrow, wide) <- [(0.9, 0.01, 100), (0.9, 0.01, 10), (0.5, 1e-4, 1), (0.5, 1e-6, 1)] ]
      ++
      [ testCase "the narrow part's weight is wrong" $
          matchAfter [2000, 8000] (twoScales 0.5 1e-4 1 0.6) >>= low
      , testCase "the narrow part is only in the density" $
          matchAfter [2000, 8000] (twoScales 0 1e-4 1 0.3) >>= low ]
  , testGroup "points left out" $
      let uneven = "the density over its box is too uneven to average"
          judged sc = length [ () | PointResult { prEvidence = Right _ } <- scPoints sc ]
          -- A tenth of the mass at sd 1e-4, which the uniform points of a box miss.
          narrowRun = last <$> checkRounds (twoScales 0.1 1e-4 1 0.1) 100 [500, 2000]
          report sc = renderSanityReport (SanityReport [] [] (Right sc) [] Nothing)
      in [ testCase "a box whose draws show mass that its points missed is left out" $ do
             sc <- narrowRun
             assertEqual "left out" [(uneven, length (scPoints sc))] (leftOut sc)
             assertEqual "P(match)" 0.5 (scMatch sc)
         , testCase "an even density over a box is judged" $ do
             sc <- last <$> checkRounds (continuous normals (normal 1) 4) 100 [500, 2000]
             assertEqual "left out" [] (leftOut sc)
             assertBool "no gap to report" (not ("left out" `isInfixOf` report sc))
         , testCase "the report counts them by reason, also without any evidence" $ do
             sc <- narrowRun
             let n = show (length (scPoints sc))
                 text = report sc
             assertBool text (all (`isInfixOf` text)
               [ "no evidence", "P(match) = 50.0%", n ++ " of " ++ n ++ " test points left out", n ++ ": " ++ uneven ])
         , testCase "each reason has its own count, the commonest first" $ do
             sc <- narrowRun
             let point why = PointResult (VFloat 0) (FullDensity 1) (Left why)
                 mixed = sc { scPoints = map point ["rare", "wide", "wide"]
                                ++ [ PointResult (VFloat 0) (FullDensity 1) (Right (Evidence 0 1 0)) ] }
                 text = report mixed
             assertEqual "counts" [("wide", 2), ("rare", 1)] (leftOut mixed)
             assertEqual "judged" 1 (judged mixed)
             assertBool text (all (`isInfixOf` text) ["1 test points judged", "3 of 4 test points left out", "2: wide; 1: rare"])
         , testCase "without a test point the report says why" $ do
             sc <- narrowRun
             let text = report sc { scRounds = 0, scPoints = [] }
             assertBool text ("no round of draws finished" `isInfixOf` text)
         ]
  , testGroup "mixed distributions"
      [ testCase "a point mass inside a box is not part of its density" $
          matchAfter rounds (Subject atomOrNormal (atomOrNormalDensity 0.3)) >>= high
      , testCase "a wrong point mass is a mismatch" $
          matchAfter rounds (Subject atomOrNormal (atomOrNormalDensity 0.4)) >>= low
      , testCase "a sampler stuck at one value of a claimed density is a mismatch" $
          matchAfter rounds (Subject (const (VFloat 0.5)) (float (\x -> (normal 1 [x], 1)))) >>= low
      , testCase "a density reported as a mass is a mismatch" $
          matchAfter rounds (Subject (VFloat . head . normals 1) (float (\x -> (normal 1 [x], 0)))) >>= low
      , testCase "many rare values are no evidence, rather than a mismatch" $
          -- 5 fresh draws are due at each. Judging the ones that were hit often
          -- would make this correct program look wrong.
          mapM_ (\seed -> do
            sc <- last <$> checkRounds (Subject (VInt . fst . randomR (1, 400)) (const (Right (1 / 400, 0)))) seed [500, 2000]
            assertEqual "P(match)" 0.5 (scMatch sc)) [1 .. 5]
      , testCase "a manifold is counted and not judged" $ do
          sc <- last <$> checkRounds onLine 1 [500]
          assertEqual "all draws" (drawsMade (scCounts sc)) (drawsOnManifold (scCounts sc))
          assertEqual "P(match)" 0.5 (scMatch sc)
      , testCase "a raising sampler is counted, and its mass is missing from the rest" $ do
          sc <- last <$> checkRounds failing 1 [500, 2000]
          assertBool (show (scCounts sc)) (drawsRaised (scCounts sc) > 0)
          assertEqual "message" (Just "no sample") (firstRaise (scCounts sc))
          assertBool (show (scMatch sc)) (scMatch sc > 0.5)
      , testCase "infinities are discrete values" $
          matchAfter rounds (Subject (\g -> VFloat (if coin 0.5 g then 1 / 0 else -1 / 0)) (const (Right (0.5, 0)))) >>= high
      ]
  , testGroup "combining test points"
      [ testCase "no points, or points that cannot tell, leave 50%" $ do
          close 0.5 (combine 0 [])
          close 0.5 (combine 20 (replicate 20 0))
          close 0.5 (pointMatch (Evidence 0 1 0))
      , testCase "many good points add up instead of multiplying down" $
          assertBool "100 points, each three times likelier right" (combine 100 (replicate 100 (log (1 / 3))) > 0.95)
      , testCase "one very bad point among many is enough" $
          assertBool "one point at 1e8 to 1" (combine 100 (18 : replicate 99 0) < 0.01)
      , testCase "points that share all their draws count once" $
          close (combine 1 [-3]) (combine 1 [-3, -3])
      , testCase "two values of a coin are one independent point, so P(match) stays below 2/3" $ do
          m <- matchAfter [2000, 8000] (Subject (VBool . coin 0.3) (\v -> Right (if v == VBool True then 0.3 else 0.7, 0)))
          assertBool (show m) (m > 0.6 && m < 2 / 3)
      ]
  , testGroup "the variance of a box's computed probability"
      [ testCase "an even density over many points" $ close 0 (massVariance (Average 1000 2 1) 2)
      , testCase "few effective points count for less than their variance says" $
          -- 20 effective points: 0.049, and five times that on top.
          close (0.049 * 6) (massVariance (Average 1000 2 50) 2)
      , testCase "the draws show narrow mass that the points missed" $
          close (0.049 * 6) (massVariance (Average 1000 2 1) 100)
      , testCase "a density wrong by a factor is no less certain" $
          close (massVariance (Average 1000 2 3) 6) (massVariance (Average 1000 20 3) 60)
      ]
  , testGroup "programs"
      [ testCase "a compiled program matches itself" $ do
          s <- subjectOf "main = if Uniform < 0.4 then left (Uniform < 0.3) else right (Normal, Uniform * 2.0)"
          matchAfter [500, 2000] s >>= high
      , testCase "a compiled program does not match another's density" $ do
          a <- subjectOf "main = (Normal, Uniform < 0.3)"
          b <- subjectOf "main = (Normal * 1.2, Uniform < 0.3)"
          matchAfter [2000, 8000] a { subjectDensity = subjectDensity b } >>= low
      , testCase "a per-value program is judged by its density" $ do
          let src = "gen = (if Uniform < 0.5 then 1 else 2, Uniform < 0.3)\nmain :: (Enumerated Int, Bool)\nmain = gen"
          r <- check 1 src
          assertBool (renderSanityReport r) (not (sanityFailed r) && "worst point" `isInfixOf` renderSanityReport r)
          a <- subjectOf src
          b <- subjectOf "main = (if Uniform < 0.6 then 1 else 2, Uniform < 0.3)"
          matchAfter [500, 2000] a >>= high
          matchAfter [2000, 8000] b { subjectDensity = subjectDensity a } >>= low
      , testCase "parameters are drawn by their types, a Symbol as a mock network" $ do
          p <- parsed "neural net :: (Symbol -> Int) of [0, 1, 2]\nmain s x = (net s, x + Normal)"
          case mainArguments p (mkStdGen 1) of
            Right [VTuple (VInt 0) (VInt _), VFloat _] -> return ()
            other -> assertFailure (show other)
      , testCase "a neural program is checked on its mock network" $ do
          r <- check 1 "neural net :: (Symbol -> Int) of [0, 1, 2]\nmain s = net s + net s"
          assertBool (renderSanityReport r) (not (sanityFailed r) && "worst point" `isInfixOf` renderSanityReport r)
      , testCase "a shaped input's mock is made a distribution first" $ do
          -- The mock's logits at input v are [v, 1.0], which only sum to 1 at 0.
          r <- check 1 "neural net :: (Float -> Int) of [0, 1]\nmain x = net (x + 1.0)"
          assertBool (renderSanityReport r) (not (sanityFailed r))
          let plan = TuplePlan (Discretes TInt (MultiDiscretes [VInt 0, VInt 1])) Continuous
          assertEqual "repaired" [0.75, 0.25, -2, 1.1] (validLogits plan [-3, 1, -2, -1])
          assertEqual "left alone" [0.75, 0.25, -2, 1] (validLogits plan [0.75, 0.25, -2, 1])
      , testCase "a program without a density fails, with the reason" $ do
          r <- check 1 "main = Uniform + Normal"
          assertBool (renderSanityReport r) (sanityFailed r && "NOT RUN" `isInfixOf` renderSanityReport r)
      ]
  , judgementTests
  , everyCheckTests
  , plantedFaultTests
  , admissionTests
  , limitTests
  ]
  where
    rounds = [500, 2000]
    high, low :: Double -> Assertion
    high m = assertBool ("expected a match, got P(match) = " ++ show m) (m > 0.6)
    low m = assertBool ("expected a mismatch, got P(match) = " ++ show m) (m < matchThreshold)
    close a b = assertBool (show a ++ " /= " ++ show b) (abs (a - b) < 1e-9)
    check seconds src = parsed src >>= sanityCheck (testOpts defaultCompilerConfig) { soSeconds = seconds }

-- | The heap limit reads the whole process's heap, and here that is the test suite's.
testOpts :: CompilerConfig -> SanityOpts
testOpts conf = (defaultSanityOpts conf) { soSeconds = 1, soHeapBytes = 10 ^ (15 :: Int) }

matchAfter :: [Int] -> Subject -> IO Double
matchAfter ns s = scMatch . last <$> checkRounds s 100 ns

parsed :: String -> IO Program
parsed src = either (assertFailure . show) return (tryParseProgram "<sanity>" src)

subjectOf :: String -> IO Subject
subjectOf src = do
  p <- parsed src
  either assertFailure (\env -> return (programSubject p env [])) (compile defaultCompilerConfig p)

-- | Each shared judgement, on an answer that keeps it and one that breaks it.
judgementTests :: TestTree
judgementTests = testGroup "judgements"
  [ testCase "the same answer: probability and dimension" $ do
      holds (sameAnswer configTolerance (result 0.5 1) (result (0.5 + 1e-8) 1))
      broken (sameAnswer configTolerance (result 0.5 1) (result 0.501 1))
      broken (sameAnswer configTolerance (result 0.5 1) (result 0.5 0))
      broken (sameAnswer configTolerance (result 0.5 1) (VFloat 0.5))
  , testCase "a density is compared relatively at any size, down to where a Double loses digits" $ do
      holds (sameAnswer configTolerance (result 1e-30 9) (result (1e-30 * (1 + 1e-8)) 9))
      broken (sameAnswer configTolerance (result 1e-30 9) (result 2e-30 9))
      broken (sameAnswer configTolerance (result 1e-30 9) (result 5e-10 9))
      broken (sameAnswer configTolerance (result 1e-10 9) (result 0 9))
      holds (sameAnswer configTolerance (result 1e-310 9) (result 0 9))
      broken (logMatchesLinear configTolerance (1e-12, 9) (result (log 5e-10) 9))
      broken (countingChangesNothing configTolerance (1e-12, 9) (counted 9e-10 9))
      broken (neverInflates (result 1e-30 9) (result 9e-10 9))
      holds (neverInflates (result 9e-10 9) (result 1e-30 9))
      let element p q = perValueProblems configTolerance configTolerance (const (Right (result p 9))) [] VAny
                                         (PerValueAnswer [q] [9] [False] [VInt 0])
      assertEqual "per value, equal" [] (element 1e-30 1e-30)
      assertEqual "per value, the element and the sum" 2 (length (element 1e-30 1e-12))
  , testCase "a probability is compared absolutely too, for the rounding of 1 - p" $ do
      holds (sameAnswer configTolerance (result 1.1e-16 0) (result 0 0))
      holds (neverInflates (result 0 0) (result 1.1e-16 0))
      broken (sameAnswer configTolerance (result 1e-8 0) (result 0 0))
      broken (neverInflates (result 0 0) (result 1e-8 0))
  , testCase "infinity is close to nothing else" $ do
      broken (sameAnswer configTolerance (result (1 / 0) 1) (result 2 1))
      broken (neverInflates (result 2 1) (result (1 / 0) 1))
      holds (sameAnswer configTolerance (result (1 / 0) 1) (result (1 / 0) 1))
  , testCase "answers that agree whatever they are" $ do
      let small = tooSmall configTolerance
      assertBool "two zeros, two infinities, two that have lost their digits"
        (small 9 0 0 && small 9 (1 / 0) (1 / 0) && small 9 1e-310 0 && small 0 1e-17 0)
      assertBool "but not these" (not (small 9 1e-30 1e-30 || small 9 0 1e-30 || small 0 0.5 0.5 || small 9 (1 / 0) 1))
  , testCase "what linear space can lose: logs a Double cannot hold, and moderate ones of many dimensions" $ do
      assertBool "lost" (outsideLinear (-800) 1 && outsideLinear 710 0 && outsideLinear (-50) 60)
      assertBool "not lost" (not (outsideLinear (-50) 3 || outsideLinear (log 0.3) 0 || outsideLinear (-1 / 0) 60 || outsideLinear (0 / 0) 60))
  , testCase "a cumulative probability is one" $ do
      holds (cumulativeProblem (result 0 0)) >> holds (cumulativeProblem (result 1 0))
      broken (cumulativeProblem (result (0 / 0) 0)) >> broken (cumulativeProblem (result 1.01 0)) >> broken (cumulativeProblem (result (-0.1) 0))
  , testCase "log space: the exponential is the linear answer, and a zero has no dimension" $ do
      holds (logMatchesLinear configTolerance (0.25, 1) (result (log 0.25) 1))
      holds (logMatchesLinear configTolerance (0, 1) (result (-1 / 0) 0))
      broken (logMatchesLinear configTolerance (0.25, 1) (result 0.25 1))
  , testCase "topK is a lower bound at its dimension, and may only raise the dimension" $ do
      holds (neverInflates (result 0.5 0) (result 0.4 0))
      holds (neverInflates (result 0.05 0) (result 0.95 1))
      broken (neverInflates (result 0.5 0) (result 0.6 0))
      broken (neverInflates (result 0.5 1) (result 0.4 0))
  , testCase "branch counting: the count is there, and nothing else has changed" $ do
      holds (countingChangesNothing configTolerance (0.5, 1) (counted 0.5 1))
      broken (countingChangesNothing configTolerance (0.5, 1) (counted 0.6 1))
      broken (countingChangesNothing configTolerance (0.5, 1) (result 0.5 1))
  , testCase "P(ANY)" $ holds (anyIsOne (result 1 0)) >> broken (anyIsOne (result 0.99 0))
  , testCase "a raising draw, one without a density, and one whose density raises" $ do
      let survey s = surveyDraws 60 s 1 50
          drawnBut density = Subject (VFloat . head . normals 1) density
      good <- survey (drawnBut (float (\x -> (normal 1 [x], 1))))
      holds (raisedProblem False good) >> holds (supportProblem good)
      raising <- survey failing
      broken (raisedProblem False raising) >> holds (raisedProblem True raising)
      zeros <- survey (drawnBut (float (\x -> (if x > 1 then 0 else 1, 1))))
      broken (supportProblem zeros)
      -- For log space to judge: they can be drawn again.
      holds (logSupportProblem zeros)
      assertBool (show zeros) (drawsOutOfRange zeros > 0 && drawsNoDensity zeros == 0)
      assertBool "drawn again" (and [ x > 1 | g <- outOfRangeSeeds zeros, x <- normals 1 g ])
      assertEqual "each" (drawsOutOfRange zeros) (length (outOfRangeSeeds zeros))
      survey (drawnBut (const (error "no density"))) >>= broken . supportProblem
      survey (drawnBut (const (Left "no density"))) >>= broken . supportProblem
  , testCase "a draw cut short: what it was waiting for" $ do
      let phase s = fmap pendingPhase . drawPending <$> surveyDraws 0.2 s 1 5
      phase (Subject (VFloat . head . normals 1) (const (Right (endless 1, 1)))) >>= assertEqual "density" (Just AskingDensity)
      phase (Subject (const (VFloat (endless 1))) (const (Right (1, 1)))) >>= assertEqual "sampler" (Just Sampling)
      phase (Subject (VFloat . head . normals 1) (const (Right (1, 1)))) >>= assertEqual "neither" Nothing
  , testCase "masses sum to one: too much is wrong at once, too little once nothing new turns up" $ do
      let ledger = foldl (\ml (v, p) -> case addToLedger (VInt v) (Right (p, 0)) ml of
                                Right (LedgerOn ml') -> ml'
                                _ -> error "not a mass") emptyLedger
      broken (ledgerProblem 0.01 (ledger [(1, 0.6), (2, 0.6)]))
      holds (ledgerProblem 0.01 (ledger [(1, 0.6)]))
      holds (ledgerProblem 0.01 (ledger ((2, 0.3) : replicate 5 (1, 0.6))))
      broken (ledgerProblem 0.01 (ledger ((2, 0.3) : replicate 500 (1, 0.6))))
      holds (ledgerProblem 0.01 (ledger ((2, 0.4) : replicate 500 (1, 0.6))))
      assertEqual "0.1 + 0.2 and 0.3 are one value" 1 $ ledgerSize $
        foldl (\ml x -> case addToLedger (VFloat x) (Right (1, 0)) ml of { Right (LedgerOn ml') -> ml'; _ -> ml }) emptyLedger [0.1 + 0.2, 0.3]
      case addToLedger (VFloat 1) (Right (1, 1)) emptyLedger of
        Right NotDiscrete -> return ()
        _ -> assertFailure "a density is no mass"
  , testCase "a per-value vector: an element that is off, and a sum that is" $ do
      let vector ps = PerValueAnswer ps (map (const 0) ps) (map (const False) ps) (zipWith (const . VInt) [0 ..] ps)
          -- P(ANY) is 0.9 here.
          point v = Right (case v of { VInt 0 -> result 0.4 0; VInt _ -> result 0.5 0; _ -> result 0.9 0 })
          problems = perValueProblems configTolerance configTolerance point [] VAny . vector
      assertEqual "agrees" [] (problems [0.4, 0.5])
      assertEqual "an element, and with it the sum" 2 (length (problems [0.4, 0.6]))
      assertEqual "a value left out" 1 (length (problems [0.4]))
  ]
  where
    holds = assertEqual "should hold" Nothing
    broken v = assertBool "should be broken" (v /= Nothing)
    result p d = VTuple (VFloat p) (VTuple (VInt d) (VBool False))
    counted p d = VTuple (VFloat p) (VTuple (VInt d) (VTuple (VFloat 3) (VBool False)))

-- | The checks in the command: all of them run, and a violation of one fails it.
everyCheckTests :: TestTree
everyCheckTests = testGroup "every check"
  [ testCase "a correct program passes them all, the ones of its features included" $ do
      r <- run id "neural net :: (Symbol -> Int) of [0, 1, 2]\n\
                  \main :: Symbol -> (Enumerated Int, Bool)\n\
                  \main s = draw k = net s in (k, if k == 1 then Uniform < 0.2 else Uniform < 0.7)"
      assertEqual "made" [minBound .. maxBound] (map fst (srChecks r))
      sequence_ [ assertBool (show (c, o)) (case o of { Held _ -> True; _ -> False }) | (c, o) <- srChecks r ]
      assertBool (renderSanityReport r) (not (sanityFailed r))
  , testCase "the checks of a feature are left out without it" $ do
      r <- check' defaultCompilerConfig id "main = Uniform < 0.3"
      assertEqual "made" [SameUnoptimized .. ContractHolds] (map fst (srChecks r))
  , testCase "check 4: a compile that runs into its cap" $ do
      r <- run (\o -> o { soCompileCap = PointCap 60 100000 }) "main = Uniform < 0.3"
      fails r [CompileCaps]
  , testCase "checks 6 and 8: a program that raises, unless it may" $ do
      let src = "main = head (if Uniform < 0.5 then [] else [Uniform < 0.3])"
      r <- run id src
      fails r [SamplerNeverRaises, SumsToOne]
      r' <- run (\o -> o { soMayFail = True }) src
      assertBool (renderSanityReport r') (not (sanityFailed r'))
  , testCase "check 10: a compiler that refuses a query type it admitted, unless it is not asked for" $ do
      -- An ADT has no cumulative distribution yet (docs task adt-structural-cdf-order).
      -- When it does, take another program of TestFuzz.knownOverPromises.
      let src = "data Hue = Red | Green\nmain = if Uniform < 0.5 then Red else Green"
      r <- run id src
      fails r [AdmissionHolds]
      r' <- check' featureConfig { noIntegrate = True } id src
      assertBool (renderSanityReport r') (not (sanityFailed r'))
  , testCase "check 10: a helper that is partial at the argument made up for it is no crash" $ do
      let src = "data Obj = Nil | Obj size :: Int\n\
                \big :: Obj -> Bool\n\
                \big o = size o == 1\n\
                \main = if Uniform < 0.3 then big (Obj 1) else False"
      r <- run id src
      assertBool (renderSanityReport r) (not (sanityFailed r))
  , testCase "a failed check fails the command, whatever check 1 says" $ do
      r <- run id "main = Uniform < 0.3"
      sequence_ [ assertBool (show c) (sanityFailed r { srChecks = [ (c', if c' == c then Failed ["x"] else o) | (c', o) <- srChecks r ] })
                | (c, _) <- srChecks r ]
      assertBool "incomplete" (sanityStatus r { srIncomplete = Just "x" } == Incomplete)
      assertBool "not checked is no failure" (not (sanityFailed r { srChecks = [ (c, NotChecked "x") | (c, _) <- srChecks r ] }))
  , testCase "a density that does not finish: nothing is ok on its account, and the run is incomplete" $ do
      r <- check' defaultCompilerConfig id "g n = if Uniform < 0.5 then n else g (n + 1)\nmain = g 0"
      assertEqual (renderSanityReport r) Incomplete (sanityStatus r)
      sequence_ [ case outcomeOf c r of
                    Just (NotChecked why) | "the density" `isInfixOf` why -> return ()
                    o -> assertFailure (show (c, o))
                | c <- [SameUnoptimized, SamplesInSupport, SumsToOne, LogSpaceMatches, AdmissionHolds] ]
      case outcomeOf SamplerNeverRaises r of { Just (Held _) -> return (); o -> assertFailure (show o) }
  , testCase "a sampler that does not finish is named as such" $ do
      r <- check' defaultCompilerConfig id "f x = f (x + 1.0)\nmain = if (f 1.0) > 2.0 then 1.0 else 2.0"
      assertEqual (renderSanityReport r) Incomplete (sanityStatus r)
      sequence_ [ case outcomeOf c r of
                    Just (NotChecked why) | "the sampler" `isInfixOf` why -> return ()
                    o -> assertFailure (show (c, o))
                | c <- [SameUnoptimized, SamplesInSupport, SamplerNeverRaises, SumsToOne, LogSpaceMatches, AdmissionHolds] ]
  , testCase "densities that linear space cannot hold are judged by log space" $
      sequence_
        [ do r <- check' defaultCompilerConfig id ("xs n = if n == 0 then [] else " ++ entry ++ " : xs (n - 1)\nmain = xs " ++ show (d :: Int))
             assertEqual (renderSanityReport r) Passed (sanityStatus r)
             case outcomeOf SamplesInSupport r of
               Just (Held how) | "log space" `isInfixOf` how -> return ()
               o -> assertFailure (show o)
        | (entry, d) <- [ ("(Normal * 1000.0)", 110), ("(Normal * 0.0001 + 3.0)", 95)
                        -- The product passes through 0 on its way to a moderate density.
                        , ("(Normal * (if n > 60 then 0.000001 else 1000000.0))", 120) ] ]
  ]
  where
    run = check' featureConfig

featureConfig :: CompilerConfig
featureConfig = defaultCompilerConfig { topKThreshold = Just 0.1, countBranches = True, batched = True }

check' :: CompilerConfig -> (SanityOpts -> SanityOpts) -> String -> IO SanityReport
check' conf f src = parsed src >>= sanityCheck (f (testOpts conf))

fails :: SanityReport -> [Check] -> Assertion
fails r cs = assertEqual (renderSanityReport r) cs (failedChecks r) >> assertBool "fails" (sanityStatus r == Violated)

-- | Each check that no small program of today breaks, on a compiler with a fault planted
-- in one of its compiles. A check the command no longer makes, or whose finding it
-- drops, fails its case. (Checks 4, 6, 8 and 10 have programs above.)
plantedFaultTests :: TestTree
plantedFaultTests = testGroup "a planted fault is found by"
  [ testCase "check 2" $ planted ((== 0) . optimizerLevel) >>= (`fails` [SameUnoptimized])
  , testCase "check 9" $ planted logSpace >>= (`fails` [LogSpaceMatches])
  , testCase "both topK checks" $ planted ((/= Nothing) . topKThreshold) >>= (`fails` [TopKZeroExact, TopKNeverInflates])
  , testCase "branch counting" $ planted countBranches >>= (`fails` [BranchCountingNeutral])
  , testCase "check 5: a density of 0 that log space does not have" $ do
      r <- tampered exact (onProb "main" (answer 0)) aCoin
      findsBy "could hold it" SamplesInSupport r
  , testCase "check 5: a cumulative probability that is no number" $ do
      r <- tampered (const True) (onInteg "main" (answer (0 / 0))) aCoin
      findsBy "cumulative" SamplesInSupport r
  , testCase "check 7" $ tampered exact (onProb "main" (answer 0.5)) aCoin >>= finds MarginalAnyIsOne
  , testCase "check 11" $ do
      let untyped = onProb "main" (const (IROp OpPlus (IRConst (VBool True)) (IRConst (VFloat 1))))
          plant (snaps, final) = ([ s { snapValue = case v of { StageIR e -> StageIR (untyped e); _ -> v } } | s@(StageSnapshot _ v) <- snaps ], final)
      r <- check' defaultCompilerConfig (\o -> o { soCompile = \conf p -> plant (compileStagesChecked conf p) }) aCoin
      fails r [ContractHolds]
  , testCase "per-value queries" $
      tampered (const True) (onProb "main__point" (answer 0.5)) "main :: Enumerated Int\nmain = if Uniform < 0.3 then 1 else 2" >>= finds PerValueAgrees
  , testCase "--batched" $ do
      r <- check' featureConfig (\o -> o { soCompile = \conf p -> if batched conf then error "boom" else compileStagesChecked conf p }) aCoin
      fails r [BatchedCompiles]
      assertBool (renderSanityReport r) ("boom" `isInfixOf` renderSanityReport r)
  ]
  where
    aCoin = "main = if Uniform < 0.3 then 1 else 2"
    exact conf = not (logSpace conf)

    -- Where the configuration is so, another program is compiled.
    planted :: (CompilerConfig -> Bool) -> IO SanityReport
    planted faulty = do
      other <- parsed "main = if Uniform < 0.4 then 1 else 2"
      check' featureConfig (\o -> o { soCompile = \conf p -> compileStagesChecked conf (if faulty conf then other else p) }) aCoin

    -- Where it is so, the compiled functions are changed.
    tampered :: (CompilerConfig -> Bool) -> (IREnv -> IREnv) -> String -> IO SanityReport
    tampered faulty change = check' defaultCompilerConfig $ \o -> o { soCompile = \conf p ->
      let (snaps, final) = compileStagesChecked conf p
      in (snaps, if faulty conf then passOver "planted fault" change <$> final else final) :: ([StageSnapshot], Either CompilerError CheckedIR) }

    onProb, onInteg :: String -> (IRExpr -> IRExpr) -> IREnv -> IREnv
    onProb name f = onGroup name (\g -> g { probFun = fmap (\(e, doc) -> (inLambdas f e, doc)) (probFun g) })
    onInteg name f = onGroup name (\g -> g { integFun = fmap (\(e, doc) -> (inLambdas f e, doc)) (integFun g) })
    onGroup name f (IREnv gs ds cs) = IREnv [ if groupName g == name then f g else g | g <- gs ] ds cs
    inLambdas f e = case e of { IRLambda x b -> IRLambda x (inLambdas f b); _ -> f e }
    answer :: Double -> IRExpr -> IRExpr
    answer p _ = packFields WithoutBranchCount $ \field -> case field of
      FieldProb -> IRConst (VFloat p)
      FieldDim -> IRConst (VInt 0)
      _ -> IRConst (VBool False)

    finds c r = assertBool (renderSanityReport r) (c `elem` failedChecks r)
    findsBy text c r = case outcomeOf c r of
      Just (Failed whys) | any (text `isInfixOf`) whys -> return ()
      _ -> assertFailure (renderSanityReport r)

-- | Whose fault is a raise, and are the draws the seed's?
admissionTests :: TestTree
admissionTests = testGroup "admission"
  [ testCase "a helper that raises at the argument made up for it, in any mode, is no crash" $ do
      -- isBig is run at Nil, where it raises or not by the toss of its coin.
      p <- parsed "data Obj = Nil | Obj size :: Int\nisBig :: Obj -> Bool\n\
                  \isBig o = if Uniform < 0.5 then size o == 1 else False\nmain = isBig (Obj 1)"
      let at seed = admissionCheck defaultCompilerConfig seed p []
      reports <- mapM at [1 .. 10]
      assertEqual "violations" [] (map renderViolation (concatMap violations reports))
      let modes = [ Admission.ckMode c | Checked _ cs <- reports, c <- cs, Admission.Skipped _ <- [Admission.ckOutcome c] ]
      assertBool (show modes) (all (`elem` modes) [Admission.ModeGenerate, Admission.ModeProbability])
      again <- mapM at [1 .. 10]
      assertEqual "the same seed, the same draws" (map show reports) (map show again)
  , testCase "main's arguments are real: an accessor that raises there is a crash, unless main may fail" $ do
      p <- parsed "data Obj = Nil | Obj size :: Int\nmain = size (if Uniform < 0.5 then Nil else Obj 1)"
      reports <- mapM (\seed -> admissionCheck defaultCompilerConfig seed p []) [1 .. 10]
      assertBool "some crash" (any (not . null . violations) reports)
      tp <- admissionVerdicts defaultCompilerConfig p >>= either assertFailure return
      excused <- mapM (\seed -> admissionReport (AdmissionOpts (fmap Just) (fmap Just) (mkStdGen seed) True)
                                                defaultCompilerConfig p [[]] tp (Right (compile defaultCompilerConfig p))) [1 .. 10]
      assertEqual "excused" [] [ renderViolation c | r <- excused, c <- violations r, Admission.ckMode c == Admission.ModeGenerate ]
  , testCase "a compile that crashed is blamed on no variant if the generate-only one is cut short" $ do
      p <- parsed "main = Uniform < 0.3"
      tp <- admissionVerdicts defaultCompilerConfig p >>= either assertFailure return
      cut <- admissionReport (AdmissionOpts (fmap Just) (const (return Nothing)) (mkStdGen 1) False)
                             defaultCompilerConfig p [[]] tp (Left (toException (ErrorCall "boom")))
      assertEqual "cut short" [Admission.ModeCompile] (map Admission.ckMode (violations cut))
      whole <- admissionReport (AdmissionOpts (const (return Nothing)) (fmap Just) (mkStdGen 1) False)
                               defaultCompilerConfig p [[]] tp (Left (toException (ErrorCall "boom")))
      assertEqual "finished, whatever the limit of a query" [Admission.ModeProbability] (map Admission.ckMode (violations whole))
  ]

-- | The heap limit needs the RTS statistics, which @package.yaml@ switches on for this
-- suite.
limitTests :: TestTree
limitTests = testGroup "the heap limit"
  [ testCase "stops what holds more, and nothing else" $ do
      r <- timeout 20000000 (try (withHeapLimit 1 (forever (threadDelay 10000 >> performMajorGC))))
      case r :: Maybe (Either HeapLimitExceeded ()) of
        Just (Left (HeapLimitExceeded 1)) -> return ()
        other -> assertFailure (show other)
      withHeapLimit (10 ^ (15 :: Int)) (threadDelay 250000 >> return 'x') >>= assertEqual "left alone" 'x'
  , testCase "fails check 4" $ do
      let slow o = o { soHeapBytes = 1, soCompile = \conf p -> endless 1 `seq` compileStagesChecked conf p }
      r <- timeout 60000000 (check' defaultCompilerConfig slow "main = Uniform < 0.3")
      case r of
        Just r' | Just (Failed whys) <- outcomeOf CompileCaps r', any ("the heap outgrew" `isInfixOf`) whys -> return ()
        other -> assertFailure (maybe "still running" renderSanityReport other)
  ]

-- | Never finishes, but allocates, so that a clock can stop it.
endless :: Integer -> Double
endless n = if n < 0 then 0 else endless (n + 1)

-- ---------------------------------------------------------------------------
-- Closed forms

-- | A sampler and a density over the @d@ entries of a list.
continuous :: (Int -> StdGen -> [Double]) -> ([Double] -> Double) -> Int -> Subject
continuous sampler density d = Subject
  (constructVList . map VFloat . sampler d)
  (\v -> case v of
      VList xs -> Right (density [ x | VFloat x <- foldr (:) [] xs ], d)
      _ -> Left ("not a list: " ++ show v))

float :: (Double -> (Double, Int)) -> IRValue -> Either String (Double, Int)
float f (VFloat x) = Right (f x)
float _ v = Left ("not a float: " ++ show v)

uniforms, normals, mixtureDraw :: Int -> StdGen -> [Double]
uniforms n = take n . unfoldr (Just . randomR (1e-300, 1))
normals n g = [ sqrt (-2 * log a) * cos (2 * pi * b) | (a, b) <- zip (uniforms n g1) (uniforms n g2) ]
  where (g1, g2) = split g
mixtureDraw n g = zipWith (+) ((if coin 0.5 g1 then -3 else 3) : repeat 0) (normals n g2)
  where (g1, g2) = split g

coin :: Double -> StdGen -> Bool
coin p g = fst (random g) < p

normal :: Double -> [Double] -> Double
normal s xs = exp (-0.5 * sum [ (x / s) ^ (2 :: Int) | x <- xs ]) / (sqrt (2 * pi) * s) ^ length xs

unitCube :: [Double] -> Double
unitCube xs = if all (\x -> x >= 0 && x <= 1) xs then 1 else 0

mixture :: Double -> [Double] -> Double
mixture w xs = w * shifted 3 + (1 - w) * shifted (-3)
  where shifted by = normal 1 (zipWith (+) (by : repeat 0) xs)

-- | A normal at 1, with the density doubled beyond the 95th percentile of the first
-- coordinate.
doubledTail :: [Double] -> Double
doubledTail xs = normal 1 xs * (if take 1 xs > [1.645] then 2 else 1)

-- | Normals of two widths: the first with weight @w@ in the sampler, @w'@ in the
-- density.
twoScales :: Double -> Double -> Double -> Double -> Subject
twoScales w narrow wide w' = Subject
  (\g -> let (g1, g2) = split g in VFloat ((if coin w g1 then narrow else wide) * head (normals 1 g2)))
  (float (\x -> (w' * normal narrow [x] + (1 - w') * normal wide [x], 1)))

-- | 0.0 with probability 0.3, else a standard normal.
atomOrNormal :: StdGen -> IRValue
atomOrNormal g = VFloat (if coin 0.3 g1 then 0 else head (normals 1 g2))
  where (g1, g2) = split g

atomOrNormalDensity :: Double -> IRValue -> Either String (Double, Int)
atomOrNormalDensity w = float (\x -> if x == 0 then (w, 0) else ((1 - w) * normal 1 [x], 1))

-- | @(x, x + x)@: two floats, one dimension.
onLine :: Subject
onLine = Subject (\g -> let x = head (normals 1 g) in VTuple (VFloat x) (VFloat (x + x)))
                 (\v -> case v of
                     VTuple (VFloat x) _ -> Right (normal 1 [x], 1)
                     _ -> Left "not a pair")

-- | Raises on a fifth of its draws; the density is of what is left.
failing :: Subject
failing = Subject (\g -> let (g1, g2) = split g in
                           if coin 0.2 g1 then VError "no sample" else VFloat (head (normals 1 g2)))
                  (float (\x -> (0.8 * normal 1 [x], 1)))

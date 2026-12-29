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
import Data.Either (isLeft, isRight)
import Data.List (isInfixOf, nub, sort, unfoldr)
import Data.Maybe (isJust)
import System.Mem (performMajorGC)
import System.Timeout (timeout)
import System.Random (StdGen, mkStdGen, random, randomR, split)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertBool, assertEqual, assertFailure, testCase)
import Text.Printf (printf)

import SPLL.CompileCap (HeapLimitExceeded(..), PointCap(..), withHeapLimit)
import SPLL.CompilerConfig (CompilerConfig(..), defaultCompilerConfig)
import SPLL.IntermediateRepresentation (Accessor(..), IREnv(..), IRExpr(..), IRFunGroup(..), IRValue, Operand(..), UnaryOperand(..))
import SPLL.IR.PResult (ResultField(..), ResultLayout(..), fieldOf, packFields)
import SPLL.IR.Value (Extent(..), GenericMultiValue(..), GenericValue(..), ThetaTree(..), constructVList)
import SPLL.IRTypeCheck (CheckedIR, passOver)
import SPLL.Lang.Types (ADTDecl(..), CompilerError, Program(..))
import SPLL.Parser (tryParseProgram)
import SPLL.PartitionPlan (PartitionPlan(..))
import SPLL.TestKit.PythonSession (Mode(..), parseValueTokens, valueTokens)
import SPLL.Prelude (injF, uniform, StageSnapshot(..), StageValue(..), compile, compileStagesChecked)
import SPLL.SanityCheck
import SPLL.SanityCheck.Backends (backendAgrees, backendArguments)
import SPLL.SanityCheck.Admission
  ( AdmissionOpts(..), AdmissionReport(..), admissionCheck, admissionReport, admissionVerdicts, ownRaise, ownRaises, renderViolation, violations )
import qualified SPLL.SanityCheck.Admission as Admission
import SPLL.SanityCheck.Invariants hiding (close)
import SPLL.SanityCheck.SampleDensity
import SPLL.Typing.RType (RType(..))
import TestSupport (partialReads)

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
          report sc = renderSanityReport (SanityReport [] [] (Right sc) [Result SamplesMatch Whole (samplesOutcome RaiseFails 60 sc)] [] 60)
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
          matchAfter rounds (closedForm atomOrNormal (atomOrNormalDensity 0.3)) >>= high
      , testCase "a wrong point mass is a mismatch" $
          matchAfter rounds (closedForm atomOrNormal (atomOrNormalDensity 0.4)) >>= low
      , testCase "a sampler stuck at one value of a claimed density is a mismatch" $
          matchAfter rounds (closedForm (const (VFloat 0.5)) (float (\x -> (normal 1 [x], 1)))) >>= low
      , testCase "a density reported as a mass is a mismatch" $
          matchAfter rounds (closedForm (VFloat . head . normals 1) (float (\x -> (normal 1 [x], 0)))) >>= low
      , testCase "many rare values are no evidence, rather than a mismatch" $
          -- 5 fresh draws are due at each. Judging the ones that were hit often
          -- would make this correct program look wrong.
          mapM_ (\seed -> do
            sc <- last <$> checkRounds (closedForm (VInt . fst . randomR (1, 400)) (const (Right (1 / 400, 0)))) seed [500, 2000]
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
          matchAfter rounds (closedForm (\g -> VFloat (if coin 0.5 g then 1 / 0 else -1 / 0)) (const (Right (0.5, 0)))) >>= high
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
          m <- matchAfter [2000, 8000] (closedForm (VBool . coin 0.3) (\v -> Right (if v == VBool True then 0.3 else 0.7, 0)))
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
          assertBool (renderSanityReport r) (sanityStatus r /= Violated && "worst point" `isInfixOf` renderSanityReport r)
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
          assertBool (renderSanityReport r) (sanityStatus r /= Violated && "worst point" `isInfixOf` renderSanityReport r)
      , testCase "a shaped input's mock is made a distribution first" $ do
          -- The mock's logits at input v are [v, 1.0], which only sum to 1 at 0.
          r <- check 1 "neural net :: (Float -> Int) of [0, 1]\nmain x = net (x + 1.0)"
          assertBool (renderSanityReport r) (sanityStatus r /= Violated)
          let plan = TuplePlan (Discretes TInt (MultiDiscretes [VInt 0, VInt 1])) Continuous
          assertEqual "repaired" [0.75, 0.25, -2, 1.1] (validLogits plan [-3, 1, -2, -1])
          assertEqual "left alone" [0.75, 0.25, -2, 1] (validLogits plan [0.75, 0.25, -2, 1])
      , testCase "a program without a density fails, with the reason" $ do
          r <- check 1 "main = Uniform + Normal"
          assertBool (renderSanityReport r) (sanityStatus r == Violated && "NOT RUN" `isInfixOf` renderSanityReport r)
      ]
  , judgementTests
  , outcomeTests
  , verdictTests
  , pickedAndSlowTests
  , everyCheckTests
  , plantedFaultTests
  , pythonTests
  , adviceTests
  , sanityBackendTests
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

-- | The heap limit reads the whole process's heap, and here that is the test suite's. No
-- module is emitted, since the default tier runs no Python ("BackendTier").
testOpts :: CompilerConfig -> SanityOpts
testOpts conf = (defaultSanityOpts conf) { soSeconds = 1, soHeapBytes = 10 ^ (15 :: Int), soEmit = \_ _ -> Left "no Python in this test" }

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
      -- The tolerance hides an error of a third at 3e-14, and of 1% at 1e-12.
      assertBool "a probability not far above the tolerance" (small 0 3e-14 3e-14 && not (small 0 2e-12 2e-12))
      assertEqual "a disagreement counts at any size" (Just (Just "x")) (evident configTolerance 0 3e-14 9e-14 (Just "x"))
      assertEqual "an agreement does not" Nothing (evident configTolerance 0 3e-14 3e-14 Nothing)
      assertEqual "above, it does" (Just Nothing) (evident configTolerance 0 0.5 0.5 Nothing)
  , testCase "a linear 0, infinity or NaN is excused only if a Double cannot hold the density" $ do
      let (inf, nan) = (1 / 0, 0 / 0)
      assertBool "lost" (and [linearLoses 0 (-709), linearLoses inf 710, linearLoses nan (-800), linearLoses nan 800])
      -- However many dimensions the density has.
      assertBool "not lost" (not (or [linearLoses 0 (-700), linearLoses 0 (-43), linearLoses inf 700, linearLoses nan 0]))
      assertBool "the other end of the range" (not (or [linearLoses 0 800, linearLoses inf (-800), linearLoses (-inf) 800]))
      assertBool "log space has no density either" (not (or [linearLoses p q | p <- [0, inf, nan], q <- [inf, -inf, nan]]))
      assertBool "an answer that is a number" (not (linearLoses 0.5 (-800)))
      -- What it is told is wrong with it depends on where the density is.
      sequence_ [ assertBool (show (p, l) ++ linearFault p l) (all (`isInfixOf` linearFault p l) [text, show l])
                | (p, l, text) <- [ (0, 816, "above a Double's range: infinity would be"), (-inf, 816, "above a Double's range"), (0, -43, "which linear space can hold")
                                  , (inf, -800, "below a Double's range: 0 would be"), (0, inf, "and its log is") ] ]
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
          drawnBut density = closedForm (VFloat . head . normals 1) density
      good <- survey (drawnBut (float (\x -> (normal 1 [x], 1))))
      holds (raisedProblem False good) >> holds (supportProblem good)
      crashing <- survey (closedForm (const (error "boom")) (const (Right (1, 0))))
      broken (raisedProblem True crashing)
      raising <- survey failing
      broken (raisedProblem False raising) >> holds (raisedProblem True raising)
      zeros <- survey (drawnBut (float (\x -> (if x > 1 then 0 else 1, 1))))
      broken (supportProblem zeros)
      -- For log space to judge: they can be drawn again.
      holds (logSupportProblem False zeros)
      assertBool (show zeros) (drawsOutOfRange zeros > 0 && drawsNoDensity zeros == 0)
      assertBool "drawn again" (and [ x > 1 | g <- outOfRangeSeeds zeros, x <- normals 1 g ])
      assertEqual "each" (drawsOutOfRange zeros) (length (outOfRangeSeeds zeros))
      survey (drawnBut (const (error "no density"))) >>= broken . supportProblem
      survey (drawnBut (const (Left "no density"))) >>= broken . supportProblem
      -- The program's own raise is excused where it may, a crash never.
      own <- survey (drawnBut (const (Left "mine"))) { subjectRaises = (== "mine") }
      broken (supportProblem own) >> broken (logSupportProblem False own) >> holds (logSupportProblem True own)
      survey (drawnBut (const (Left "other"))) { subjectRaises = (== "mine") } >>= broken . logSupportProblem True
  , testCase "a draw cut short: what it was waiting for" $ do
      let phase s = fmap pendingPhase . drawPending <$> surveyDraws 0.2 s 1 5
      phase (closedForm (VFloat . head . normals 1) (const (Right (endless 1, 1)))) >>= assertEqual "density" (Just AskingDensity)
      phase (closedForm (const (VFloat (endless 1))) (const (Right (1, 1)))) >>= assertEqual "sampler" (Just Sampling)
      phase (closedForm (VFloat . head . normals 1) (const (Right (1, 1)))) >>= assertEqual "neither" Nothing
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
      let expected = concat [ [ (c, p) | p <- partsOf c ] | c <- [minBound .. maxBound] ]
      assertEqual "made" expected [ (c, p) | Result c p _ <- srResults r ]
      sequence_ [ assertBool (show x) (case rsOutcome x of { Held _ -> True; _ -> False }) | x <- srResults r, rsCheck x `notElem` emittedOnes ]
      assertBool (renderSanityReport r) (sanityStatus r /= Violated)
  , testCase "the checks of a feature are left out without it" $ do
      r <- check' defaultCompilerConfig id "main = Uniform < 0.3"
      assertEqual "made" [SamplesMatch .. PythonLimits] (nub (map rsCheck (srResults r)))
  , testCase "check 4: a compile that runs into its cap" $ do
      r <- run (\o -> o { soCompileCap = PointCap 60 100000 }) "main = Uniform < 0.3"
      fails r [SamplesMatch, CompileCaps]
  , testCase "checks 6 and 8: a program that raises, unless it may" $ do
      -- The raise is the internal read's, in the sampler alone: an `error` the density
      -- mixes in raises there too.
      let check may = parsed "main = head (if Uniform < 0.5 then [] else [Uniform < 0.3])"
            >>= sanityCheck (testOpts defaultCompilerConfig) { soMayFail = may } . partialReads
      r <- check False
      fails r [SamplerNeverRaises, SumsToOne]
      r' <- check True
      assertBool (renderSanityReport r') (sanityStatus r' /= Violated)
  , testCase "check 10: a compiler that refuses a query type it admitted, unless it is not asked for" $ do
      -- An ADT has no cumulative distribution yet (docs task adt-structural-cdf-order).
      -- When it does, take another program of TestFuzz.knownOverPromises.
      let src = "data Hue = Red | Green\nmain = if Uniform < 0.5 then Red else Green"
      r <- run id src
      fails r [AdmissionHolds]
      r' <- check' featureConfig { noIntegrate = True } id src
      assertBool (renderSanityReport r') (sanityStatus r' /= Violated)
  , testCase "check 10: a helper that is partial at the argument made up for it is no crash" $ do
      let src = "data Obj = Nil | Obj size :: Int\n\
                \big :: Obj -> Bool\n\
                \big o = size o == 1\n\
                \main = if Uniform < 0.3 then big (Obj 1) else False"
      r <- checkPartial featureConfig id src
      assertBool (renderSanityReport r) (sanityStatus r /= Violated)
  , testCase "a density that does not finish: nothing is ok on its account, and the run is incomplete" $ do
      r <- check' defaultCompilerConfig id "g n = if Uniform < 0.5 then n else g (n + 1)\nmain = g 0"
      assertEqual (renderSanityReport r) Incomplete (sanityStatus r)
      outOfTimeFor "the density" r [(SameUnoptimized, Densities), (SamplesInSupport, Densities), (SumsToOne, Whole), (LogSpaceMatches, Densities), (AdmissionHolds, Whole)]
      outOfTimeFor "the cumulative" r [(SamplesInSupport, Cumulative)]
      case outcomeOf SamplerNeverRaises Whole r of { Just (Held _) -> return (); o -> assertFailure (show o) }
  , testCase "a sampler that does not finish is named as such" $ do
      r <- check' defaultCompilerConfig id "f x = f (x + 1.0)\nmain = if (f 1.0) > 2.0 then 1.0 else 2.0"
      assertEqual (renderSanityReport r) Incomplete (sanityStatus r)
      outOfTimeFor "the sampler" r [ (SameUnoptimized, Densities), (SameUnoptimized, Cumulative), (SamplesInSupport, Densities), (SamplesInSupport, Cumulative)
                                   , (SamplerNeverRaises, Whole), (SumsToOne, Whole), (LogSpaceMatches, Densities), (AdmissionHolds, Whole) ]
  , testCase "densities that linear space cannot hold are judged by log space" $
      sequence_
        [ do r <- check' defaultCompilerConfig id ("xs n = if n == 0 then [] else " ++ entry ++ " : xs (n - 1)\nmain = xs " ++ show (d :: Int))
             -- One second may be too short for check 1.
             assertBool (renderSanityReport r) (sanityStatus r /= Violated)
             case outcomeOf SamplesInSupport Densities r of
               Just (Held how) | "log space" `isInfixOf` how -> return ()
               o -> assertFailure (show o)
        | (entry, d) <- [ ("(Normal * 1000.0)", 110), ("(Normal * 0.0001 + 3.0)", 95) ] ]
  , testCase "a density that linear space can hold, but whose product passes through 0, is wrong in linear space" $ do
      r <- check' defaultCompilerConfig id "xs n = if n == 0 then [] else (Normal * (if n > 60 then 0.000001 else 1000000.0)) : xs (n - 1)\nmain = xs 120"
      fails r [LogSpaceMatches, SamplesInSupport]
      case outcomeOf SamplesInSupport Densities r of
        Just (Failed [why]) | all (`isInfixOf` why) ["its log is", "--logSpace"] -> return ()
        o -> assertFailure (show o)
  ]
  where
    run = check' featureConfig
    emittedOnes = [PythonAgrees, BatchedAgrees, PythonLimits]
    partsOf c | c `elem` [SameUnoptimized, SamplesInSupport, LogSpaceMatches, TopKZeroExact, TopKNeverInflates, BranchCountingNeutral] = [Densities, Cumulative]
              | otherwise = [Whole]
    outOfTimeFor what r asked = sequence_
      [ case outcomeOf c p r of
          Just (NotChecked OutOfTime why) | what `isInfixOf` why -> return ()
          o -> assertFailure (show (c, p, o))
      | (c, p) <- asked ]

featureConfig :: CompilerConfig
featureConfig = defaultCompilerConfig { topKThreshold = Just 0.1, countBranches = True, batched = True }

check' :: CompilerConfig -> (SanityOpts -> SanityOpts) -> String -> IO SanityReport
check' conf f src = parsed src >>= sanityCheck (f (testOpts conf))

-- | 'check'' with the field accessors and list reads of the source made the internal
-- partial ones ('partialReads'), for a program that raises other than by an @error@.
checkPartial :: CompilerConfig -> (SanityOpts -> SanityOpts) -> String -> IO SanityReport
checkPartial conf f src = parsed src >>= sanityCheck (f (testOpts conf)) . partialReads

fails :: SanityReport -> [Check] -> Assertion
fails r cs = assertEqual (renderSanityReport r) (sort cs) (sort (failedChecks r)) >> assertBool "fails" (sanityStatus r == Violated)

-- | The table of @docs/testing.md@, "What a run can say": what each check makes of what
-- it saw, and what the command makes of the checks. No program runs here.
outcomeTests :: TestTree
outcomeTests = testGroup "the table of outcomes"
  [ testCase "the headline and the exit code follow from the outcomes, whichever check they are of" $ do
      let ok = Held "x"
          bad = Failed ["x"]
          no why = NotChecked why "x"
          status = [ (DoesNotApply, Passed), (NoAnswer, Passed), (NoEvidence, Passed), (OutOfTime, Incomplete), (NoValue, Incomplete), (NoTool, Incomplete) ]
      assertEqual "every reason is here" [minBound .. maxBound] (map fst status)
      assertEqual "held" Passed (statusOf [ok, ok])
      assertEqual "a violation" Violated (statusOf [ok, bad])
      sequence_ [ do assertEqual (show why) s (statusOf [ok, no why, ok])
                     assertEqual (show why ++ ", and a violation") Violated (statusOf [no why, bad])
                | (why, s) <- status ]
      r <- check' featureConfig id "main = Uniform < 0.3"
      let ending o x = sanityStatus r { srResults = [ if y == x then y { rsOutcome = o } else y | y <- srResults r ] }
      sequence_ [ do assertEqual (show x) Violated (ending bad x)
                     sequence_ [ assertEqual (show (x, why)) s (ending (no why) x) | (why, s) <- status ]
                | x <- srResults r ]
  , testCase "the headline names what has no verdict" $ do
      let line os = last (lines (renderSanityReport (SanityReport [] [VInt 7] (Left "x") os [] 10)))
          says text os = assertBool (line os) (text `isInfixOf` line os)
      says "ok; no verdict: check 2 (densities) ===" [Result SameUnoptimized Densities (NotChecked NoEvidence "x"), Result SumsToOne Whole (NotChecked DoesNotApply "x")]
      says "INCOMPLETE (out of time: check 1, check 8)" [Result SamplesMatch Whole (NotChecked OutOfTime "x"), Result SumsToOne Whole (NotChecked OutOfTime "x")]
      says "(VInt 7), pass others with -p" [Result SamplesMatch Whole (NotChecked NoValue "x")]
      says "INCOMPLETE (check 3 (--batched) not run: no torch)" [Result BatchedAgrees Whole (NotChecked NoTool "no torch")]
      says "FAILED (check 3 (Python), check 12)" [Result PythonAgrees Densities (Failed ["x"]), Result PythonLimits Whole (Failed ["x"])]
      says "FAILED (check 5)" [Result SamplesInSupport Densities (Failed ["x"]), Result SamplesInSupport Cumulative (Failed ["x"]), Result SumsToOne Whole (NotChecked OutOfTime "x")]
  , testCase "a check that asks at the draws" $ do
      let conclude raising ended = concludeQueries raising 2 Densities ended
          done = Finished ()
          late part s = CutShort (Cut part "x" s)
          compared = noQueries { tlCompared = 5 }
          bad = compared { tlBad = 1, tlFirst = Just "x" }
          lost = noQueries { tlLost = 5 }
          refused = noQueries { tlRefused = 5, tlFirstRefused = Just "x" }
          raised = noQueries { tlRaised = 5, tlFirstRaised = Just "x" }
          some = compared { tlRaised = 1, tlFirstRaised = Just "x" }
      sequence_ [ kind (show (rule, ended, t)) want (conclude rule ended t)
                | (rule, ended, t, want) <-
          [ (RaiseFails, done, compared, held), (RaiseFails, done, bad, failed), (RaiseFails, done, lost, none NoEvidence)
          , (RaiseFails, done, refused, none NoAnswer), (RaiseFails, done, noQueries, none NoAnswer)
          , (RaiseFails, OutOfMemory "x", compared, failed)
          -- Time: nothing judged, by whatever part it was used up, or one answer that took most of it.
          , (RaiseFails, late Densities 2, noQueries, none OutOfTime), (RaiseFails, late Cumulative 0.1, noQueries, none OutOfTime)
          , (RaiseFails, late Densities 0.5, compared, held), (RaiseFails, late Densities 1.5, compared, none OutOfTime)
          , (RaiseFails, late Whole 1.5, compared, none OutOfTime), (RaiseFails, late Cumulative 1.5, compared, held)
          , (RaiseFails, late Densities 0.5, lost, none NoEvidence), (RaiseFails, late Densities 1.5, bad, failed)
          -- The program's own raise.
          , (RaiseAllowed, done, some, held), (RaiseAllowed, done, raised, none NoAnswer)
          , (RaiseUnsettles, done, some, none NoValue), (RaiseUnsettles, done, raised, none NoValue), (RaiseUnsettles, done, compared, held)
          -- But no raise hides a wrong answer.
          , (RaiseUnsettles, done, bad { tlRaised = 1, tlFirstRaised = Just "x" }, failed) ] ]
  , testCase "the draws of check 1: checks 1, 5 and 6" $ do
      judged <- last <$> checkRounds (continuous normals (normal 1) 1) 100 [500, 2000]
      wrong <- last <$> checkRounds (continuous normals (normal 1.5) 1) 100 [2000, 8000]
      let fine = scCounts judged
          n = drawsMade fine
          pending phase s c = c { drawPending = Just (Pending phase s) }
          raised k c = c { drawsRaised = k, firstRaise = Just "x" }
          crashed c = c { drawsCrashed = 1, firstCrash = Just "x" }
          valueless k c = c { drawsDensityRaised = k, firstDensityRaise = Just "x" }
          zeros c = c { drawsOutOfRange = 1, firstOutOfRange = Just "x" }
          one = samplesOutcome RaiseFails 10
          with f = judged { scCounts = f fine }
      sequence_ [ kind ("check 1, " ++ what) want got | (what, want, got) <-
        [ ("a match", held, one judged), ("a mismatch", failed, one wrong)
        , ("no evidence", none NoEvidence, one judged { scMatch = 0.5, scPoints = [] })
        , ("no round", none NoEvidence, one judged { scMatch = 0.5, scPoints = [], scRounds = 0 })
        , ("no round, and a density that took most of the time", none OutOfTime, one (with (pending AskingDensity 9)) { scMatch = 0.5, scPoints = [], scRounds = 0 })
        , ("no round and no density", none OutOfTime, one (with (\c -> c { drawsNoDensity = n })) { scMatch = 0.5, scPoints = [], scRounds = 0 })
        , ("no round, no draw", none OutOfTime, one (with (pending AskingDensity 1 . (\c -> c { drawsMade = 0 }))) { scMatch = 0.5, scPoints = [], scRounds = 0 })
        , ("a density that took most of the time", none OutOfTime, one (with (pending AskingDensity 9)))
        , ("one that took little of it", held, one (with (pending AskingDensity 1)))
        , ("one near a draw", none OutOfTime, one (with (pending AskingNearby 9)))
        , ("a raise at picked arguments", none NoValue, samplesOutcome RaiseUnsettles 10 (with (raised 1))) ] ]
      let six rule f = samplerOutcome rule 10 (f fine)
      sequence_ [ kind ("check 6, " ++ what) want got | (what, want, got) <-
        [ ("fine", held, six RaiseFails id), ("a raise", failed, six RaiseFails (raised 1)), ("an allowed one", held, six RaiseAllowed (raised 1))
        , ("nothing but those", none NoValue, six RaiseAllowed (raised n)), ("at picked arguments", none NoValue, six RaiseUnsettles (raised 1))
        , ("a crash", failed, six RaiseAllowed crashed), ("a crash at picked arguments", failed, six RaiseUnsettles crashed)
        , ("no draw", none OutOfTime, samplerOutcome RaiseFails 10 (pending Sampling 10 fine { drawsMade = 0 }))
        , ("a draw that took most of the time", none OutOfTime, six RaiseFails (pending Sampling 9)) ] ]
      let five rule f = supportOutcome rule 10 (f fine)
          noDensity c = c { drawsNoDensity = 1, firstNoDensity = Just "x" }
      sequence_ [ kind ("check 5, " ++ what) want got | (what, want, got) <-
        [ ("fine", held, five RaiseFails id Nothing), ("no density", failed, five RaiseAllowed noDensity Nothing)
        , ("a density that raises", failed, five RaiseFails (valueless 1) Nothing), ("an allowed one", held, five RaiseAllowed (valueless 1) Nothing)
        , ("nothing but those", none NoValue, five RaiseAllowed (valueless n) Nothing)
        , ("at picked arguments", none NoValue, five RaiseUnsettles (valueless 1) Nothing)
        , ("no draw", none OutOfTime, supportOutcome RaiseFails 10 (pending AskingDensity 10 fine { drawsMade = 0 }) Nothing)
        , ("a density that took most of the time", none OutOfTime, five RaiseFails (pending AskingDensity 9) Nothing)
        , ("one near a draw", held, five RaiseFails (pending AskingNearby 9) Nothing)
        , ("zeros that log space excuses", held, five RaiseFails zeros (Just (Held "x"))), ("that it does not", failed, five RaiseFails zeros (Just (Failed ["x"])))
        , ("that it had no time for", none OutOfTime, five RaiseFails zeros (Just (NotChecked OutOfTime "x"))) ] ]
  ]
  where
    kind what want got = assertEqual (what ++ ": " ++ show got) want (case got of
      Held _ -> Held ""
      Failed _ -> Failed []
      NotChecked why _ -> NotChecked why "")
    held = Held ""
    failed = Failed []
    none why = NotChecked why ""

-- | Runs that used to say something else than what they saw (docs-repo task
-- sanity-check-command-verdict-honesty, by its numbers).
verdictTests :: TestTree
verdictTests = testGroup "honest verdicts"
  [ testCase "1: a wrong 0, infinity or NaN fails in any number of dimensions" $
      sequence_ [ do r <- tampered linear (onProb "main" (scaled k)) (list "Normal" 30)
                     fails r cs
                | (k, cs) <- [ (0, [SamplesInSupport, LogSpaceMatches]), (1 / 0, [SamplesInSupport, LogSpaceMatches]), (0 / 0, [SamplesInSupport]) ] ]
  , testCase "2: a check that got no answer in time makes the run incomplete, whatever the others say" $ do
      -- The densities are there at once; the cumulative query never answers.
      r <- tampered (const True) (onInteg "main" (const loops)) "loop n = loop (n + 1)\nmain = Uniform < 0.3"
      assertEqual (renderSanityReport r) Incomplete (sanityStatus r)
      sequence_ [ do case outcomeOf c Densities r of { Just (Held _) -> return (); o -> assertFailure (show (c, o)) }
                     case outcomeOf c Cumulative r of { Just (NotChecked OutOfTime _) -> return (); o -> assertFailure (show (c, o)) }
                | c <- [SamplesInSupport, SameUnoptimized, LogSpaceMatches] ]
  , testCase "2: one value in many whose density does not finish" $ do
      -- By then check 1 has judged thousands of draws, and the other checks rarely meet
      -- such a value: nothing but the length of the wait shows it.
      let slowAbove bound f = case f of
            IRLambda x b -> IRLambda x (IRIf (IRUnaryOp OpIsAny (IRVar x)) b (IRIf (IROp OpAnd (IROp OpGreaterThan (IRVar x) (IRConst (VFloat bound))) (IROp OpLessThan (IRVar x) (IRConst (VFloat 1)))) loops b))
            e -> e
          rarely = onGroup "main" (\g -> g { probFun = fmap (\(e, doc) -> (slowAbove 0.9999 e, doc)) (probFun g) })
      r <- check' defaultCompilerConfig (\o -> o { soSeconds = 4, soCompile = \conf p -> tamper rarely (compileStagesChecked conf p) })
                  "loop n = loop (n + 1)\nmain = Uniform"
      assertEqual (renderSanityReport r) Incomplete (sanityStatus r)
      case outcomeOf SamplesMatch Whole r of
        Just (NotChecked OutOfTime _) -> assertBool (renderSanityReport r) (either (const False) ((> 0) . scRounds) (srSamples r))
        o -> assertFailure (show o)
  , testCase "3: probabilities that are too small to compare are no agreement" $ do
      let flips = list "(Uniform < 0.5)"
      wrong <- tampered linear (onProb "main" (scaled 3)) (flips 45)
      fails wrong [LogSpaceMatches]
      right <- check' defaultCompilerConfig id (flips 60)
      sequence_ [ case (outcomeOf c Densities right, outcomeOf c Cumulative right) of
                    (Just (NotChecked NoEvidence _), Just (Held _)) -> return ()
                    o -> assertFailure (show (c, o))
                | c <- [SameUnoptimized, LogSpaceMatches] ]
      assertBool (renderSanityReport right) (sanityStatus right /= Violated)
  , testCase "3: neither are those of a per-value query" $ do
      let src = "xs n = if n == 0 then [] else (Uniform < 0.5) : xs (n - 1)\n\
                \main :: (Enumerated Int, [Bool])\nmain = (if Uniform < 0.3 then 1 else 2, xs 60)"
      r <- check' defaultCompilerConfig id src
      case outcomeOf PerValueAgrees Whole r of { Just (NotChecked NoEvidence _) -> return (); o -> assertFailure (show o) }
  , testCase "4: a helper without parameters has no argument to blame" $ do
      r <- checkPartial defaultCompilerConfig id (obj ++ "helper = if Uniform < 0.5 then size Nil == 1 else False\nmain = Uniform < 0.3")
      fails r [AdmissionHolds]
      allowed <- checkPartial defaultCompilerConfig (\o -> o { soMayFail = True }) (obj ++ "helper = if Uniform < 0.5 then size Nil == 1 else False\nmain = Uniform < 0.3")
      assertEqual (renderSanityReport allowed) Passed (sanityStatus allowed)
  , testCase "4: a helper that does not end at an argument made up for it says nothing" $ do
      -- It is asked at 1, and is only used where it ends.
      r <- check' defaultCompilerConfig id "f :: Int -> Float\nf n = if n == 0 then Normal else f (n - 2)\nmain = f 4"
      assertEqual (renderSanityReport r) Passed (sanityStatus r)
  , testCase "5: main raises at an argument the command picked: no violation, and no pass" $ do
      let src = obj ++ "main :: Obj -> Bool\nmain o = if Uniform < 0.5 then size o == 1 else False"
          nil = VADT "Nil" []
      rs <- mapM (\seed -> checkPartial defaultCompilerConfig (\o -> o { soSeed = seed, soSeconds = 1 }) src) [1 .. 8]
      sequence_ [ assertEqual (renderSanityReport r) (if srArgs r == [nil] then Incomplete else Passed) (sanityStatus r) | r <- rs ]
      let raising = [ last (lines (renderSanityReport r)) | r <- rs, srArgs r == [nil] ]
      assertBool "both are picked" (not (null raising) && length raising < length rs)
      sequence_ [ assertBool l (all (`isInfixOf` l) ["VADT \"Nil\"", "-p"]) | l <- raising ]
      -- The same argument from the user is real.
      real <- checkPartial defaultCompilerConfig (\o -> o { soArgs = Just [nil] }) src
      fails real [SamplesInSupport, SamplerNeverRaises, AdmissionHolds]
  , testCase "5: a parameter that no argument can be picked for" $ do
      r <- check' defaultCompilerConfig id "main :: (Float -> Float) -> Float\nmain f = f 1.0 + Normal"
      assertBool (renderSanityReport r) (sanityStatus r == Incomplete && "-p" `isInfixOf` last (lines (renderSanityReport r)))
  , testCase "arguments that the user gave are held to main's types" $ do
      let decls = "data Obj = Nil | Obj size :: Int, at :: Float\n"
          given ty as = parsed (decls ++ "main :: " ++ ty ++ " -> Float\nmain x = Normal") >>= \p -> return (givenArguments p as)
          anObj = VADT "Obj"
          tensor = VTensor [EFixed 2] (map VFloat [1, 2])
      sequence_ [ given ty [v] >>= \r -> assertEqual (ty ++ ": " ++ show v) fits (either (const False) (== [v]) r)
                | (ty, fits, v) <-
                    [ ("Float", True, VFloat 1), ("Float", False, VInt 1), ("Int", True, VInt 1), ("Int", False, VFloat 1), ("Bool", True, VBool True), ("Bool", False, VInt 1)
                    , ("(Float, Int)", True, VTuple (VFloat 1) (VInt 1)), ("(Float, Int)", False, VTuple (VInt 1) (VInt 1))
                    , ("[Float]", True, constructVList []), ("[Float]", True, constructVList [VFloat 1]), ("[Float]", False, constructVList [VFloat 1, VInt 1])
                    , ("Obj", True, anObj [VInt 1, VFloat 1]), ("Obj", True, VADT "Nil" []), ("Obj", False, anObj [VInt 1]), ("Obj", False, anObj [VFloat 1, VFloat 1]), ("Obj", False, VADT "Other" [])
                    , ("Tensor[2] Float", True, tensor), ("Tensor[3] Float", False, tensor)
                    , ("Symbol", True, VTuple (VInt 0) (VInt 7)), ("Symbol", False, VInt 7), ("(Float -> Float)", False, VFloat 1), ("(Int, Float -> Float)", False, VTuple (VInt 1) (VFloat 1)) ] ]
      -- A Symbol is one of the three mocks, and a network of the program's has to take it.
      let floats = constructVList . map VFloat
          mock decl v = parsed (decls ++ decl ++ "\nmain s = net s") >>= \p -> return (givenArguments p [VTuple (VInt (fst v)) (snd v)])
          anInt = "neural net :: (Symbol -> Int) of [0, 1, 2]"
          aPair = "neural net :: (Symbol -> (Bool, Float))"
          anADT = "neural net :: (Symbol -> Obj) of {Nil | Obj [0, 1] _}"
      sequence_ [ do r <- mock decl v
                     assertEqual (decl ++ ": " ++ show v) fits (isRight r)
                     either (\why -> assertBool why (all (`isInfixOf` why) ["(0, SEED)", "(1, (VALUE, SEED))", "(2, [P, ...])"])) (const (return ())) r
                | (decl, fits, v) <-
                    [ (anInt, True, (0, VInt 7)), (anInt, False, (0, VFloat 7)), (anInt, False, (5, VInt 7)), (anInt, False, (3, floats [0.2, 0.3, 0.5]))
                    , (anInt, True, (1, VTuple (VInt 2) (VInt 7))), (anInt, False, (1, VTuple (VInt 3) (VInt 7))), (anInt, False, (1, VInt 7)), (anInt, False, (1, VTuple (VInt 2) (VFloat 7)))
                    , (anInt, True, (2, floats [0.2, 0.3, 0.5])), (anInt, False, (2, floats [0.2, 0.3])), (anInt, False, (2, constructVList (map VInt [0, 0, 1])))
                    , (aPair, True, (1, VTuple (VTuple (VBool True) (VFloat 1)) (VInt 7))), (aPair, False, (1, VTuple (VTuple (VBool True) (VInt 1)) (VInt 7))), (aPair, True, (2, floats [0.5, 0.5, 0, 1]))
                    , (anADT, True, (1, VTuple (constructVList [VInt 0]) (VInt 7))), (anADT, True, (1, VTuple (constructVList [VInt 1, VInt 1, VFloat 2]) (VInt 7)))
                    , (anADT, False, (1, VTuple (constructVList [VInt 1, VInt 1]) (VInt 7))), (anADT, False, (1, VTuple (constructVList [VInt 2]) (VInt 7))) ] ]
      -- Each has to be there, and none may be too many.
      sequence_ [ given "Float" as >>= \r -> assertBool (show r) (isLeft r) | as <- [[], [VFloat 1, VFloat 1]] ]
      -- A type that the program leaves open takes anything.
      open <- parsed "main x = Normal"
      assertEqual "open" (Right [VInt 1]) (givenArguments open [VInt 1])
      r <- check' defaultCompilerConfig (\o -> o { soArgs = Just [VInt 1] }) "main :: Float -> Float\nmain x = Normal * x"
      assertEqual (renderSanityReport r) (Incomplete, []) (sanityStatus r, failedChecks r)
  , testCase "6: --mayFail covers the density, but not a crash" $ do
      let src = "main = if Uniform < 0.5 then error \"mine\" else 1"
          may o = o { soMayFail = True }
      sequence_ [ do r <- check' defaultCompilerConfig (\o -> may o { soSeed = seed }) src
                     assertEqual (renderSanityReport r) [] (failedChecks r)
                     case outcomeOf SamplesInSupport Densities r of
                       Just (NotChecked NoValue why) | "mine" `isInfixOf` why -> return ()
                       o -> assertFailure (show o)
                | seed <- [1 .. 3] ]
      r <- check' defaultCompilerConfig id src
      fails r [SamplesInSupport, SamplerNeverRaises, AdmissionHolds]
      crash <- parsed src >>= \p -> sanityCheck (may (testOpts defaultCompilerConfig)) { soCompile = \conf _ -> tamper (onProb "main" (const (IRVar "nowhere"))) (compileStagesChecked conf p) } p
      assertBool (renderSanityReport crash) (sanityStatus crash == Violated)
  , testCase "6: every way for a program to raise is known by its text" $
      sequence_ [ do r <- checkPartial defaultCompilerConfig (\o -> o { soMayFail = True, soSeconds = 0.3 }) (obj ++ "main = " ++ body)
                     assertEqual (body ++ "\n" ++ renderSanityReport r) [] (failedChecks r)
                     p <- partialReads <$> parsed (obj ++ "main = " ++ body)
                     c <- either assertFailure (\env -> surveyDraws 60 (programSubject p env []) 1 50) (compile defaultCompilerConfig p)
                     assertBool (body ++ show c) (drawsRaised c > 0 && drawsCrashed c == 0)
                | body <- [ "size (if Uniform < 0.5 then Nil else Obj 1)", "if Uniform < 0.5 then error \"mine\" else 1" ] ]
  ]
  where
    obj = "data Obj = Nil | Obj size :: Int\n"
    linear conf = not (logSpace conf)
    list :: String -> Int -> String
    list entry n = "xs n = if n == 0 then [] else " ++ entry ++ " : xs (n - 1)\nmain = xs " ++ show n
    loops = IRApply (IRVar "loop_gen") (IRConst (VInt 0))
    tamper change (snaps, final) = (snaps, passOver "planted fault" change <$> final)
    -- P(ANY) stays 1, or check 7 would see it too.
    scaled :: Double -> IRExpr -> IRExpr
    scaled k e = IRLetIn "r_fault" e $ packFields WithoutBranchCount $ \field ->
      let whole = fieldOf WithoutBranchCount field (IRVar "r_fault") in case field of
        FieldProb -> IRIf (IROp OpEq whole (IRConst (VFloat 1))) whole (IROp OpMult (IRConst (VFloat k)) whole)
        _ -> whole

-- | Correct programs that used to fail at arguments the command picked, or for being slow
-- (docs-repo task sanity-check-command-picked-arguments-and-slow-programs, by its numbers).
pickedAndSlowTests :: TestTree
pickedAndSlowTests = testGroup "picked arguments and slow programs"
  [ testCase "1: a picked theta tree has every index that the program reads" $
      sequence_ [ do r <- check' defaultCompilerConfig (\o -> o { soSeconds = 3 }) src
                     assertEqual (src ++ "\n" ++ renderSanityReport r) Passed (sanityStatus r)
                | src <- [ "main ths = Normal + (theta ths @ 20)", "main ths = Normal + (theta (subtree ths @ 5) @ 1)"
                         , "main ths = Normal + (theta (subtree (subtree (subtree ths @ 30) @ 0) @ 30) @ 2)" ] ]
  , testCase "1: the tree is as wide as the program needs, as deep as there is room, and bounded" $ do
      let size (ThetaTree ts subs) = length ts + length subs + sum (map size subs)
          depth (ThetaTree _ subs) = if null subs then 0 else 1 + maximum (map depth subs) :: Int
          picked src = parsed src >>= \p -> case mainArguments p (mkStdGen 1) of
            Right [VThetaTree t] -> return t
            other -> assertFailure (show other)
      ThetaTree ts none' <- picked "main ths = Normal + (theta ths @ 20)"
      assertEqual "no subtree is read" (21, 0) (length ts, length none')
      ThetaTree _ subs <- picked "main ths = Normal + (theta (subtree ths @ 5) @ 1)"
      -- A level below the fifth, which is empty.
      assertEqual "only the fifth is filled" [False, False, False, False, False, True] [ not (null xs) | ThetaTree xs _ <- subs ]
      chain <- picked "main ths = Normal + (theta (subtree ths @ 0) @ 0)"
      assertBool "a chain is deep" (depth chain >= 32)
      wide <- picked ("main ths = Normal" ++ concat [ " + (theta (subtree ths @ " ++ show i ++ ") @ 9)" | i <- [0 .. 19 :: Int] ])
      assertBool (show (depth wide, size wide)) (depth wide >= 2 && size wide <= maxTreeValues)
      huge <- picked "main ths = Normal + (theta (subtree ths @ 1000000000) @ 1000000000)"
      assertBool (show (size huge)) (size huge <= maxTreeValues)
  , testCase "1: a picked tree that is still too small is the argument's fault, a given one the user's" $ do
      let src = "f ths n = if n == 0 then theta ths @ 0 else f (subtree ths @ 0) (n - 1)\nmain ths = Normal + f ths 50"
      r <- check' defaultCompilerConfig id src
      assertEqual (renderSanityReport r) Incomplete (sanityStatus r)
      assertBool (headlineOf r) (all (`isInfixOf` headlineOf r) ["the theta tree is too small", "pass others with -p"])
      given <- check' defaultCompilerConfig (\o -> o { soArgs = Just [VThetaTree (ThetaTree [0.5] [])] }) src
      assertEqual (renderSanityReport given) Violated (sanityStatus given)
      -- No tree has such an index.
      negative <- check' defaultCompilerConfig id "main ths = Normal + (theta ths @ -1)"
      assertEqual (renderSanityReport negative) Violated (sanityStatus negative)
  , testCase "2: a helper without parameters that raises, in every way there is" $
      sequence_ [ do let src = "data Obj = Nil | Obj size :: Int\nhelper = " ++ body ++ "\nmain = Uniform < 0.3"
                     r <- checkPartial defaultCompilerConfig id src
                     fails r [AdmissionHolds]
                     r' <- checkPartial defaultCompilerConfig (\o -> o { soMayFail = True }) src
                     assertEqual (body ++ "\n" ++ renderSanityReport r') Passed (sanityStatus r')
                | body <- [ "size Nil == 1", "if Uniform < 0.5 then size Nil else 1" ] ]
  , testCase "2: an error written into a helper is meant, unless it reaches main" $ do
      let with use = check' defaultCompilerConfig id ("nothing = error \"unreachable\"\nmain = " ++ use)
      sequence_ [ with use >>= \r -> assertEqual (use ++ "\n" ++ renderSanityReport r) Passed (sanityStatus r)
                | use <- [ "Uniform < 0.3", "if Uniform < 2.0 then Normal else nothing" ] ]
      reached <- with "if Uniform < 0.5 then 1 else nothing"
      assertBool (renderSanityReport reached) (all (`elem` failedChecks reached) [SamplerNeverRaises, AdmissionHolds])
  , testCase "3: a sum of probabilities that is cut short is no evidence" $ do
      r <- check' defaultCompilerConfig id "flips n = if n == 0 then [] else (Uniform < 0.5) : flips (n - 1)\nmain = flips 300"
      case outcomeOf SumsToOne Whole r of
        Just (NotChecked NoEvidence why) -> assertBool why ("when the time ran out" `isInfixOf` why)
        o -> assertFailure (show o)
  , testCase "4: a density too slow for a round of draws is no evidence, and the headline says what to do" $ do
      r <- check' defaultCompilerConfig id (slowSum ++ "main = f 8")
      assertEqual (renderSanityReport r) Passed (sanityStatus r)
      case outcomeOf SamplesMatch Whole r of { Just (NotChecked NoEvidence _) -> return (); o -> assertFailure (show o) }
      assertBool (headlineOf r) ("ok; no verdict: check 1 (too few draws, raise -t)" `isInfixOf` headlineOf r)
      assertBool (renderSanityReport r) ("too few for a test point; raise -t" `isInfixOf` renderSanityReport r)
  , testCase "5: what was still running at the end is reported from a tenth of the time on, with for how long" $ do
      sc <- last <$> checkRounds (continuous normals (normal 1) 1) 100 [500]
      let hung s c = c { drawPending = Just (Pending AskingDensity s) }
          sc' s = sc { scCounts = hung s (scCounts sc) }
          report x = renderSanityReport (SanityReport [] [] (Right x) [Result SamplesMatch Whole (samplesOutcome RaiseFails 4 x)] [] 4)
      assertBool (report (sc' 1.61)) (all (`isInfixOf` report (sc' 1.61)) ["density: ok", "the density of a draw was still running at the end, after 1.61 s"])
      assertBool "nothing was" (not ("still running" `isInfixOf` report sc))
      assertBool "it had only begun" (not ("still running" `isInfixOf` report (sc' 0.3)))
      assertEqual "nor there" (Held "5 queries") (concludeQueries RaiseFails 2 Densities (CutShort (Cut Densities "the density" 0.1)) noQueries { tlCompared = 5 })
      case concludeQueries RaiseFails 2 Densities (CutShort (Cut Densities "the density" 0.7)) noQueries { tlCompared = 5 } of
        Held how -> assertBool how ("the density was still running at the end, after 0.70 s" `isInfixOf` how)
        o -> assertFailure (show o)
  , testCase "6: a per-value helper that is too slow is out of time, with parameters and without" $
      sequence_ [ do r <- check' defaultCompilerConfig id (slowSum ++ helper ++ " = (if Uniform < 0.3 then 1 else 2, f 18)\nmain = Uniform < 0.3")
                     assertEqual (renderSanityReport r) Incomplete (sanityStatus r)
                     case outcomeOf PerValueAgrees Whole r of
                       -- '-p' is main's: a helper's arguments are named, and as made up.
                       Just (NotChecked OutOfTime why) -> assertEqual why ("Int -> " `isInfixOf` helper) ("its arguments were made up, and -p does not set them: (VInt " `isInfixOf` why)
                       o -> assertFailure (show o)
                | helper <- ["post :: Int -> (Enumerated Int, Float)\npost m", "post :: (Enumerated Int, Float)\npost"] ]
  , testCase "the program's own raise in a cumulative query is a violation, and allowed it is none" $
      sequence_ [ do let run' may = check' defaultCompilerConfig (\o -> o { soMayFail = may, soCompile = \conf p -> plant (onInteg "main" (const fault)) (compileStagesChecked conf p) }) mine
                     findsBy text SamplesInSupport Cumulative =<< run' False
                     allowed <- run' True
                     noFailure allowed
                     outcomeOf SamplesInSupport Cumulative allowed `is` NoAnswer
                | (fault, text) <- [(IRError "mine", "mine"), (headOfNothing, "head of an empty list")] ]
  , testCase "a raise in only one of two compiles is no disagreement where it is allowed, and else is one" $ do
      let run' may = check' defaultCompilerConfig (\o -> o { soMayFail = may, soCompile = \conf p ->
            (if optimizerLevel conf == 0 then plant (onProb "main" (const (IRError "mine"))) else id) (compileStagesChecked conf p) }) mine
      findsBy "mine" SameUnoptimized Densities =<< run' False
      allowed <- run' True
      outcomeOf SameUnoptimized Densities allowed `is` NoAnswer
  , testCase "check 7: P(ANY) may raise under --mayFail, and not else" $ do
      let onAny f = case f of { IRLambda x b -> IRLambda x (IRIf (IRUnaryOp OpIsAny (IRVar x)) (IRError "mine") b); e -> e }
          anyRaises = onGroup "main" (\g -> g { probFun = fmap (\(e, doc) -> (onAny e, doc)) (probFun g) })
          run' may = check' defaultCompilerConfig (\o -> o { soMayFail = may, soCompile = \conf p -> plant anyRaises (compileStagesChecked conf p) }) mine
      findsBy "mine" MarginalAnyIsOne Whole =<< run' False
      allowed <- run' True
      noFailure allowed
      outcomeOf MarginalAnyIsOne Whole allowed `is` NoAnswer
  , testCase "check 5: a log-space lookup that does not end is no verdict" $ do
      r <- tampered logSpace (onProb "main" (const (IRApply (IRVar "loop_gen") (IRConst (VInt 0)))))
                    "loop n = loop (n + 1)\nxs n = if n == 0 then [] else (Normal * 1000.0) : xs (n - 1)\nmain = xs 110"
      outcomeOf SamplesInSupport Densities r `is` OutOfTime
      assertEqual (renderSanityReport r) Incomplete (sanityStatus r)
  , testCase "an error is known by its whole message, an empty one included" $
      sequence_ [ do p <- parsed ("main = if Uniform < 0.5 then error \"" ++ m ++ "\" else 1")
                     assertEqual (show (m, said)) own (ownRaise p ("Error during interpretation: " ++ said))
                | (m, said, own) <- [ ("", "", True), ("", "no cumulative distribution", False), ("no", "no cumulative distribution", False), ("no", "no", True) ] ]
  ]
  where
    mine = "main = if Uniform < 0.0 then error \"mine\" else (if Uniform < 0.3 then 1 else 2)"
    slowSum = "f n = if n == 0 then Normal else (if Uniform < 0.5 then f (n - 1) else (f (n - 1)) + 1.0)\n"
    headOfNothing = IRDestruct AcHead (IRConst (constructVList []))
    plant change (snaps, final) = (snaps, passOver "planted fault" change <$> final) :: ([StageSnapshot], Either CompilerError CheckedIR)
    is o reason = case o of { Just (NotChecked why _) | why == reason -> return (); _ -> assertFailure (show o) }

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
      findsBy "which linear space can hold" SamplesInSupport Densities r
  , testCase "check 5: a cumulative probability that is no number" $ do
      r <- tampered (const True) (onInteg "main" (answer (0 / 0))) aCoin
      findsBy "cumulative" SamplesInSupport Cumulative r
  , testCase "check 7" $ tampered exact (onProb "main" (answer 0.5)) aCoin >>= finds MarginalAnyIsOne
  , testCase "check 11" $ do
      let untyped = onProb "main" (const (IROp OpPlus (IRConst (VBool True)) (IRConst (VFloat 1))))
          plant (snaps, final) = ([ s { snapValue = case v of { StageIR e -> StageIR (untyped e); _ -> v } } | s@(StageSnapshot _ v) <- snaps ], final)
      r <- check' defaultCompilerConfig (\o -> o { soCompile = \conf p -> plant (compileStagesChecked conf p) }) aCoin
      fails r [ContractHolds]
  , testCase "per-value queries" $
      tampered (const True) (onProb "main__point" (answer 0.5)) "main :: Enumerated Int\nmain = if Uniform < 0.3 then 1 else 2" >>= finds PerValueAgrees
  , testCase "check 3: a compile for --batched that crashes, and one that is refused" $ do
      let with result = check' defaultCompilerConfig (\o -> o { soCompile = \conf p -> if batched conf then result else compileStagesChecked conf p }) aCoin
      r <- with (error "boom")
      findsBy "boom" BatchedAgrees Whole r
      r' <- with ([], Left "no such shape")
      assertEqual (renderSanityReport r') (Just (NotChecked NoAnswer "no such shape")) (outcomeOf BatchedAgrees Whole r')
      noFailure r'
  ]
  where
    aCoin = "main = if Uniform < 0.3 then 1 else 2"
    exact conf = not (logSpace conf)

    -- Where the configuration is so, another program is compiled.
    planted :: (CompilerConfig -> Bool) -> IO SanityReport
    planted faulty = do
      other <- parsed "main = if Uniform < 0.4 then 1 else 2"
      check' featureConfig (\o -> o { soCompile = \conf p -> compileStagesChecked conf (if faulty conf then other else p) }) aCoin

    answer :: Double -> IRExpr -> IRExpr
    answer p _ = packFields WithoutBranchCount $ \field -> case field of
      FieldProb -> IRConst (VFloat p)
      FieldDim -> IRConst (VInt 0)
      _ -> IRConst (VBool False)

    finds c r = assertBool (renderSanityReport r) (c `elem` failedChecks r)

findsBy :: String -> Check -> Part -> SanityReport -> Assertion
findsBy text c part r = case outcomeOf c part r of
  Just (Failed whys) | any (text `isInfixOf`) whys -> return ()
  _ -> assertFailure (renderSanityReport r)

-- | Where the configuration is so, the compiled functions are changed.
tampered :: (CompilerConfig -> Bool) -> (IREnv -> IREnv) -> String -> IO SanityReport
tampered faulty change = check' defaultCompilerConfig $ \o -> o { soCompile = \conf p ->
  let (snaps, final) = compileStagesChecked conf p
  in (snaps, if faulty conf then passOver "planted fault" change <$> final else final) :: ([StageSnapshot], Either CompilerError CheckedIR) }

onProb, onInteg :: String -> (IRExpr -> IRExpr) -> IREnv -> IREnv
onProb name f = onGroup name (\g -> g { probFun = fmap (\(e, doc) -> (inLambdas f e, doc)) (probFun g) })
onInteg name f = onGroup name (\g -> g { integFun = fmap (\(e, doc) -> (inLambdas f e, doc)) (integFun g) })

onGroup :: String -> (IRFunGroup -> IRFunGroup) -> IREnv -> IREnv
onGroup name f (IREnv gs ds cs) = IREnv [ if groupName g == name then f g else g | g <- gs ] ds cs

inLambdas :: (IRExpr -> IRExpr) -> IRExpr -> IRExpr
inLambdas f e = case e of { IRLambda x b -> IRLambda x (inLambdas f b); _ -> f e }

-- | Checks 3 and 12, as far as they go without a Python.
pythonTests :: TestTree
pythonTests = testGroup "the emitted Python"
  [ testCase "no Python: the run is incomplete, and says so" $ do
      r <- check' defaultCompilerConfig (\o -> o { soEmit = realEmit, soPythons = return [], soTorchPythons = return ["/nowhere/python"] }) aCoin
      assertEqual (renderSanityReport r) Incomplete (sanityStatus r)
      sequence_ [ case outcomeOf c Whole r of
                    Just (NotChecked NoTool _) -> assertBool (headlineOf r) (checkName `isInfixOf` headlineOf r)
                    o -> assertFailure (show (c, o))
                | (c, checkName) <- [(PythonAgrees, "check 3 (Python) not run: no python3"), (BatchedAgrees, "check 3 (--batched) not run: no Python that can import torch"), (PythonLimits, "check 12 not run: Python: no python3")] ]
      assertBool "the rest is checked" (not (any (`elem` failedChecks r) [minBound .. maxBound]) && outcomeOf SamplesMatch Whole r /= Nothing)
  , testCase "a code generator that refuses is no verdict, one that crashes fails" $ do
      refused <- check' defaultCompilerConfig (\o -> o { soSeconds = 3, soEmit = \_ _ -> Left "no such shape" }) aCoin
      assertEqual (renderSanityReport refused) Passed (sanityStatus refused)
      assertBool (headlineOf refused) ("no verdict: check 3 (Python), check 3 (--batched), check 12" `isInfixOf` headlineOf refused)
      crashed <- check' defaultCompilerConfig (\o -> o { soEmit = \conf _ -> if batched conf then Left "x" else error "boom" }) aCoin
      fails crashed [PythonAgrees, PythonLimits]
  , testCase "a code generator that runs into the cap fails check 4" $ do
      r <- check' defaultCompilerConfig (\o -> o { soCompileCap = PointCap 60 100000000, soEmit = \_ _ -> Right (cycle "x") }) aCoin
      fails r [CompileCaps]
      assertBool (renderSanityReport r) ("the code generator for Python: allocated" `isInfixOf` renderSanityReport r)
  , testCase "a crash in the compile-time warnings is a finding, not a crash of the check" $ do
      -- No source is known to crash them, so the program is one no parser builds, and
      -- the compiles are another's.
      good <- parsed "main = Uniform"
      let bad = good { functions = [("main", injF "noSuchFunction" [uniform])] }
      r <- sanityCheck ((testOpts defaultCompilerConfig) { soCompile = \conf _ -> compileStagesChecked conf good }) bad
      assertBool (renderSanityReport r) ("computing the compile-time warnings crashes" `isInfixOf` renderSanityReport r)
      assertEqual (renderSanityReport r) Violated (sanityStatus r)
  , testCase "main raises at a picked argument: the module is not judged at it" $ do
      let src = "data Obj = Nil | Obj size :: Int\nmain :: Obj -> Bool\nmain o = if Uniform < 0.5 then size o == 1 else False"
      r <- checkPartial defaultCompilerConfig (\o -> o { soArgs = Nothing, soEmit = realEmit, soPythons = return [], soTorchPythons = return [] }) src
      if srArgs r /= [VADT "Nil" []] then assertFailure "take another seed" else sequence_
        [ case outcomeOf c Whole r of { Just (NotChecked NoValue _) -> return (); o -> assertFailure (show (c, o)) } | c <- [PythonAgrees, BatchedAgrees] ]
  , testCase "two answers agree in all but rounding, and only where that is evidence" $ do
      let result p d i = VTuple (VFloat p) (VTuple (VInt d) (VBool i))
          counted p n = VTuple (VFloat p) (VTuple (VInt 1) (VTuple (VFloat n) (VBool False)))
          agree logs a b = case backendAgrees logs a b of { Nothing -> "no evidence"; Just Nothing -> "agree"; Just (Just _) -> "differ" }
          vector ps dom = let t = VTensor [EFixed (length ps)] in VTuple (t (map VFloat ps)) (VTuple (t (map (const (VInt 0)) ps)) (VTuple (t (map (const (VBool False)) ps)) (t dom)))
          -- With its branch counts, under -c.
          countedVector ps ns = let t = VTensor [EFixed (length ps)] in
            VTuple (t (map VFloat ps)) (VTuple (t (map (const (VInt 0)) ps)) (VTuple (t (map VFloat ns)) (VTuple (t (map (const (VBool False)) ps)) (t (zipWith (const . VInt) [0 ..] ps)))))
          (inf, nan) = (1 / 0, 0 / 0)
      sequence_ [ assertEqual (show (logs, a, b)) want (agree logs a b) | (want, logs, a, b) <-
        [ ("agree", False, result 0.5 1 False, result (0.5 + 1e-9) 1 False)
        , ("differ", False, result 0.5 1 False, result 0.50001 1 False)
        , ("differ", False, result 1e-30 9 False, result 2e-30 9 False)
        , ("differ", False, result 0.5 1 False, result 0.5 0 False)
        , ("differ", False, result 0 0 True, result 0 0 False)
        , ("differ", False, result 0.5 1 False, VTuple (VFloat 0.5) (VTuple (VFloat 1) (VBool False)))
        , ("differ", False, result 0.5 1 False, result nan 1 False), ("no evidence", False, result nan 1 False, result 0.5 1 False)
        , ("no evidence", False, result 0 0 True, result 0 0 True), ("no evidence", False, result 1e-17 0 False, result 0 0 False)
        , ("no evidence", False, result inf 1 False, result inf 1 False), ("differ", False, result inf 1 False, result 1 1 False)
        , ("differ", False, counted 0.5 3, counted 0.5 4), ("agree", False, counted 0.5 3, counted 0.5 3), ("differ", False, counted 0.5 3, result 0.5 1 False)
        -- Logs of what linear space cannot hold.
        , ("agree", True, result (-2000) 9 False, result (-2000) 9 False), ("differ", True, result (-2000) 9 False, result (-2000.001) 9 False)
        , ("agree", True, result (-1e6) 9 False, result (-1e6 + 1e-8) 9 False), ("differ", True, result (-1e6) 9 False, result (-1e6 + 0.01) 9 False)
        , ("no evidence", True, result (-inf) 0 True, result (-inf) 0 True), ("no evidence", True, result (-inf) 0 False, result (-40) 0 False)
        , ("differ", True, result (-inf) 0 False, result (-2) 0 False)
        -- Per value: one element decides.
        , ("agree", False, vector [0.5, 0] [VInt 1, VInt 2], vector [0.5, 0] [VInt 1, VInt 2])
        , ("differ", False, vector [0.5, 0] [VInt 1, VInt 2], vector [0.5, 0.1] [VInt 1, VInt 2])
        , ("differ", False, vector [0.5, 0] [VInt 1, VInt 2], vector [0.5, 0] [VInt 1, VInt 3])
        , ("differ", False, vector [0.5, 0] [VInt 1, VInt 2], vector [0.5] [VInt 1])
        , ("no evidence", False, vector [0, 0] [VInt 1, VInt 2], vector [0, 0] [VInt 1, VInt 2])
        , ("agree", False, countedVector [0.5, 0.5] [2, 3], countedVector [0.5, 0.5] [2, 3])
        , ("differ", False, countedVector [0.5, 0.5] [2, 3], countedVector [0.5, 0.5] [2, 4])
        , ("differ", False, countedVector [0.5, 0.5] [2, 3], countedVector [0.5, 0.4] [2, 3])
        , ("differ", False, countedVector [0.5, 0.5] [2, 3], vector [0.5, 0.5] [VInt 0, VInt 1]) ] ]
  , testCase "raises of the module's sampler alone: a stray one may be the program's, many are not" $ do
      let blamed made raised interpreted = isJust (raiseProblem interpreted (OwnRaises made raised 0 (if raised > 0 then Just "mine" else Nothing)))
      assertEqual "blamed" [False, False, True, True, False, True, False]
        [ blamed 1000 0 20000, blamed 1000 1 20000, blamed 1000 5 20000, blamed 1000 1000 20000
        , blamed 1000 5 100, blamed 1000 1000 100, blamed 1000 1000 0 ]
      -- Few draws by the interpreter: the exact probability, which a power of the module's
      -- share of the draws (e^-7 for 7) does not come near.
      sequence_ [ assertEqual (show (interpreted, made, raised)) want (blamed made raised interpreted) | (interpreted, made, raised, want) <-
        [ (0, 49, 49, False), (1, 49, 49, False), (2, 49, 49, True), (7, 49, 49, True)  -- 1/50, 1/1275, 4e-9
        , (3, 10, 10, False), (4, 10, 10, True)                                         -- 1/286, 1/1001
        , (1, 998, 998, False), (1, 1000, 1000, True)                                   -- 1/999, 1/1001
        , (7, 3, 3, False), (7, 4, 4, False), (7, 6, 6, True)                           -- 1/120, 1/330, 1/1716
        , (7, 49, 25, False), (7, 49, 40, True)                                         -- 0.012, 5e-5
        , (100, 49, 1, False), (100, 49, 6, False), (100, 49, 7, True) ] ]              -- 0.33, 0.0010, 0.0003
  , testCase "arguments: a Symbol is a column wherever it is, and a tensor of any rank a flat list" $ do
      let decls = [ADTDecl "Scene" [("Empty", []), ("Scene", [("img", TSymbol), ("rest", TADT "Scene")])] Nothing, ADTDecl "Obj" [("Nil", []), ("Obj", [("size", TInt)])] Nothing]
          symbol n = VTuple (VInt 0) (VInt n)
          column n = "_sym(\"t i0 i" ++ show (n :: Integer) ++ "\", _n)"
          batch t v = backendArguments decls Batched [t] [v]
          scene = TADT "Scene"
      sequence_ [ assertEqual (show t) (Right [want]) (batch t v) | (t, v, want) <-
        [ (TSymbol, symbol 7, column 7)
        , (scene, VADT "Scene" [symbol 7, VADT "Scene" [symbol 8, VADT "Empty" []]], "Scene(" ++ column 7 ++ ", Scene(" ++ column 8 ++ ", Empty()))")
        , (TEither TSymbol TInt, VEither (Left (symbol 7)), "Left(" ++ column 7 ++ ")"), (TEither TSymbol TInt, VEither (Right (VInt 3)), "Right(3)")
        , (ListOf (Tuple TInt TSymbol), constructVList [VTuple (VInt 1) (symbol 7)], "toList([T(1, " ++ column 7 ++ ")])")
        , (TADT "Obj", VADT "Obj" [VInt 1], "Obj(1)")
        , (Tuple TInt (TTensor [EFixed 2, EFixed 2] TInt), VTuple (VInt 0) (VTensor [EFixed 2, EFixed 2] (map VInt [1 .. 4])), "T(0, [1, 2, 3, 4])") ] ]
      assertBool "no batched form" (isLeft (batch (TTensor [EFixed 1] TSymbol) (VTensor [EFixed 1] [symbol 7])))
      assertEqual "a scalar module takes it as it is" (Right ["Scene(T(0, 7), Empty())"]) (backendArguments decls Scalar [scene] [VADT "Scene" [symbol 7, VADT "Empty" []]])
  , testCase "a value makes the trip to Python and back, whatever is in it" $ do
      let deep n = foldr (\_ v -> VEither (Left v)) (VFloat 0.1) [1 .. n :: Int]
          values = [ VFloat (-1e-300), VFloat (1 / 0), VInt (-3), VBool True, VUnit, VTuple (VInt 1) (VTuple VUnit (VBool False)), VEither (Right (VInt 2))
                   , constructVList [VFloat 1, VFloat 2], constructVList [], VTensor [EFixed 2] [VFloat 1, VInt 2], VADT "Obj" [VInt 1, VADT "Nil" []], VADT "None" [], VADT "None_" [], deep 5000 ]
      sequence_ [ assertEqual (take 80 (show v)) (Right v) (valueTokens v >>= parseValueTokens) | v <- values ]
      assertBool "and what has no form there is refused" (either (const True) (const False) (valueTokens (VTensor [EFixed 1, EFixed 1] [VInt 1])))
  ]
  where
    aCoin = "main = if Uniform < 0.3 then 1 else 2"

-- | For a run whose time limits may be hit: a pause of the test process of half a second
-- is enough.
noFailure :: SanityReport -> Assertion
noFailure r = assertEqual (renderSanityReport r) [] (failedChecks r)

headlineOf :: SanityReport -> String
headlineOf = last . lines . renderSanityReport

realEmit :: CompilerConfig -> CheckedIR -> Either CompilerError String
realEmit = soEmit (defaultSanityOpts defaultCompilerConfig)

-- | What is reported and never fails the command.
adviceTests :: TestTree
adviceTests = testGroup "warnings"
  [ testCase "rewrites: a correct program has none, a network included" $
      sequence_ [ do r <- check' defaultCompilerConfig (\o -> o { soSeconds = 5 }) src
                     let a = advice "rewrites" r
                     assertBool (show a) (not (adWarns a) && "answer alike" `isInfixOf` adText a && not ("0 answer" `isInfixOf` adText a))
                | src <- [aCoin, "neural net :: (Symbol -> Int) of [0, 1, 2]\nmain s = net s + net s"] ]
  , testCase "rewrites: one that answers differently, crashes or does not end warns or is named, and the run passes" $
      sequence_ [ do p <- parsed src
                     other <- parsed "main = if Uniform < 0.4 then 1 else 2"
                     let onRewritten f o = o { soCompile = \conf q -> if show q == show p then compileStagesChecked conf q else f conf }
                     r <- check' defaultCompilerConfig (onRewritten (fault other)) src
                     let a = advice "rewrites" r
                     assertBool (what ++ ": " ++ show a) (adWarns a == warns && what `isInfixOf` adText a)
                     noFailure r
                     assertEqual (headlineOf r) (sanityStatus r { srAdvice = [] }) (sanityStatus r)
                     assertEqual (headlineOf r) warns ("warnings: rewrites" `isInfixOf` headlineOf r)
                | (what, warns, src, fault) <-
                    [ ("do not", True, aCoin, \other conf -> compileStagesChecked conf other)
                    , ("boom", True, aCoin, \_ _ -> error "boom")
                    , ("have no answer", False, aCoin, \_ _ -> ([], Left "refused"))
                    , ("the time ran out", False, aCoin, \_ _ -> endless 1 `seq` ([], Left "never")) ] ]
  , testCase "rewrites: one that cannot be made is a warning, and the ones before it count" $
      sequence_ [ do r <- check' defaultCompilerConfig (\o -> o { soRewrites = rewrites }) aCoin
                     let a = advice "rewrites" r
                     assertBool (show a) (adWarns a && all (`isInfixOf` adText a) ["1 answer alike", "1 crash", "making it crashes: boom"])
                     noFailure r
                | rewrites <- [ \p -> ("same", p) : error "boom", \p -> [("same", p), ("broken", error "boom")] ] ]
  , testCase "duplication: a piece copied many times warns, and the run passes" $ do
      few <- check' defaultCompilerConfig id aCoin
      assertBool (show (advice "duplication" few)) (not (adWarns (advice "duplication" few)))
      let piece = foldr (\k e -> IROp OpPlus (IRConst (VFloat k)) e) (IRConst (VFloat 1)) [1 .. 40]
          copies = foldr (\_ e -> IROp OpPlus piece e) (IRConst (VFloat 0)) [1 .. 100 :: Int]
          copied = onProb "main" (IRLetIn "r_copies" copies)
      many <- check' defaultCompilerConfig (\o -> o { soSeconds = 3, soCompile = \conf p -> let (snaps, final) = compileStagesChecked conf p
                                                                          in (snaps, if optimizerLevel conf == 0 then passOver "planted copies" copied <$> final else final) }) aCoin
      let a = advice "duplication" many
      assertBool (show a) (adWarns a && "occurs 100 times in main's prob" `isInfixOf` adText a && "optimized" `isInfixOf` adText a)
      assertEqual (renderSanityReport many) Passed (sanityStatus many)
      assertBool (headlineOf many) ("ok; " `isInfixOf` headlineOf many && "warnings: duplication" `isInfixOf` headlineOf many)
  ]
  where
    aCoin = "main = if Uniform < 0.3 then 1 else 2"
    advice name r = case [ a | a <- srAdvice r, adName a == name ] of
      [a] -> a
      as -> error (show as)

-- | Checks 3 and 12 on real modules. These run Python, one half of them with torch, so
-- they are in @Slow.Backends@ ("BackendTier").
sanityBackendTests :: TestTree
sanityBackendTests = testGroup "the emitted Python, run"
  [ testCase "every kind of program agrees on both backends" $
      sequence_ [ do r <- run conf id src
                     sequence_ [ assertBool (src ++ "\n" ++ renderSanityReport r) (held (outcomeOf c p r)) | (c, p) <- wanted ]
                | (conf, wanted, src) <-
                    [ (defaultCompilerConfig, both, "main = if Uniform < 0.4 then left (Uniform < 0.3) else right (Normal, Uniform * 2.0)")
                    , (defaultCompilerConfig, both, "neural net :: (Symbol -> Int) of [0, 1, 2]\nmain :: Symbol -> (Enumerated Int, Bool)\n\
                                                    \main s = draw k = net s in (k, if k == 1 then Uniform < 0.2 else Uniform < 0.7)")
                    , (defaultCompilerConfig, both, "neural net :: (Tensor[3] Float -> Int) of [0, 1, 2]\nmain x = net x + net x")
                    , (defaultCompilerConfig, both, "neural net :: ((Float, Float) -> Float)\nmain x = net (x, 0.5) + Normal")
                    , (defaultCompilerConfig { topKThreshold = Just 0.1, countBranches = True }, both, "main = (if Uniform < 0.05 then 1 else 2) + (if Uniform < 0.5 then 1 else 2)")
                    , (defaultCompilerConfig { logSpace = True }, [(PythonAgrees, Densities), (BatchedAgrees, Densities)], "xs n = if n == 0 then [] else (Normal * 1000.0) : xs (n - 1)\nmain = xs 110")
                    , (defaultCompilerConfig, [(PythonAgrees, Densities), (BatchedAgrees, Densities)], "data Obj = Nil | Obj size :: Float\nmain = [if Uniform < 0.5 then Nil else Obj Normal, Nil]") ] ]
  , testCase "a wrong answer fails: a probability, a dimension, a flag, a cumulative value" $
      sequence_ [ do r <- run defaultCompilerConfig (appending (\_ -> unlines
                            [ "_right = main." ++ method, "def _wrong(*a):", "  r = _right(*a)", "  return " ++ wrong, "main." ++ method ++ " = _wrong" ])) "main = Uniform * 2.0"
                     assertEqual (what ++ "\n" ++ renderSanityReport r) [(PythonAgrees, part), (BatchedAgrees, part)] [ (c, p) | Result c p (Failed _) <- srResults r ]
                     -- The difference, not a crash of the planted code.
                     sequence_ [ findsBy "the interpreter has VTuple" c part r | c <- [PythonAgrees, BatchedAgrees] ]
                | (what, part, method, wrong) <-
                    [ ("probability", Densities, "forward", "T(r.t1 * 1.0001, r.t2)")
                    , ("dimension", Densities, "forward", "T(r.t1, T(r.t2.t1 + 1, r.t2.t2))")
                    , ("flag", Densities, "forward", "T(r.t1, T(r.t2.t1, r.t2.t2 == False))")
                    , ("cumulative", Cumulative, "integrate", "T(r.t1 * 0.999, r.t2)") ] ]
  , testCase "a fault of the batched compile alone is found, whatever its interpreter says" $ do
      other <- parsed "main = Uniform * 4.0"
      r <- run defaultCompilerConfig (\o -> o { soCompile = \conf p -> compileStagesChecked conf (if batched conf then other else p) }) "main = Uniform * 2.0"
      fails r [BatchedAgrees]
      findsBy "the interpreter has VTuple (VFloat 0.5) (VTuple (VInt 1) (VBool False)), the module VTuple (VFloat 0.25)" BatchedAgrees Densities r
  , testCase "an answer where the interpreter refuses to give one fails" $ do
      let src = "data Obj = Nil | Obj size :: Float\nmain = [if Uniform < 0.5 then Nil else Obj Normal]"
      refused <- run defaultCompilerConfig id src
      sequence_ [ case outcomeOf c Cumulative refused of { Just (NotChecked NoAnswer _) -> return (); o -> assertFailure (show (c, o)) } | c <- [PythonAgrees, BatchedAgrees] ]
      answered <- run defaultCompilerConfig (appending (const "main.integrate = lambda *a: T(0.5, T(0, False))")) src
      sequence_ [ findsBy "the interpreter does not answer (Error during interpretation: cdf(): no cumulative distribution" c Cumulative answered | c <- [PythonAgrees, BatchedAgrees] ]
  , testCase "a module that raises, exits, does not load or does not end" $ do
      let emitting f o = o { soEmit = \conf e -> f conf <$> realEmit conf e }
          onlyScalar f conf src = if batched conf then src else f src
          method body = (++ "\nmain.forward = lambda *a: " ++ body ++ "\n")
          outcome f = do { r <- run defaultCompilerConfig (emitting (onlyScalar f)) aCoin; return (r, [ (p, o) | Result PythonAgrees p o <- srResults r ]) }
          failsWith why f = outcome f >>= \(r, os) -> assertBool (why ++ "\n" ++ renderSanityReport r) (or [ any (why `isInfixOf`) whys | (_, Failed whys) <- os ] && sanityStatus r == Violated)
      failsWith "ZeroDivisionError" (method "1 / 0")
      failsWith "the Python process ended" (method "__import__('os')._exit(3)")
      failsWith "loading the module raises" ("1 / 0\n" ++)
      failsWith "the module VUnit" (method "None")
      (r, os) <- outcome (method "(lambda f: f(f))(lambda f: [None for _ in iter(int, 1) if _])")
      assertBool (renderSanityReport r) (sanityStatus r == Incomplete && or [ True | (Densities, NotChecked OutOfTime _) <- os ])
      -- A module that prints is not misread.
      (printing, _) <- outcome ("print('ok f1.0')\n" ++)
      noFailure printing
  , testCase "a fault that only a batch of several shows" $ do
      let firstOnly src = src ++ "\n_fwd = main.forward\ndef _first(x, *a):\n  r = _fwd(x, *a)\n  return T(r.t1[:1].expand(r.t1.shape), r.t2) if torch.is_tensor(r.t1) and r.t1.dim() else r\nmain.forward = _first\n"
      r <- run defaultCompilerConfig (\o -> o { soEmit = \conf e -> (if batched conf then firstOnly else id) <$> realEmit conf e }) "main = Normal"
      fails r [BatchedAgrees]
  , testCase "check 12: a module past a limit fails it, one past a margin does not" $ do
      let appended text = \o -> o { soEmit = \conf e -> (if batched conf then id else (++ "\n" ++ text ++ "\n")) <$> realEmit conf e }
          nested n = "_x = " ++ replicate n '(' ++ "1" ++ replicate n ')'
          chain n = "if main is None: pass\n" ++ concat (replicate n "elif main is None: pass\n")
      past <- run defaultCompilerConfig (appended (nested 170)) aCoin
      fails past [PythonLimits]
      assertBool (renderSanityReport past) ("Python: bracket nesting 170 is past 160" `isInfixOf` renderSanityReport past)
      broken <- run defaultCompilerConfig (appended "def") aCoin
      fails broken [PythonAgrees, PythonLimits]
      margin <- run defaultCompilerConfig (appended (chain 3000)) aCoin
      noFailure margin
      assertBool (renderSanityReport margin) ("a Python with less room may not load it: elif chain" `isInfixOf` renderSanityReport margin)
  , testCase "a raise at a picked argument is not the module's fault, and at a given one it is" $ do
      -- The batched module reads both elements of the list, the interpreter the one it needs.
      let src = "nth k xs = case xs of { [] -> 0; h : t -> if k == 0 then h else nth (k - 1) t }\nneural pick :: (Symbol -> Int) of [0, 1]\n\
                \main :: Symbol -> [Int] -> (Int, Int)\nmain p xs = draw s = pick p in (s, nth s xs)"
          at = VTuple (VInt 0) (VInt 5)
          raisingAt args = run defaultCompilerConfig (\o -> o { soArgs = args, soMayFail = True, soEmit = \conf e ->
            (if batched conf then (++ "\ndef _short(*a): raise IndexError('InferenceList index out of range')\nmain.forward = _short\n") else id) <$> realEmit conf e }) src
      picked <- raisingAt Nothing
      assertBool (renderSanityReport picked) (BatchedAgrees `notElem` failedChecks picked)
      given <- raisingAt (Just [at, constructVList [VInt 3, VInt 4]])
      assertBool (renderSanityReport given) (BatchedAgrees `elem` failedChecks given)
  , testCase "a picked theta tree reaches the module, and only a batched one is excused for reading past its end" $ do
      let short o = o { soEmit = \conf e -> (++ "\ndef _short(*a): raise IndexError('list index out of range')\nmain.forward = _short\n") <$> realEmit conf e }
          deep = "main ths = Normal + (theta (subtree ths @ 5) @ 20)"
          flat = "main ths = Normal + (theta ths @ 20)"
      sequence_ [ do r <- run defaultCompilerConfig (\o -> o { soArgs = Nothing }) src
                     sequence_ [ assertBool (src ++ "\n" ++ renderSanityReport r) (held (outcomeOf c p r)) | (c, p) <- both ]
                | src <- [deep, flat] ]
      -- Whatever the program reads: a batched module evaluates the arm it does not take.
      sequence_ [ run defaultCompilerConfig short src >>= (`fails` [PythonAgrees]) | src <- [deep, flat] ]
      given <- run defaultCompilerConfig (short . (\o -> o { soArgs = Just [VThetaTree (ThetaTree (replicate 21 0.5) [])] })) flat
      fails given [PythonAgrees, BatchedAgrees]
  , testCase "a Python without torch is no batched backend, and the next one is tried" $ do
      pythons <- soPythons (defaultSanityOpts defaultCompilerConfig)
      r <- run defaultCompilerConfig (\o -> o { soTorchPythons = return ["/nowhere/python"] }) aCoin
      assertBool (renderSanityReport r) (sanityStatus r == Incomplete && held (outcomeOf PythonAgrees Densities r))
      r' <- run defaultCompilerConfig (\o -> o { soPythons = return ("/nowhere/python" : pythons), soTorchPythons = ("/nowhere/python" :) <$> soTorchPythons o }) aCoin
      assertBool (renderSanityReport r') (held (outcomeOf PythonAgrees Densities r') && held (outcomeOf BatchedAgrees Densities r'))
  , testCase "topK: rounding at the cutoff is no disagreement, another cutoff is" $ do
      let scaled by o = o { soEmit = \conf e -> (++ "\n_fwd = main.forward\nmain.forward = lambda x, acc, cutoff, *a: _fwd(x, acc, cutoff * " ++ by ++ ", *a)\n") <$> realEmit conf e }
          topK by p = run defaultCompilerConfig { topKThreshold = Just 0.1 } (scaled by) ("main = if Uniform < " ++ p ++ " then 1 else 2")
      rounded <- topK "(1 + 1e-12)" "0.1"
      assertEqual (renderSanityReport rounded) [] (failedChecks rounded)
      other <- topK "1.5" "0.12"
      fails other [PythonAgrees, BatchedAgrees]
  , testCase "the module's own draws: a wrong one fails, in either backend and in log space" $
      sequence_ [ do r <- run conf (appending (\c -> "main.generate = lambda *a: " ++ (if batched c then "torch.full((a[-1],), 5.0, dtype=torch.float64)" else "5.0"))) "main = Uniform * 2.0"
                     assertEqual (renderSanityReport r) [(PythonAgrees, Drawn), (BatchedAgrees, Drawn)] [ (c, p) | Result c p (Failed _) <- srResults r ]
                     sequence_ [ findsBy "the module draws VFloat 5.0, and its own density there is " c Drawn r | c <- [PythonAgrees, BatchedAgrees] ]
                | conf <- [defaultCompilerConfig, defaultCompilerConfig { logSpace = True }, defaultCompilerConfig { topKThreshold = Just 0.1 }] ]
  , testCase "the module's own draws: what is no fault" $ do
      let drawn r = [ outcomeOf c Drawn r | c <- [PythonAgrees, BatchedAgrees] ]
          reason o = case o of { Just (NotChecked why _) -> Just why; _ -> Nothing }
      -- topK prunes the density of one draw in twenty, and half the draws raise by design.
      pruned <- run defaultCompilerConfig { topKThreshold = Just 0.2 } id "main = if Uniform < 0.05 then 1 else 2"
      assertBool (renderSanityReport pruned) (all held (drawn pruned))
      allowed <- run defaultCompilerConfig (\o -> o { soMayFail = True }) "main = if Uniform < 0.5 then error \"mine\" else 1"
      noFailure allowed
      -- Without '--mayFail' it is the program that fails, not the modules.
      raising <- run defaultCompilerConfig id "main = if Uniform < 0.5 then error \"mine\" else 1"
      assertBool (renderSanityReport raising) (SamplerNeverRaises `elem` failedChecks raising && all (`notElem` failedChecks raising) [PythonAgrees, BatchedAgrees])
      -- A function has no form outside the module. Check 5 judges the program.
      function <- run defaultCompilerConfig id "main = (\\y -> (\\x -> x, y)) 1.0"
      fails function [SamplesInSupport]
      -- A density that linear space cannot hold, and a batched module that cannot draw.
      let xs n = "xs n = if n == 0 then [] else (Normal * 1000.0) : xs (n - 1)\nmain = xs " ++ show (n :: Int)
      tiny <- run defaultCompilerConfig id (xs 110)
      noFailure tiny
      assertEqual (renderSanityReport tiny) [Just NoEvidence, Just NoAnswer] (map reason (drawn tiny))
      noFailure =<< run defaultCompilerConfig (\o -> o { soSeed = 7 }) (xs 3)
  , testCase "the module's own raise counts like the interpreter's" $ do
      let raising o = o { soEmit = \conf e -> (++ "\ndef _raise(*a): raise Exception('mine')\nmain.generate = _raise\n") <$> realEmit conf e }
          src = "main = if Uniform < 0.0 then error \"mine\" else (if Uniform < 0.3 then 1 else 2)"
      -- The interpreter's sampler never raises, so the module is wrong to.
      r <- run defaultCompilerConfig raising src
      fails r [PythonAgrees, BatchedAgrees]
      -- '--mayFail' does not change that.
      allowed <- run defaultCompilerConfig (raising . (\o -> o { soMayFail = True })) src
      fails allowed [PythonAgrees, BatchedAgrees]
      findsBy "the interpreter's sampler raised in none of " PythonAgrees Drawn allowed
      -- It is excused where the interpreter raises too.
      shared <- run defaultCompilerConfig (raising . (\o -> o { soMayFail = True })) "main = if Uniform < 0.3 then error \"mine\" else 1"
      noFailure shared
      -- At a picked argument there is no telling whose fault it is.
      picked <- run defaultCompilerConfig (raising . (\o -> o { soArgs = Nothing })) "main x = if x < 0.0 then error \"mine\" else Normal + x"
      noFailure picked
      assertEqual (renderSanityReport picked) Incomplete (sanityStatus picked)
  , testCase "a module that reads past the end of a theta tree is excused where the interpreter does so too" $ do
      -- The tree ends after 33 levels, which one draw in five gets to.
      let src = "main ths = if Uniform < 0.05 then [] else (Normal + (theta ths @ 0)) : main (subtree ths @ 0)"
          mayFail o = o { soMayFail = True, soSeconds = 5 }
          past o = o { soEmit = \conf e -> (++ "\ndef _raise(*a): raise IndexError('list index out of range')\nmain.generate = _raise\n") <$> realEmit conf e }
      r <- run defaultCompilerConfig (\o -> (mayFail o) { soArgs = Nothing }) src
      assertBool (renderSanityReport r) (all (`notElem` failedChecks r) [PythonAgrees, BatchedAgrees])
      -- Not where the interpreter never does, nor in a program that reads no tree.
      sequence_ [ do wrong <- run defaultCompilerConfig (past . (\o -> (mayFail o) { soArgs = Just as })) other
                     findsBy "list index out of range" PythonAgrees Drawn wrong
                | (as, other) <- [([VThetaTree (ThetaTree [0.5] [])], "main ths = Normal + (theta ths @ 0)"), ([], "main = if Uniform < 0.3 then error \"mine\" else 1")] ]
  , testCase "a sampler that raises only in batches is wrong, and a rare raise in one is not" $ do
      let inBatches c = if not (batched c) then "" else "_gen = main.generate\ndef _batch(*a):\n  if a[-1] > 1: raise IndexError('list index out of range')\n  return _gen(*a)\nmain.generate = _batch\n"
      wrong <- run defaultCompilerConfig (appending inBatches) "main = if Uniform < 0.3 then 1 else 0"
      fails wrong [BatchedAgrees]
      findsBy "only in batches" BatchedAgrees Drawn wrong
      -- Single draws made in place of a batch are others, so they rarely repeat its raise.
      sequence_ [ do r <- run defaultCompilerConfig (\o -> o { soMayFail = True, soSeed = seed }) "main = if Uniform < 0.01 then error \"mine\" else Normal"
                     assertEqual (renderSanityReport r) [] (failedChecks r)
                | seed <- [1, 2] ]
  , testCase "few draws of the interpreter's: a module that always raises is still wrong" $ do
      -- Check 1 gets a handful of draws here, too few to blame the module by: the others count.
      let src = "trans fog = if fog then Uniform < 0.9 else Uniform < 0.2\nwalk n fog = if n == 0 then fog else walk (n - 1) (trans fog)\n\
                \main = if walk 13 False then Normal else (if walk 13 False then Normal + 2.0 else Normal + 1.0)"
      r <- run defaultCompilerConfig { noIntegrate = True } (\o -> appending (const "def _raise(*a): raise IndexError('InferenceList index out of range')\nmain.generate = _raise") o { soSeed = 1 }) src
      findsBy "the interpreter's sampler raised in none of " PythonAgrees Drawn r
  , testCase "a constructor without fields, or with a Python word for its name, makes the trip" $ do
      r <- run defaultCompilerConfig (\o -> o { soArgs = Nothing }) "data C = Red | None | Both l::C, r::C\nmain = if Uniform < 0.3 then None else (if Uniform < 0.5 then Red else Both None Red)"
      assertBool (renderSanityReport r) (held (outcomeOf PythonAgrees Drawn r))
  -- Compiler bugs, by their docs-repo tasks. Once one is fixed, its program passes: turn
  -- the case into one that says so.
  , testCase "known issue: text-backends-uncurry-lambdas-and-application-chains" $ do
      r <- run defaultCompilerConfig id "scale c = draw c2 = c in \\x -> x * c2\nmain = map (scale 2.0) [Uniform, Uniform]"
      findsBy "the module's generate raises TypeError: Scale.generate() missing 1 required positional argument" PythonAgrees Drawn r
      findsBy "the module's generate raises TypeError: Scale.generate() missing 2 required positional arguments" BatchedAgrees Drawn r
      arms <- run defaultCompilerConfig id "main = draw f = if Uniform < 0.5 then (\\x -> \\y -> x + y) else (\\x -> if Uniform < 0.5 then (\\y -> y) else (\\y -> x)) in f 1.0 3.0"
      findsBy "takes 1 positional argument but 2 were given" PythonAgrees Drawn arms
  , testCase "known issue: batched-isclose-tolerance-ignores-cancellation" $ do
      -- x is recovered as (x + y) - y, whose rounding error is that of the sum.
      r <- run defaultCompilerConfig (appending (\c -> if batched c then "main.generate = lambda n: T(torch.full((n,), 1.0343795897633257, dtype=torch.float64), T(torch.full((n,), 6.240748315828748e-2, dtype=torch.float64), torch.full((n,), 0.9719721066050383, dtype=torch.float64)))" else ""))
               "main = draw x = Uniform in draw y = Uniform in (x+y, (x, y))"
      findsBy "and its own density there is 0.0, but its log is 0.0" BatchedAgrees Drawn r
  , testCase "known issue: batched-generate-raises-for-an-untaken-error-helper" $ do
      r <- run defaultCompilerConfig id "nothing = error \"unreachable\"\nmain = if Uniform < 2.0 then Normal else nothing"
      findsBy "ValueError: nothing.generate: result is an unmasked poison()" BatchedAgrees Drawn r
      assertBool (renderSanityReport r) (held (outcomeOf PythonAgrees Drawn r))
  , testCase "nothing is agreement where there is nothing to compare" $ do
      -- 2^-60 is below what a probability's tolerance can show.
      r <- run defaultCompilerConfig id "xs n = if n == 0 then [] else (Uniform < 0.5) : xs (n - 1)\nmain = xs 60"
      sequence_ [ case outcomeOf c Densities r of { Just (NotChecked NoEvidence _) -> return (); o -> assertFailure (show (c, o)) } | c <- [PythonAgrees, BatchedAgrees] ]
  ]
  where
    aCoin = "main = if Uniform < 0.3 then 1 else 2"
    real o = o { soEmit = realEmit }
    run conf f = check' conf (f . real)
    held o = case o of { Just (Held _) -> True; _ -> False }
    both = [ (c, p) | c <- [PythonAgrees, BatchedAgrees], p <- [Densities, Cumulative] ]
    appending text o = o { soEmit = \conf e -> (++ "\n" ++ text conf) <$> realEmit conf e }

-- | Whose fault is a raise, and are the draws the seed's?
admissionTests :: TestTree
admissionTests = testGroup "admission"
  [ testCase "a helper that raises at the argument made up for it, in any mode, is no crash" $ do
      -- isBig is run at Nil, where it raises or not by the toss of its coin.
      p <- partialReads <$> parsed "data Obj = Nil | Obj size :: Int\nisBig :: Obj -> Bool\n\
                  \isBig o = if Uniform < 0.5 then size o == 1 else False\nmain = isBig (Obj 1)"
      let at seed = admissionCheck defaultCompilerConfig seed p []
      reports <- mapM at [1 .. 10]
      assertEqual "violations" [] (map renderViolation (concatMap violations reports))
      let modes = [ Admission.ckMode c | Checked _ cs <- reports, c <- cs, Admission.Skipped _ <- [Admission.ckOutcome c] ]
      assertBool (show modes) (all (`elem` modes) [Admission.ModeGenerate, Admission.ModeProbability])
      again <- mapM at [1 .. 10]
      assertEqual "the same seed, the same draws" (map show reports) (map show again)
  , testCase "a raise with no argument to blame is reported apart from the contract" $ do
      p <- partialReads <$> parsed "helper = head []\nmain = Uniform < 0.3"
      r <- admissionCheck defaultCompilerConfig 1 p []
      assertEqual "no violation" [] (violations r)
      assertEqual "raises" ["helper"] (nub (map Admission.ckFunction (ownRaises r)))
      assertBool "names it" (all (("raises, with no made-up argument to blame: head of an empty list" `isInfixOf`) . renderViolation) (ownRaises r))
  , testCase "main's arguments are real: an accessor that raises there is a crash, unless main may fail" $ do
      p <- partialReads <$> parsed "data Obj = Nil | Obj size :: Int\nmain = size (if Uniform < 0.5 then Nil else Obj 1)"
      reports <- mapM (\seed -> admissionCheck defaultCompilerConfig seed p []) [1 .. 10]
      assertBool "some crash" (any (not . null . violations) reports)
      tp <- admissionVerdicts defaultCompilerConfig p >>= either assertFailure return
      excused <- mapM (\seed -> admissionReport (AdmissionOpts (fmap Just) (fmap Just) (mkStdGen seed) True False)
                                                defaultCompilerConfig p [[]] tp (Right (compile defaultCompilerConfig p))) [1 .. 10]
      assertEqual "excused" [] [ renderViolation c | r <- excused, c <- violations r, Admission.ckMode c == Admission.ModeGenerate ]
  , testCase "a compile that crashed is blamed on no variant if the generate-only one is cut short" $ do
      p <- parsed "main = Uniform < 0.3"
      tp <- admissionVerdicts defaultCompilerConfig p >>= either assertFailure return
      cut <- admissionReport (AdmissionOpts (fmap Just) (const (return Nothing)) (mkStdGen 1) False False)
                             defaultCompilerConfig p [[]] tp (Left (toException (ErrorCall "boom")))
      assertEqual "cut short" [Admission.ModeCompile] (map Admission.ckMode (violations cut))
      whole <- admissionReport (AdmissionOpts (const (return Nothing)) (fmap Just) (mkStdGen 1) False False)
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
        Just r' | Just (Failed whys) <- outcomeOf CompileCaps Whole r', any ("the heap outgrew" `isInfixOf`) whys -> return ()
        other -> assertFailure (maybe "still running" renderSanityReport other)
  ]

-- | Never ends. The big steps allocate, without which a time limit could not stop it, and
-- every other test would wait for it at the next garbage collection.
endless :: Integer -> Double
endless n = if n < 0 then 0 else endless (n + 2 ^ (64 :: Int))

-- ---------------------------------------------------------------------------
-- Closed forms

closedForm :: (StdGen -> IRValue) -> (IRValue -> Either String (Double, Int)) -> Subject
closedForm draw density = Subject draw density (const False)

-- | A sampler and a density over the @d@ entries of a list.
continuous :: (Int -> StdGen -> [Double]) -> ([Double] -> Double) -> Int -> Subject
continuous sampler density d = closedForm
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
twoScales w narrow wide w' = closedForm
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
onLine = closedForm (\g -> let x = head (normals 1 g) in VTuple (VFloat x) (VFloat (x + x)))
                 (\v -> case v of
                     VTuple (VFloat x) _ -> Right (normal 1 [x], 1)
                     _ -> Left "not a pair")

-- | Raises on a fifth of its draws; the density is of what is left.
failing :: Subject
failing = closedForm (\g -> let (g1, g2) = split g in
                           if coin 0.2 g1 then VError "no sample" else VFloat (head (normals 1 g2)))
                  (float (\x -> (0.8 * normal 1 [x], 1)))

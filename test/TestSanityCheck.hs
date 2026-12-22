-- | Check 1 of the @sanity-check@ command: samples against the density
-- ("SPLL.SanityCheck.SampleDensity", "SPLL.SanityCheck"; docs-repo task
-- sanity-check-command-samples-match-density). The closed-form cases and what they
-- must show come from the design's prototype
-- (@prototypes/sanity-check-command/smooth_check_sim.py@ in the docs repo). Seeds
-- are fixed, so a case is as reproducible as any other test.
module TestSanityCheck (sanityCheckTests) where

import Data.List (isInfixOf, unfoldr)
import System.Random (StdGen, mkStdGen, random, randomR, split)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertBool, assertEqual, assertFailure, testCase)

import SPLL.CompilerConfig (defaultCompilerConfig)
import SPLL.IntermediateRepresentation (IRValue)
import SPLL.IR.Value (GenericMultiValue(..), GenericValue(..), constructVList)
import SPLL.Lang.Types (Program)
import SPLL.Parser (tryParseProgram)
import SPLL.PartitionPlan (PartitionPlan(..))
import SPLL.Prelude (compile)
import SPLL.SanityCheck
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
      , d <- [1, 4] ]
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
          assertEqual "message" (Just "no sample") (scRaise sc)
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
      ]
  , testGroup "programs"
      [ testCase "a compiled program matches itself" $ do
          s <- subjectOf "main = if Uniform < 0.4 then left (Uniform < 0.3) else right (Normal, Uniform * 2.0)"
          matchAfter [500, 2000] s >>= high
      , testCase "a compiled program does not match another's density" $ do
          a <- subjectOf "main = (Normal, Uniform < 0.3)"
          b <- subjectOf "main = (Normal * 1.2, Uniform < 0.3)"
          matchAfter [2000, 8000] a { subjectDensity = subjectDensity b } >>= low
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
  ]
  where
    rounds = [500, 2000]
    high, low :: Double -> Assertion
    high m = assertBool ("expected a match, got P(match) = " ++ show m) (m > 0.6)
    low m = assertBool ("expected a mismatch, got P(match) = " ++ show m) (m < matchThreshold)
    close a b = assertBool (show a ++ " /= " ++ show b) (abs (a - b) < 1e-9)
    check seconds src = parsed src >>= sanityCheck (defaultSanityOpts defaultCompilerConfig) { soSeconds = seconds }

matchAfter :: [Int] -> Subject -> IO Double
matchAfter ns s = scMatch . last <$> checkRounds s 100 ns

parsed :: String -> IO Program
parsed src = either (assertFailure . show) return (tryParseProgram "<sanity>" src)

subjectOf :: String -> IO Subject
subjectOf src = do
  p <- parsed src
  either assertFailure (\env -> return (programSubject p env [])) (compile defaultCompilerConfig p)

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
normal s xs = product [ exp (-0.5 * (x / s) ^ (2 :: Int)) / (sqrt (2 * pi) * s) | x <- xs ]

unitCube :: [Double] -> Double
unitCube xs = if all (\x -> x >= 0 && x <= 1) xs then 1 else 0

mixture :: Double -> [Double] -> Double
mixture w xs = w * shifted 3 + (1 - w) * shifted (-3)
  where shifted by = normal 1 (zipWith (+) (by : repeat 0) xs)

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

{-# LANGUAGE PatternSynonyms #-}
-- | The @sanity-check@ command (docs-repo task sanity-check-command): checks of a
-- program that need no expected values, since its own samples are the query points.
--
-- Today it makes one, the critical one: do samples from @generate@ match the
-- computed probabilities? The statistics are in "SPLL.SanityCheck.SampleDensity";
-- this module compiles the program, picks arguments for @main@ and words the
-- report. Neural programs run on their mock networks ('checkOracle').
module SPLL.SanityCheck
  ( SanityOpts(..)
  , defaultSanityOpts
  , SanityReport(..)
  , sanityCheck
  , sanityFailed
  , renderSanityReport
  , matchThreshold
  , programSubject
  , validLogits
  , mainArguments
  ) where

import Control.Exception (evaluate)
import Control.Monad (replicateM)
import Control.Monad.Random (Rand, evalRand, getRandom, getRandomR)
import Data.List (find)
import System.Random (StdGen, mkStdGen)
import Text.Printf (printf)

import SPLL.CompilerConfig (CompilerConfig(..))
import IRInterpreter (generateDet, generateRand)
import MockNN (programMockOracle)
import SPLL.IntermediateRepresentation (IRExpr(IRConst), IRFunGroup(..), IRValue, lookupIREnv)
import SPLL.IR.Neural (NeuralOracle, NeuralPrimitive(..), lookupNeuralPrimitive, neuralOracle)
import SPLL.IR.PResult (pattern VProbDim)
import SPLL.IR.Value (constructVList, shapeNumel)
import SPLL.PartitionPlan
import SPLL.IRTypeCheck (CheckedIR, checkedEnv)
import SPLL.Lang.Lang (getTypeInfo, neuralInputType, neuralValueType)
import SPLL.Lang.Types
import SPLL.Prelude (compile, refusedVariantsReport, rtypedProgram)
import SPLL.SanityCheck.SampleDensity
import SPLL.Typing.RType (RType(..))

data SanityOpts = SanityOpts
  { soConfig :: CompilerConfig
    -- ^ How to compile; see 'sanityConfig' for what is overridden.
  , soSeconds :: Double
    -- ^ How long to draw samples for, compile time excluded.
  , soSeed :: Int
  , soArgs :: Maybe [IRValue]
    -- ^ The arguments of @main@; 'Nothing' picks them ('mainArguments').
  }

defaultSanityOpts :: CompilerConfig -> SanityOpts
defaultSanityOpts conf = SanityOpts conf 10 0 Nothing

data SanityReport
  = NotRun String
    -- ^ The check could not be made, and why. Counts as a failure.
  | SanityReport
      [IRValue]    -- ^ the arguments @main@ was checked at
      SampleCheck  -- ^ samples against the density

-- | A program fails when P(match) is below this.
matchThreshold :: Double
matchThreshold = 0.01

sanityFailed :: SanityReport -> Bool
sanityFailed (NotRun _) = True
sanityFailed (SanityReport _ sc) = scMatch sc < matchThreshold

-- | The exact, linear, scalar compile at the given optimizer level: a pruned
-- (@topK@) probability is not meant to match the sampler, and log space and
-- @--batched@ are other compiles than the one checked here.
sanityConfig :: CompilerConfig -> CompilerConfig
sanityConfig conf = conf { topKThreshold = Nothing, logSpace = False, batched = False, extraSemirings = [] }

sanityCheck :: SanityOpts -> Program -> IO SanityReport
sanityCheck opts prog = do
  -- Forced here, so that the clock measures drawing alone.
  compiled <- trySync $ evaluate $ case compile conf prog of
    Right env -> length (show (checkedEnv env)) `seq` Right env
    Left err -> length err `seq` Left err
  case compiled of
    Left e -> return (NotRun ("the compiler crashed: " ++ show e))
    Right (Left err) -> return (NotRun err)
    Right (Right env)
      | missing env -> return $ NotRun $
          "'main' needs both a generate and a probability function.\n" ++ refusedVariantsReport conf prog env
      | otherwise -> case maybe (mainArguments prog (mkStdGen (soSeed opts))) Right (soArgs opts) of
          Left err -> return (NotRun err)
          Right args -> SanityReport args <$> checkFor (soSeconds opts) (programSubject prog env args) (soSeed opts)
  where
    conf = sanityConfig (soConfig opts)
    missing env = let grp = lookupIREnv "main" (checkedEnv env)
                  in null (genFun grp) || null (probFun grp)

-- | A compiled program's @main@ at the given arguments: a compile without topK,
-- whose probability function takes the sample and then @main@'s arguments.
programSubject :: Program -> CheckedIR -> [IRValue] -> Subject
programSubject prog env args = Subject
  { subjectDraw = case genFun grp of
      Just (gen, _) -> evalRand (generateRand oracle env (map IRConst args) gen)
      Nothing -> error "main has no generate function"
  , subjectDensity = \x -> case probFun grp of
      Nothing -> Left "main has no probability function"
      Just (prob, _) -> generateDet oracle env (map IRConst (x : args)) prob >>= \r -> case r of
        VProbDim p d -> Right (p, d)
        v -> Left ("not a probability result: " ++ show v)
  }
  where
    grp = lookupIREnv "main" (checkedEnv env)
    oracle = checkOracle prog

-- | The program's mock networks, with outputs that are distributions. A mock with a
-- @Symbol@ input is taken as it is. One with a shaped input is a projection of that
-- input, so its class probabilities need not sum to 1, nor its sigma be positive:
-- the sampler and the density then disagree through no fault of the program.
checkOracle :: Program -> NeuralOracle
checkOracle prog = neuralOracle (map entry (neurals prog))
  where
    mocks = programMockOracle prog
    entry (name, ty, tag) = case (lookupNeuralPrimitive name mocks, neuralInputType ty, neuralValueType ty) of
      (Just mock, Just input, Just out) | input /= TSymbol ->
        let plan = makePartitionPlan (adts prog) out (resolvePartitionAnnotation (writeLogitsDecls prog) out tag)
        in (name, mock { neuralEval = onLogits (validLogits plan) . neuralEval mock })
      (Just mock, _, _) -> (name, mock)
      (Nothing, _, _) -> error ("no mock network for " ++ name)
    onLogits f (VList xs) = constructVList (map VFloat (f [ x | VFloat x <- foldr (:) [] xs ]))
    onLogits _ v = v

-- | A logit vector made valid for its plan, unchanged where it already is.
validLogits :: PartitionPlan -> [Double] -> [Double]
validLogits plan xs = fst (go plan xs)
  where
    go p ys = case p of
      Continuous | (mu : sigma : rest) <- ys -> ([mu, if sigma > 0 then sigma else abs sigma + 0.1], rest)
                 | otherwise -> (ys, [])
      Discretes _ _ -> classes (getSize p) ys
      TuplePlan a b -> many [a, b] ys
      EitherPlan a b -> case ys of
        (flag : rest) -> let (zs, rest') = many [a, b] rest
                             f = if flag >= 0 && flag <= 1 then flag else abs flag / (1 + abs flag)
                         in (f : zs, rest')
        [] -> ([], [])
      ADTPlan _ cs -> let (flags, rest) = classes (adtFlagSlots cs) ys
                          (zs, rest') = many (concatMap snd cs) rest
                      in (flags ++ zs, rest')
      TensorPlan sh a -> many (replicate (shapeNumel sh) a) ys
    many ps ys = foldl (\(acc, rest) p -> let (zs, rest') = go p rest in (acc ++ zs, rest')) ([], ys) ps
    classes n ys =
      let (zs, rest) = splitAt n ys
          total = sum (map abs zs)
      in (if total > 0 then map ((/ total) . abs) zs else map (const (1 / fromIntegral n)) zs, rest)

-- | Arguments for @main@, drawn by the type of each parameter: a @Symbol@ gets a
-- random mock network ("MockNN"), a type the program leaves open a float. Floats are
-- positive, so that they can serve as a standard deviation, and those in a theta
-- tree are below 1 as well, so that they can serve as a probability. 'Left' for a
-- type with no value to draw, such as a function.
mainArguments :: Program -> StdGen -> Either CompilerError [IRValue]
mainArguments prog g = do
  typed <- rtypedProgram prog
  body <- maybe (Left "the program has no main") Right (lookup "main" (functions typed))
  gens <- mapM (\t -> maybe (Left (noValue t)) Right (drawOf (3 :: Int) t)) (paramTypes body)
  return (evalRand (sequence gens) g)
  where
    noValue t = "main has a parameter of type " ++ show t
             ++ ", which no value can be drawn for; pass the parameters with -p"
    paramTypes e = case node e of
      Lambda _ b | TArrow a _ <- rType (getTypeInfo e) -> a : paramTypes b
      _ -> []

    drawOf :: Int -> RType -> Maybe (Rand StdGen IRValue)
    drawOf depth t = case t of
      TFloat -> Just float
      TVarR _ -> Just float
      TInt -> Just (VInt <$> getRandomR (0, 4))
      TBool -> Just (VBool <$> getRandom)
      TUnit -> Just (return VUnit)
      TSymbol -> Just ((\s -> VTuple (VInt 0) (VInt s)) <$> getRandomR (0, 99999))
      Tuple a b -> (\x y -> VTuple <$> x <*> y) <$> drawOf depth a <*> drawOf depth b
      TEither a b -> case (drawOf depth a, drawOf depth b) of
        (Just x, Just y) -> Just (getRandom >>= \left -> VEither <$> if left then Left <$> x else Right <$> y)
        _ -> Nothing
      ListOf a -> (\x -> getRandomR (1, 3) >>= \n -> constructVList <$> replicateM n x) <$> drawOf depth a
      TTensor sh a -> (\x -> VTensor sh <$> replicateM (shapeNumel sh) x) <$> drawOf depth a
      TADT name | depth > 0, Just decl <- find ((== name) . dataName) (adts prog) ->
        case [ VADT c <$> sequence xs | (c, fs) <- constructors decl, Just xs <- [mapM (drawOf (depth - 1) . snd) fs] ] of
          [] -> Nothing
          cs -> Just (getRandomR (0, length cs - 1) >>= (cs !!))
      TThetaTree -> Just (VThetaTree <$> theta (3 :: Int))
      _ -> Nothing
    -- Wide enough for the indices a program is likely to read.
    theta depth = ThetaTree <$> replicateM 16 (getRandomR (0.1, 0.9))
                            <*> (if depth == 0 then return [] else replicateM 4 (theta (depth - 1)))
    float = VFloat <$> getRandomR (0.1, 2)

renderSanityReport :: SanityReport -> String
renderSanityReport (NotRun why) = unlines
  [ "=== Samples against the density: NOT RUN ===", "  " ++ why ]
renderSanityReport r@(SanityReport args sc) = unlines $
  [ "=== Samples against the density: " ++ verdict ++ " ===" ]
  ++ [ "  main at: " ++ unwords (map (\a -> "(" ++ brief (show a) ++ ")") args) | not (null args) ]
  ++ [ printf "  P(match) = %s, P(mismatch) = %s" (percent (scMatch sc)) (percent (1 - scMatch sc))
     , printf "  %d test points judged by %d fresh draws (%d draws in all, %d rounds)"
         (length [ () | PointResult { prEvidence = Right _ } <- scPoints sc ]) (scRoundDraws sc) made (scRounds sc) ]
  ++ worst
  ++ [ printf "  not checked: %s of the draws have a density on a lower-dimensional manifold" (share (drawsOnManifold counts))
     | drawsOnManifold counts > 0 ]
  ++ [ printf "  warning: %s of the draws have no finite, positive density%s" (share (drawsNoDensity counts)) firstBad
     | drawsNoDensity counts > 0 ]
  ++ [ printf "  warning: the sampler raised on %s of the draws%s" (share (drawsRaised counts)) (maybe "" (": " ++) (scRaise sc))
     | drawsRaised counts > 0 ]
  where
    counts = scCounts sc
    made = drawsMade counts
    verdict | sanityFailed r = "FAILED"
            | null worst = "no evidence"
            | otherwise = "ok"
    worst = case worstPoint sc of
      Nothing -> []
      Just (p, ev) ->
        [ "  worst point: " ++ show (prValue p)
        , printf "    P(match) = %s, P(mismatch) = %s; sampled %.4g times as often as computed"
            (percent (pointMatch ev)) (percent (1 - pointMatch ev)) (exp (evLogRatio ev)) ]
    -- A tensor argument runs to thousands of characters; the seed brings it back.
    brief s = case splitAt 200 s of
      (_, []) -> s
      (start, _) -> start ++ "..."
    firstBad = case [ show (prValue p) ++ " (" ++ why ++ ")" | p@PointResult { prSupport = NoDensity why } <- scPoints sc ] of
      [] -> ""
      (b : _) -> ", e.g. " ++ b
    share :: Int -> String
    share k = percent (fromIntegral k / fromIntegral (max 1 made))
    percent :: Double -> String
    percent x = printf "%.1f%%" (100 * x)

{-# LANGUAGE BangPatterns #-}
-- | Do a sampler and a density describe the same distribution? The statistics of
-- check 1 of the @sanity-check@ command (docs-repo task
-- sanity-check-command-samples-match-density; "SPLL.SanityCheck" runs it on a
-- compiled program). Nothing here knows about programs: a 'Subject' is any
-- sampler with any density, so the tests can hand it closed forms.
--
-- == The evidence at one test point
--
-- A test point is itself a draw. A box around it is sized so that a chosen share
-- of the /earlier/ draws falls in, and its probability is then estimated twice:
-- by the share of /fresh/ draws in it, and by the mean density at uniform points
-- in it times its volume. With @l@ the log of the ratio and @v@ its variance:
--
-- >  the two match:  l ~ N(0, v + slack^2)
-- >  they do not:    l ~ N(0, v + slack^2 + s^2),   s = 0.5 (1 - f^(1/d))
--
-- where @f@ is the share of the draws in the box (a box over most of each
-- coordinate's range averages errors away) and @d@ the dimension. The ratio of
-- the two likelihoods is the point's Bayes factor, 'logBF'.
--
-- == Narrow mass
--
-- Uniform points can miss a narrow part of the density that holds much of a box's
-- mass, and nothing about the points they give shows it. The fresh draws do show it:
-- they land there as often as it has mass. So the variance of the computed
-- probability is taken from the densities at the draws in the box too, and the larger
-- estimate counts ('massVariance'). A box whose computed probability is then too
-- uncertain to tell a mismatch by gives no evidence ('maxMassVariance').
--
-- That variance is what keeps such a box from raising a false alarm: it widens both
-- likelihoods until the Bayes factor is near 1. The threshold only decides whether
-- such a point, which says next to nothing, counts in @J@ and @J_eff@ below. P(match)
-- speaks for the judged points alone, so it can read high on a density that is wrong
-- in a narrow part while many points are left out ('leftOut').
--
-- == Combining the points
--
-- If the program is wrong, an unknown share @phi@ of its points is, uniformly on
-- 0 to 1; prior odds 1:1. Boxes that overlap share draws, so the likelihood of
-- the @J@ points counts for @J_eff = J^2 / sum R^2@ of them, @R@ the correlation
-- of their @l@. See 'combine'.
--
-- == Mixed distributions
--
-- Draws are compared only with draws of the same 'Shape': the value with its
-- finite floats left out, so everything discrete, the constructors, the list
-- lengths and the infinities match exactly. Within a shape a draw's reported dim
-- decides ('Support'): a point mass (dim 0) is compared by counting exact hits, a
-- full density (as many dims as floats) by a box, and a density on a
-- lower-dimensional manifold is not checked. A box counts only draws that are
-- not point masses, since a point mass inside it is no part of its density.
--
-- == Memory
--
-- It does not grow with the number of draws, so a longer run costs time only
-- (Viktor, 2026-12-22). A round's boxes are fixed before it starts; each fresh
-- draw is then compared with all of them, added to the counts ('Tally') and
-- dropped. The density points of a box are running sums, as are the densities at the
-- draws in it. What is kept: at most
-- 'maxPoints' test points, their pairwise shared-hit counts, and up to twice
-- 'maxEarlier' earlier draws, which size the next round's boxes, and the densities
-- of up to 'maxSeen' values without floats, and the generators of 'maxOutOfRange'
-- draws.
module SPLL.SanityCheck.SampleDensity
  ( Subject(..)
  , SampleCheck(..)
  , PointResult(..)
  , Evidence(..)
  , Support(..)
  , DrawCounts(..)
  , Pending(..)
  , Phase(..)
  , checkRounds
  , checkFor
  , surveyDraws
  , Shape
  , shapeOf
  , floatsOf
  , sameAtom
  , Average(..)
  , massVariance
  , combine
  , pointMatch
  , worstPoint
  , leftOut
  , trySync
  ) where

import Control.Exception (SomeAsyncException(..), SomeException, evaluate, fromException, throwIO, try)
import Control.Monad (foldM, forM_, when)
import Control.Monad.State (State, evalState, state)
import Data.Functor.Const (Const(..))
import Data.Functor.Identity (Identity(..))
import Data.IORef (IORef, newIORef, readIORef, writeIORef)
import Data.List (foldl', maximumBy, sortOn, unfoldr)
import qualified Data.Map.Strict as Map
import Data.Ord (Down(..), comparing)
import qualified Data.Text as T
import qualified Data.Vector.Unboxed as U
import qualified Data.Vector.Unboxed.Mutable as UM
import GHC.Clock (getMonotonicTime)
import System.Random (StdGen, mkStdGen, randomR, split)
import System.Timeout (timeout)

import SPLL.IntermediateRepresentation (IRValue)
import SPLL.IR.Value (GenericValue(..))

-- | A sampler and the density claimed for it. Either may raise, and the sampler
-- may answer a 'VError'; both count as that draw's failure, not the check's.
data Subject = Subject
  { subjectDraw :: StdGen -> IRValue
  , subjectDensity :: IRValue -> Either String (Double, Int)
    -- ^ The (linear) density or mass at a value, and how many dimensions it is a
    -- density over.
  , subjectRaises :: String -> Bool
    -- ^ Is this what the subject says when it raises as it means to? Such a draw or
    -- density is counted apart from one that crashed. A 'VError' from the sampler
    -- always is one.
  }

-- | What a draw's reported density says about where it lies.
data Support
  = PointMass            -- ^ dim 0: a probability
  | FullDensity Int      -- ^ a density over all the value's floats
  | OnManifold           -- ^ a density over some of them: not checked
  | NoDensity String     -- ^ no finite, positive density that this value can have
  deriving (Show, Eq)

-- | What one test point showed.
data Evidence = Evidence
  { evLogRatio :: Double  -- ^ log of sampled over computed probability
  , evVariance :: Double  -- ^ the variance of 'evLogRatio'
  , evLogBF :: Double     -- ^ log Bayes factor, mismatch over match
  } deriving (Show, Eq)

data PointResult = PointResult
  { prValue :: IRValue
  , prSupport :: Support
  , prEvidence :: Either String Evidence
    -- ^ 'Left': no evidence, and why. 'leftOut' counts the points by this text, so
    -- it names a kind of reason and holds nothing particular to the point.
  } deriving (Show, Eq)

-- | What became of the draws made so far, in a round that finished or not.
data DrawCounts = DrawCounts
  { drawsMade :: !Int
  , drawsRaised :: !Int      -- ^ the sampler raised, by the subject's own doing ('subjectRaises')
  , drawsCrashed :: !Int     -- ^ the sampler raised otherwise
  , drawsOnManifold :: !Int  -- ^ 'OnManifold'
  , drawsDensityRaised :: !Int
    -- ^ 'NoDensity', because the density raised by the subject's own doing.
  , drawsNoDensity :: !Int   -- ^ 'NoDensity' for any other reason, but for the next field's
  , drawsOutOfRange :: !Int
    -- ^ 'NoDensity', because the density is 0, infinite or NaN: what linear space
    -- makes of a density it cannot hold, if the density is right.
  , firstRaise :: !(Maybe String)      -- ^ what the first raising draw said
  , firstCrash :: !(Maybe String)      -- ^ the same for 'drawsCrashed'
  , firstDensityRaise :: !(Maybe String) -- ^ the first draw of 'drawsDensityRaised', and what its density said
  , firstNoDensity :: !(Maybe String)  -- ^ the same for 'drawsNoDensity'
  , firstOutOfRange :: !(Maybe String) -- ^ the same for 'drawsOutOfRange'
  , outOfRangeSeeds :: ![StdGen]
    -- ^ The generators of the first 'maxOutOfRange' of those, to draw them again by.
  , drawPending :: !(Maybe Pending)    -- ^ the draw, or the density near one, that the end of the time cut short
  } deriving (Show, Eq)

-- | A draw that was not finished: what it was at, and for how many seconds it had
-- been going.
data Pending = Pending { pendingPhase :: !Phase, pendingSeconds :: !Double }
  deriving (Show, Eq)

data Phase
  = Sampling
  | AskingDensity  -- ^ at the draw
  | AskingNearby   -- ^ at a uniform point in a test point's box
  deriving (Show, Eq)

noDraws :: DrawCounts
noDraws = DrawCounts 0 0 0 0 0 0 0 Nothing Nothing Nothing Nothing Nothing [] Nothing

-- | How many generators 'outOfRangeSeeds' holds at most.
maxOutOfRange :: Int
maxOutOfRange = 200

data SampleCheck = SampleCheck
  { scMatch :: Double        -- ^ P(match), 0 to 1; 0.5 is no evidence
  , scRounds :: Int          -- ^ rounds completed
  , scRoundDraws :: Int      -- ^ fresh draws behind the last round's estimates
  , scPoints :: [PointResult]
  , scCounts :: DrawCounts
  } deriving (Show, Eq)

-- | The most variance the log of a box's computed probability may have: the variance
-- of the log ratio at a wrong point. It amounts to some 22 effective density points.
-- A point above it is left out: not counted in @J@ or @J_eff@, and reported.
maxMassVariance :: Double
maxMassVariance = spread * spread

-- | Slack for numerical error, on the log ratio.
slack :: Double
slack = 0.02

-- | The standard deviation of the log ratio at a wrong point.
spread :: Double
spread = 0.5

-- | A point is judged only if this many fresh draws are expected at it, by the
-- earlier draws or, at a point mass, by the computed probability. The log ratio
-- is close to normal then. The rule must not look at the fresh draws themselves:
-- keeping a rare point because it was hit makes a correct program look wrong.
minExpectedHits :: Double
minExpectedHits = 25

-- | Exact hits on a point mass allow for float noise like 0.1+0.2; half of the
-- corpus sampling check's window ('TestCorpus.atomWindow').
atomRadius :: Double
atomRadius = 5e-10

-- | A round of at least this many draws leaves this many behind to size the next
-- round's boxes; a shorter one leaves all of its own, added to what was there.
maxEarlier :: Int
maxEarlier = 10000

-- | The most test points. The shared-hit counts take its square.
maxPoints :: Int
maxPoints = 200

-- | Test points at a round of @n@ fresh draws.
pointsAt :: Int -> Int
pointsAt n = min maxPoints (max 5 (round (20 * sqrt (fromIntegral n / 2000 :: Double))))

-- | The share of a shape's draws a box is to hold, from the shape's expected
-- number of fresh draws and the dimension: the hits grow as @n^(4/(d+4))@.
boxShare :: Double -> Int -> Double
boxShare n d = min 0.5 (max (1000 / n) (0.5 * n ** (negate dd / (dd + 4))))
  where dd = fromIntegral d

-- ---------------------------------------------------------------------------
-- Values

-- | A value's finite floats, in a fixed order. The infinities and NaN are
-- discrete: as a coordinate they have no neighbourhood.
overFloats :: Applicative f => (Double -> f Double) -> IRValue -> f IRValue
overFloats f = go
  where
    go v = case v of
      VFloat x | isNaN x || isInfinite x -> pure v
               | otherwise -> VFloat <$> f x
      VTuple a b -> VTuple <$> go a <*> go b
      VEither (Left a) -> VEither . Left <$> go a
      VEither (Right a) -> VEither . Right <$> go a
      VADT c fs -> VADT c <$> traverse go fs
      VTensor sh xs -> VTensor sh <$> traverse go xs
      VList xs -> VList <$> traverse go xs
      _ -> pure v

floatsOf :: IRValue -> [Double]
floatsOf = getConst . overFloats (\x -> Const [x])

withFloats :: IRValue -> [Double] -> IRValue
withFloats v xs = evalState (overFloats next v) xs
  where
    next :: Double -> State [Double] Double
    next old = state $ \s -> case s of
      (y : ys) -> (y, ys)
      []       -> (old, [])

-- | Everything about a value but its finite floats. Packed: a round holds one per
-- draw.
newtype Shape = Shape T.Text deriving (Eq, Ord)

shapeOf :: IRValue -> Shape
shapeOf = Shape . T.pack . show . runIdentity . overFloats (const (Identity 0))

-- | A draw, reduced to what the comparisons read: its shape, floats, support and
-- density (0 without one).
data Draw = Raised | Draw !Shape !(U.Vector Double) !Support !Double

-- | Catch only synchronous exceptions, so the clock's 'timeout' still gets through.
trySync :: IO a -> IO (Either SomeException a)
trySync act = try act >>= \r -> case r of
  Left e | Just (SomeAsyncException _) <- fromException e -> throwIO e
  _ -> return r

-- | A subject under check, with the densities seen so far of values without
-- floats, up to 'maxSeen' of them. A discrete program draws the same few values
-- over and over, and its density is often the slow part.
--
-- Every draw is counted when it is made, so the counts cover a round the clock cut
-- short. The last field is the draw being made: its phase, and when it began.
data Run = Run Subject (IORef (Map.Map Shape (Either String (Double, Int)))) (IORef DrawCounts) (IORef (Maybe (Phase, Double)))

newRun :: Subject -> IO Run
newRun subj = Run subj <$> newIORef Map.empty <*> newIORef noDraws <*> newIORef Nothing

countsOf :: Run -> IO DrawCounts
countsOf (Run _ _ counts current) = do
  c <- readIORef counts
  pending <- readIORef current >>= mapM (\(phase, since) -> Pending phase . subtract since <$> getMonotonicTime)
  return c { drawPending = pending }

-- | Draw so many times, or for so many seconds, and only count what became of the
-- draws.
surveyDraws :: Double -> Subject -> Int -> Int -> IO DrawCounts
surveyDraws seconds subj seed n = do
  run <- newRun subj
  _ <- timeout (max 1 (ceiling (seconds * 1e6))) $
         mapM_ (drawOne run) (take n (unfoldr (Just . split) (mkStdGen seed)))
  countsOf run

maxSeen :: Int
maxSeen = 10000

-- | 'densityAt' of a drawn value, given its shape and floats.
densityOfDraw :: Run -> Shape -> U.Vector Double -> IRValue -> IO (Either String (Double, Int))
densityOfDraw (Run subj seenRef _ _) shape xs v
  | not (U.null xs) = densityAt subj v
  | otherwise = do
      seen <- readIORef seenRef
      case Map.lookup shape seen of
        Just d -> return d
        Nothing -> do
          d <- densityAt subj v
          when (Map.size seen < maxSeen) $ writeIORef seenRef (Map.insert shape d seen)
          return d

densityAt :: Subject -> IRValue -> IO (Either String (Double, Int))
densityAt subj v = either (Left . firstLine . show) id <$> trySync (evaluate forced)
  where
    forced = case subjectDensity subj v of
      Right (p, d) -> p `seq` d `seq` Right (p, d)
      Left err     -> length err `seq` Left (firstLine err)

firstLine :: String -> String
firstLine = takeWhile (/= '\n')

-- | Draw a value and place it; with it, the value.
drawOne :: Run -> StdGen -> IO (Draw, IRValue)
drawOne run@(Run subj _ counts current) g = do
  began <- getMonotonicTime
  writeIORef current (Just (Sampling, began))
  r <- trySync $ evaluate $ let v = subjectDraw subj g in length (show v) `seq` v
  case r of
    Left e | own (firstLine (show e)) -> raised (show e)
           | otherwise -> crashed (show e)
    Right (VError msg) -> raised msg
    Right v -> do
      let xs = U.fromList (floatsOf v)
          !shape = shapeOf v
      writeIORef current (Just (AskingDensity, began))
      dens <- densityOfDraw run shape xs v
      let support = supportOf (U.length xs) dens
          density = case support of { NoDensity _ -> 0; _ -> either (const 0) fst dens }
      placed <- evaluate (Draw shape xs support density)
      count (case dens of
        Left why | own why -> countDensityRaised support v
        _ | outOfRange dens -> countOutOfRange g support v
          | otherwise -> countPlace support v)
      writeIORef current Nothing
      return (placed, v)
  where
    own = subjectRaises subj
    raised msg = gone $ \c -> c { drawsRaised = drawsRaised c + 1
                                , firstRaise = maybe (Just $! forceText (firstLine msg)) Just (firstRaise c) }
    crashed msg = gone $ \c -> c { drawsCrashed = drawsCrashed c + 1
                                 , firstCrash = maybe (Just $! forceText (firstLine msg)) Just (firstCrash c) }
    gone f = do
      count (\c -> f c { drawsMade = drawsMade c + 1 })
      writeIORef current Nothing
      return (Raised, VError "")
    count f = readIORef counts >>= evaluate . f >>= writeIORef counts

-- | Is this the answer linear space gives where it cannot hold the density?
outOfRange :: Either String (Double, Int) -> Bool
outOfRange = either (const False) (\(p, _) -> p == 0 || isInfinite p || isNaN p)

-- | Count a draw whose density is 'outOfRange', and remember its generator.
countOutOfRange :: StdGen -> Support -> IRValue -> DrawCounts -> DrawCounts
countOutOfRange g support v c = c
  { drawsMade = drawsMade c + 1
  , drawsOutOfRange = drawsOutOfRange c + 1
  , firstOutOfRange = maybe (Just $! noDensityText support v) Just (firstOutOfRange c)
  , outOfRangeSeeds = if drawsOutOfRange c < maxOutOfRange then g : outOfRangeSeeds c else outOfRangeSeeds c }

countDensityRaised :: Support -> IRValue -> DrawCounts -> DrawCounts
countDensityRaised support v c = c
  { drawsMade = drawsMade c + 1
  , drawsDensityRaised = drawsDensityRaised c + 1
  , firstDensityRaise = maybe (Just $! noDensityText support v) Just (firstDensityRaise c) }

noDensityText :: Support -> IRValue -> String
noDensityText support v = forceText (show v ++ case support of { NoDensity why -> " (" ++ why ++ ")"; _ -> "" })

-- | Count a draw that gave a value. The example it leaves is text, so that it does
-- not hold on to the value.
countPlace :: Support -> IRValue -> DrawCounts -> DrawCounts
countPlace support v c0 = case support of
  OnManifold -> c { drawsOnManifold = drawsOnManifold c + 1 }
  NoDensity _ -> c { drawsNoDensity = drawsNoDensity c + 1
                   , firstNoDensity = maybe (Just $! noDensityText support v) Just (firstNoDensity c) }
  _ -> c
  where c = c0 { drawsMade = drawsMade c0 + 1 }

forceText :: String -> String
forceText str = length str `seq` str

supportOf :: Int -> Either String (Double, Int) -> Support
supportOf nFloats dens = case dens of
  Left err -> NoDensity ("the density raised: " ++ err)
  Right (p, d)
    | isNaN p || isInfinite p || p <= 0 -> NoDensity ("density " ++ show p)
    | d == 0 -> PointMass
    | d == nFloats -> FullDensity d
    | d > nFloats -> NoDensity ("a density over " ++ show d ++ " dimensions at a value with "
                                ++ show nFloats ++ " finite float(s)")
    | otherwise -> OnManifold

-- ---------------------------------------------------------------------------
-- The draws a box is sized from

-- | An earlier draw: may a box count it ('boxable'), and its floats.
data Kept = Kept !Bool !(U.Vector Double)

-- | How many draws these stand for (the ones that raised included), and those that
-- did not, by shape.
data Earlier = Earlier !Int !(Map.Map Shape [Kept])

noneEarlier :: Earlier
noneEarlier = Earlier 0 Map.empty

keepDraw :: Earlier -> Draw -> Earlier
keepDraw (Earlier m by) d = case d of
  Raised -> Earlier (m + 1) by
  Draw s xs sup _ -> Earlier (m + 1) (Map.insertWith (\_ old -> kept : old) s [kept] by)
    where !kept = Kept (boxable sup) xs

joinEarlier :: Earlier -> Earlier -> Earlier
joinEarlier (Earlier a x) (Earlier b y) = Earlier (a + b) (Map.unionWith (++) x y)

-- | Draws a box may count: a point mass inside it is not part of its density. One
-- without a valid density stays in, since the density should have covered it.
boxable :: Support -> Bool
boxable s = case s of
  FullDensity _ -> True
  NoDensity _   -> True
  _             -> False

-- ---------------------------------------------------------------------------
-- Test points

-- | A test point: the value, its floats and its density.
data Centre = Centre
  { cValue :: IRValue
  , cShape :: !Shape
  , cFloats :: !(U.Vector Double)
  , cSupport :: !Support
  , cDensity :: !Double
  }

-- | What a round counts at a test point, fixed before the round.
data Target = Target
  { tgCentre :: Centre
  , tgHalf :: !(U.Vector Double)  -- ^ half the box's side, per coordinate
  , tgRepeats :: !Bool
    -- ^ The box is at its smallest in some coordinate, because draws repeat there.
    -- It may hold every draw, and still is not wide.
  , tgLogProb :: !Double          -- ^ log of the computed probability
  , tgAverage :: !(Maybe Average) -- ^ what it was averaged from; a point mass was not
  }

-- | The density at uniform points in a box, relative to the centre's.
data Average = Average
  { avPoints :: !Double   -- ^ how many points
  , avMean :: !Double     -- ^ their mean
  , avUneven :: !Double   -- ^ their mean square over their squared mean, at least 1
  }

-- | Set up a test point for a round of @n@ fresh draws, or say why it can give no
-- evidence.
target :: Run -> Earlier -> Int -> Centre -> StdGen -> IO (Either String Target)
target run (Earlier m by) n c g = case cSupport c of
  OnManifold    -> none "on a lower-dimensional manifold"
  NoDensity _   -> none "no usable density at the point"
  PointMass
    | max (fromIntegral before / fromIntegral m) (cDensity c) * fromIntegral n < minExpectedHits ->
        none "too rare to count"
    | otherwise -> return (Right (Target c atom True (log (cDensity c)) Nothing))
    where atom = U.map (const atomRadius) (cFloats c)
          before = length [ () | Kept _ xs <- mine, inBox (cFloats c) atom xs ]
  FullDensity d
    | mg < 2 || expected < minExpectedHits -> none "too few draws of its shape"
    | otherwise -> fmap (\av -> Target c half (U.or (U.zipWith (<=) half tiny))
                                       (log (cDensity c) + log (avMean av) + logVolume) (Just av))
                     <$> boxDensity run c d half n g
    where
      old = [ xs | Kept True xs <- mine ]
      mg = length old
      -- At least the 10 nearest, so that the radius is not one draw's accident.
      share = boxShare (max 1 (fromIntegral n * fromIntegral mg / fromIntegral m)) d
      k = max 1 (min (mg `div` 2) (max 10 (floor (share * fromIntegral mg))))
      expected = fromIntegral k / fromIntegral m * fromIntegral n :: Double
      -- A floor on the box: draws that all repeat one value under a claimed
      -- density would otherwise give it no volume, and no evidence.
      tiny = U.map (\x -> 1e-9 * max 1 (abs x)) (cFloats c)
      scale = U.zipWith max tiny (stdDevs d old)
      dist xs = U.maximum (U.zipWith3 (\a b w -> abs (a - b) / w) xs (cFloats c) scale)
      radius = kthSmallest k (U.fromList (map dist old))
      half = U.zipWith max tiny (U.map (radius *) scale)
      logVolume = U.sum (U.map (\w -> log (2 * w)) half)
  where
    none = return . Left
    mine = Map.findWithDefault [] (cShape c) by

inBox :: U.Vector Double -> U.Vector Double -> U.Vector Double -> Bool
inBox c half xs = U.and (U.zipWith3 (\a b w -> abs (a - b) <= w) xs c half)

-- | Average the density over a box, from @k@ uniform points.
boxDensity :: Run -> Centre -> Int -> U.Vector Double -> Int -> StdGen -> IO (Either String Average)
boxDensity (Run subj _ _ current) c d half k = go 0 0 0
  where
    -- Sums of the density relative to the centre's, and of its square.
    go :: Int -> Double -> Double -> StdGen -> IO (Either String Average)
    go !i !w !w2 g
      | i == k = return (finish w w2)
      | otherwise = do
          let (p, g') = uniformIn (cFloats c) half g
          began <- getMonotonicTime
          writeIORef current (Just (AskingNearby, began))
          r <- densityAt subj (withFloats (cValue c) p)
          writeIORef current Nothing
          case r of
            Left _ -> return (Left "the density raised nearby")
            Right (x, d') -> let y = if d' == d || isNaN x then x / cDensity c else 0
                             in go (i + 1) (w + y) (w2 + y * y) g'
    finish w w2
      | w > 0 && not (isInfinite w2) = Right (Average kk (w / kk) (max 1 (kk * w2 / (w * w))))
      | w == 0 = Left "density 0 throughout its box"
      | otherwise = Left "no finite density over its box"
      where kk = fromIntegral k

-- | The variance of the log of a box's computed probability, given the mean density
-- (relative to the centre's) at the draws in the box.
--
-- The variance depends on the mean square of the density over the box. The points
-- estimate that, but not what they missed. If the density is right, draws come in
-- proportion to it, and the mean density at the draws, over the box's mean density,
-- is the same number. It includes every part with mass enough to matter.
-- A density wrong by a constant factor leaves that ratio as it is.
massVariance :: Average -> Double -> Double
massVariance av atDraws = (uneven - 1) / avPoints av * (1 + 100 * uneven / avPoints av)
  where
    uneven = max (avUneven av) (atDraws / avMean av)
    -- The last factor above: the mean is no better than its number of effective
    -- points, @avPoints / uneven@, and with a few of them the log ratio is far from
    -- normal.

-- ---------------------------------------------------------------------------
-- Counting a round's fresh draws

-- | A round's counts, updated in place by each fresh draw.
data Tally = Tally
  { tlHits :: UM.IOVector Int    -- ^ per target
  , tlDensity :: UM.IOVector Double
    -- ^ per target, the sum of the densities at its hits, relative to the centre's
  , tlShared :: UM.IOVector Int  -- ^ per pair of targets @i < j@, at @j (j - 1) / 2 + i@
  , tlShapes :: UM.IOVector Int  -- ^ per shape of a target, the draws a box may count
  , tlBy :: Map.Map Shape (Int, [(Int, Target)])
  }

newTally :: [Target] -> IO Tally
newTally ts = do
  let j = length ts
      by = Map.fromListWith (flip (++)) [ (cShape (tgCentre t), [(i, t)]) | (i, t) <- zip [0 ..] ts ]
  Tally <$> UM.replicate j 0 <*> UM.replicate j 0 <*> UM.replicate (j * (j - 1) `div` 2) 0 <*> UM.replicate (Map.size by) 0
        <*> pure (snd (Map.mapAccum (\i xs -> (i + 1, (i, xs))) 0 by))

pairIndex :: Int -> Int -> Int
pairIndex i j = j * (j - 1) `div` 2 + i

countDraw :: Tally -> Draw -> IO ()
countDraw _ Raised = return ()
countDraw tl (Draw s xs sup density) = case Map.lookup s (tlBy tl) of
  Nothing -> return ()
  Just (sh, ts) -> do
    when (boxable sup) $ UM.modify (tlShapes tl) (+ 1) sh
    let hit = [ (i, density / cDensity (tgCentre t)) | (i, t) <- ts
                  , boxable sup || cSupport (tgCentre t) == PointMass
                  , inBox (cFloats (tgCentre t)) (tgHalf t) xs ]
    forM_ hit $ \(j, y) -> do
      UM.modify (tlHits tl) (+ 1) j
      UM.modify (tlDensity tl) (+ y) j
      forM_ (takeWhile (< j) (map fst hit)) $ \i -> UM.modify (tlShared tl) (+ 1) (pairIndex i j)

-- | A judged target: its evidence, and the share of the round that hit it.
data Judged = Judged Evidence Double

judge :: Int -> Tally -> (Int, Target) -> IO (Either String Judged)
judge n tl (i, t) = do
  hits <- UM.read (tlHits tl) i
  atHits <- UM.read (tlDensity tl) i
  ofShape <- maybe (return 0) (UM.read (tlShapes tl) . fst) (Map.lookup (cShape c) (tlBy tl))
  let h = fromIntegral hits :: Double
      massVar = maybe 0 (\av -> massVariance av (atHits / h)) (tgAverage t)
      evidence count s = Judged (Evidence l v (logBF l v s)) (h / fromIntegral n)
        where l = log (count / fromIntegral n) - tgLogProb t
              v = (1 - count / fromIntegral n) / count + (if hits == 0 then 0 else massVar)
  return $ case cSupport c of
    FullDensity d
      | hits == 0 -> Left "no draws in its box"
      | not (massVar <= maxMassVariance) -> Left "the density over its box is too uneven to average"
      | otherwise -> Right (evidence h (if tgRepeats t then spread
                                       else spread * (1 - (h / fromIntegral ofShape) ** (1 / fromIntegral d))))
    -- No hit where many were due is evidence too: a density reported as a mass
    -- gives a probability to a value that is never drawn twice.
    _ -> Right (evidence (max 0.5 h) spread)
  where c = tgCentre t

-- | The log Bayes factor of a log ratio: mismatch over match.
logBF :: Double -> Double -> Double -> Double
logBF l v s = 0.5 * log (right / wrong) + 0.5 * l * l * (1 / right - 1 / wrong)
  where right = v + slack * slack
        wrong = right + s * s

-- | The standard deviation of each coordinate.
stdDevs :: Int -> [U.Vector Double] -> U.Vector Double
stdDevs d xs = U.map sqrt (mean (map (U.map (^ (2 :: Int)) . (\x -> U.zipWith (-) x mu)) xs))
  where
    mu = mean xs
    mean vs = U.map (/ fromIntegral (length vs)) (foldl' addTo (U.replicate d 0) vs)
    addTo = U.zipWith (+)

-- | The @k@-th smallest element (from 1), by quickselect.
kthSmallest :: Int -> U.Vector Double -> Double
kthSmallest k v
  | k <= nLess = kthSmallest k less
  | k <= nLess + nSame = pivot
  | otherwise = kthSmallest (k - nLess - nSame) more
  where
    pivot = v U.! (U.length v `div` 2)
    less = U.filter (< pivot) v
    more = U.filter (> pivot) v
    nLess = U.length less
    nSame = U.length v - nLess - U.length more

uniformIn :: U.Vector Double -> U.Vector Double -> StdGen -> ([Double], StdGen)
uniformIn c half g0 = go [] (reverse (U.toList (U.zip c half))) g0
  where
    go acc [] g = (acc, g)
    go acc ((x, w) : rest) g = let (u, g') = randomR (-1, 1) g in go (x + u * w : acc) rest g'

-- ---------------------------------------------------------------------------
-- All points together

-- | P(match) from the points' log Bayes factors and the number of independent
-- points they amount to. Without a point there is no evidence: 0.5.
combine :: Double -> [Double] -> Double
combine _ [] = 0.5
combine nEff lbfs = 1 / (1 + exp (max (-700) (min 700 logOdds)))
  where
    temper = nEff / fromIntegral (length lbfs)
    perPhi = [ temper * sum [ logAdd (log (1 - phi)) (log phi + b) | b <- lbfs ] | phi <- phiGrid ]
    top = maximum perPhi
    logOdds = top + log (sum [ exp (x - top) | x <- perPhi ]) - log (fromIntegral (length phiGrid))

-- | One point's own P(match): its chance of being a right one, averaged over
-- @phi@'s prior.
pointMatch :: Evidence -> Double
pointMatch ev = 1 - sum [ 1 / (1 + exp (log ((1 - phi) / phi) - evLogBF ev)) | phi <- phiGrid ]
                    / fromIntegral (length phiGrid)

phiGrid :: [Double]
phiGrid = [ (i + 0.5) / 400 | i <- [0 .. 399] ]

logAdd :: Double -> Double -> Double
logAdd a b = max a b + log (1 + exp (negate (abs (a - b))))

-- | How many independent points the judged ones amount to: @J^2 / sum R^2@, the
-- correlation of two points' log ratios coming from the draws they share.
effectivePoints :: Int -> U.Vector Int -> [(Int, Judged)] -> Double
effectivePoints n shared js = k * k / (k + 2 * offDiagonal)
  where
    k = fromIntegral (length js)
    offDiagonal = sum [ min 1 (r a b ^ (2 :: Int)) | (b, rest) <- zip js (drop 1 (suffixes js)), a <- rest ]
    suffixes xs = xs : case xs of { [] -> []; (_ : ys) -> suffixes ys }
    nn = fromIntegral n :: Double
    r (i, Judged ea fa) (j, Judged eb fb)
      | denom > 0 = (fromIntegral (shared U.! pairIndex (min i j) (max i j)) / nn - fa * fb) / denom
      | otherwise = 0
      where denom = nn * fa * fb * sqrt (evVariance ea * evVariance eb)

-- | The point with the strongest evidence of a mismatch.
worstPoint :: SampleCheck -> Maybe (PointResult, Evidence)
worstPoint sc = case [ (p, e) | p@PointResult { prEvidence = Right e } <- scPoints sc ] of
  [] -> Nothing
  ps -> Just (maximumBy (comparing (evLogBF . snd)) ps)

-- | Why test points gave no evidence, with how many for each reason, the most
-- frequent first. P(match) does not speak for these points.
leftOut :: SampleCheck -> [(String, Int)]
leftOut sc = sortOn (Down . snd) (Map.toList (Map.fromListWith (+) [ (why, 1) | PointResult { prEvidence = Left why } <- scPoints sc ]))

-- ---------------------------------------------------------------------------
-- Rounds

data Progress = Progress
  { pgGen :: StdGen
  , pgEarlier :: Earlier
  , pgCentres :: [Centre]
  , pgCandidates :: Int      -- ^ test points drawn, repeats of a point mass included
  , pgResult :: SampleCheck
  }

nothingYet :: SampleCheck
nothingYet = SampleCheck 0.5 0 0 [] noDraws

-- | The start: draws to size the first boxes from, and no evidence.
start :: Run -> StdGen -> Int -> IO Progress
start run g0 pilot = do
  let (g, g') = split g0
  earlier <- drawFresh run pilot (const (return ())) g
  return (Progress g' earlier [] 0 nothingYet)

-- | Draw @n@ times, handing each draw to @use@ and dropping it. What is left is some
-- of them, for sizing boxes.
drawFresh :: Run -> Int -> (Draw -> IO ()) -> StdGen -> IO Earlier
drawFresh run n use = go 0 noneEarlier
  where
    go :: Int -> Earlier -> StdGen -> IO Earlier
    go !i !acc g
      | i == n = return acc
      | otherwise = do
          let (g1, g') = split g
          (d, _) <- drawOne run g1
          use d
          go (i + 1) (if i < maxEarlier then keepDraw acc d else acc) g'

-- | One round: more test points, a box for each, then @n@ fresh draws to judge every
-- point by. The result is this round's alone. Earlier rounds only sized the boxes,
-- so a point's evidence is not counted twice.
oneRound :: Run -> Progress -> Int -> IO Progress
oneRound run pg n = do
  let (gCentres, g1) = split (pgGen pg)
      (gFresh, g2) = split g1
      (gBoxes, gNext) = split g2
      wanted = max 0 (pointsAt n - pgCandidates pg)
      earlier@(Earlier m _) = pgEarlier pg
      old = pgResult pg
  candidates <- mapM (drawOne run) (take wanted (unfoldr (Just . split) gCentres))
  let centres = foldl addCentre (pgCentres pg) [ Centre v s xs sup p | (Draw s xs sup p, v) <- candidates ]
  set <- mapM (uncurry (target run earlier n)) (zip centres (unfoldr (Just . split) gBoxes))
  let targets = zip [0 ..] [ t | Right t <- set ]
  tl <- newTally (map snd targets)
  kept <- drawFresh run n (countDraw tl) gFresh
  judged <- mapM (judge n tl) targets
  shared <- U.freeze (tlShared tl)
  counts <- countsOf run
  let good = [ (i, j) | ((i, _), Right j) <- zip targets judged ]
      match = combine (effectivePoints n shared good) [ evLogBF e | (_, Judged e _) <- good ]
      result = SampleCheck
        { scMatch = match, scRounds = scRounds old + 1, scRoundDraws = n
        , scPoints = pointResults centres set judged
        , scCounts = counts }
      earlier' | n >= maxEarlier = kept
               | m >= maxEarlier = earlier
               | otherwise = joinEarlier kept earlier
  _ <- evaluate match
  _ <- evaluate (length (show (scPoints result)))
  return (Progress gNext earlier' centres (pgCandidates pg + wanted) result)

-- | Every test point's result: the judged targets, in order, fill the points that
-- were set up.
pointResults :: [Centre] -> [Either String Target] -> [Either String Judged] -> [PointResult]
pointResults (c : cs) (Right _ : ss) (j : js) =
  PointResult (cValue c) (cSupport c) (fmap (\(Judged e _) -> e) j) : pointResults cs ss js
pointResults (c : cs) (Left why : ss) js = PointResult (cValue c) (cSupport c) (Left why) : pointResults cs ss js
pointResults _ _ _ = []

-- | Add a test point, once: a point mass drawn again is the same point.
addCentre :: [Centre] -> Centre -> [Centre]
addCentre cs c
  | cSupport c == PointMass, any same cs = cs
  | otherwise = cs ++ [c]
  where same o = cSupport o == PointMass && cShape o == cShape c && sameAtom (cFloats o) (cFloats c)

-- | Do two point masses of one shape stand for the same value, float noise aside?
sameAtom :: U.Vector Double -> U.Vector Double -> Bool
sameAtom xs ys = U.and (U.zipWith (\a b -> abs (a - b) <= atomRadius) xs ys)

-- | Rounds of the given numbers of fresh draws, whatever they cost, and the result
-- after each.
checkRounds :: Subject -> Int -> [Int] -> IO [SampleCheck]
checkRounds subj seed ns = do
  run <- newRun subj
  pg0 <- start run (mkStdGen seed) (min 1000 (maximum (1 : take 1 ns)))
  reverse . fst <$> foldM (\(acc, pg) n -> do
    pg' <- oneRound run pg n
    return (pgResult pg' : acc, pg')) ([], pg0) ns

-- | Rounds for the given number of seconds, each about twice the last; the last is
-- sized to what is left. When the clock runs out in a round, the round before it
-- stands. When to stop depends on the clock alone, never on the result.
checkFor :: Double -> Subject -> Int -> IO SampleCheck
checkFor seconds subj seed = do
  best <- newIORef nothingYet
  t0 <- getMonotonicTime
  run <- newRun subj
  let left = (\t -> seconds - (t - t0)) <$> getMonotonicTime
      loop pg n = do
        before <- left
        pg' <- oneRound run pg n
        writeIORef best (pgResult pg')
        after <- left
        -- The cost of a round grows at most as n^1.5: the density points per box
        -- as n, the boxes as its root.
        let cost = before - after
            affordable = fromIntegral n * (0.9 * after / max 1e-6 cost) ** (2 / 3) :: Double
            n' = floor (min (2 * fromIntegral n) affordable) :: Int
        if fromIntegral n' >= (1.2 * fromIntegral n :: Double) then loop pg' n' else return ()
  _ <- timeout (max 1 (ceiling (seconds * 1e6))) $ do
    pg0 <- start run (mkStdGen seed) 100
    loop pg0 100
  counts <- countsOf run
  (\sc -> sc { scCounts = counts }) <$> readIORef best

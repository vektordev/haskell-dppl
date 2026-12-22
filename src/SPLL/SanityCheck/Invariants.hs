{-# LANGUAGE PatternSynonyms #-}
-- | What must hold of a program's answers whatever the program is: the judgements
-- behind checks 2 and 5 to 9 of the @sanity-check@ command and its checks of topK,
-- branch counting and per-value queries ("SPLL.SanityCheck"), shared with the test
-- suite, which asks the same of its corpus (@TestCorpus@, @TestPerValue@,
-- End2End.Normalization) and of generated programs (@TestFuzz@).
--
-- Each takes answers, not programs, and gives a 'Verdict': nothing, or what is
-- wrong. How the answers came about, and where to ask, is the caller's.
module SPLL.SanityCheck.Invariants
  ( Verdict
    -- * Two compiles of one program
  , Tolerance(..)
  , configTolerance
  , sameAnswer
  , countingChangesNothing
  , logMatchesLinear
  , neverInflates
    -- * One compile
  , anyIsOne
  , raisedProblem
  , supportProblem
    -- * Discrete programs sum to one
  , massTolerance
  , allMasses
  , massProblem
  , MassLedger
  , emptyLedger
  , ledgerMass
  , ledgerSize
  , LedgerStep(..)
  , addToLedger
  , ledgerProblem
    -- * Per-value queries
  , PerValueAnswer(..)
  , decodePerValue
  , setSlot
  , perValueProblems
  ) where

import qualified Data.Map.Strict as Map
import Data.Maybe (catMaybes)
import qualified Data.Vector.Unboxed as U

import SPLL.IntermediateRepresentation (IRValue)
import SPLL.IR.PResult (pattern VProbDim, pattern VProbDimBC, resultImpossible)
import SPLL.IR.Value (GenericValue(..))
import SPLL.Lang.Types (SigStep(..))
import SPLL.PerValue (prettySlotPath)
import SPLL.SanityCheck.SampleDensity (DrawCounts(..), Shape, floatsOf, sameAtom, shapeOf)

-- | 'Nothing' if the invariant holds, else what is wrong.
type Verdict = Maybe String

unless' :: Bool -> String -> Verdict
unless' ok why = if ok then Nothing else Just why

-- | How far apart two numbers may be: absolutely, or relative to the larger one.
data Tolerance = Tolerance { tolAbsolute :: Double, tolRelative :: Double }

close :: Tolerance -> Double -> Double -> Bool
close (Tolerance absolute relative) a b = a == b || abs (a - b) <= max absolute (relative * max (abs a) (abs b))

-- | For two compiles of one program, which differ by rounding only. The relative
-- part is what counts at a small density, such as a high-dimensional one.
configTolerance :: Tolerance
configTolerance = Tolerance 1e-9 1e-6

notAResult :: IRValue -> Verdict
notAResult v = Just ("not a probability result: " ++ show v)

-- ---------------------------------------------------------------------------
-- Two compiles of one program

-- | The same probability at the same dimension. A rewrite of the IR (the optimizer,
-- topK that prunes nothing) owes no less.
sameAnswer :: Tolerance -> IRValue -> IRValue -> Verdict
sameAnswer tol expected actual = case (expected, actual) of
  (VProbDim p d, VProbDim q e) -> agree tol (p, d) (q, e) (d == e)
  (VProbDim _ _, v) -> notAResult v
  (v, _) -> notAResult v

-- | Branch counting adds a field and leaves probability and dimension alone. A
-- zero has no dimension worth comparing.
countingChangesNothing :: Tolerance -> (Double, Int) -> IRValue -> Verdict
countingChangesNothing tol (p, d) counted = case counted of
  VProbDimBC q e _ -> agree tol (p, d) (q, e) (d == e || q == 0)
  v -> Just ("no probability result with a branch count: " ++ show v)

-- | The exponential of the log-space answer is the linear one.
logMatchesLinear :: Tolerance -> (Double, Int) -> IRValue -> Verdict
logMatchesLinear tol (p, d) logged = case logged of
  VProbDim q e -> agree tol (p, d) (exp q, e) (d == e || exp q == 0)
  v -> notAResult v

agree :: Tolerance -> (Double, Int) -> (Double, Int) -> Bool -> Verdict
agree tol a@(p, _) b@(q, _) sameDim =
  unless' (sameDim && close tol p q) ("expected " ++ probDim a ++ ", got " ++ probDim b)

probDim :: (Double, Int) -> String
probDim (p, d) = show p ++ " (dim " ++ show d ++ ")"

-- | The one-sided topK invariant on an exact and a pruned answer. A pruned
-- probability is a lower bound on the exact one, but only at the same
-- dimension. Pruning removes alternatives from a mixture, and the mixture
-- reports the LOWEST dim among the alternatives it still has, so the pruned
-- dim can only rise (test/cases/topk-pruning/topKPrunesMassArm: pruning the then-arm's
-- point mass at 1.0 leaves the else-arm's density, (0.95, dim 1) against the
-- exact (0.05, dim 0) -- a density and a mass are not comparable). So: equal
-- dims compare values, unequal dims require the pruned one to be higher.
neverInflates :: IRValue -> IRValue -> Verdict
neverInflates exact pruned = case (exact, pruned) of
  (VProbDim p d, VProbDim q e)
    | d == e    -> unless' (q <= p + max 1e-9 (1e-9 * abs p)) (show q ++ " > " ++ show p ++ " at dim " ++ show d)
    | otherwise -> unless' (e > d) ("pruned dim " ++ show e ++ " below exact dim " ++ show d)
  (VProbDim _ _, v) -> notAResult v
  (v, _) -> notAResult v

-- ---------------------------------------------------------------------------
-- One compile

-- | P(ANY) = 1.
anyIsOne :: IRValue -> Verdict
anyIsOne v = case v of
  VProbDim p _ -> unless' (abs (p - 1) < 1e-6) ("P(ANY) = " ++ show p)
  _ -> notAResult v

-- | The sampler never raises, unless the program may fail by design.
raisedProblem :: Bool -> DrawCounts -> Verdict
raisedProblem mayFail c =
  unless' (mayFail || drawsRaised c == 0) ("the sampler raised on " ++ ofDraws (drawsRaised c) c (firstRaise c))

-- | Every value the sampler gives has a finite, positive density.
supportProblem :: DrawCounts -> Verdict
supportProblem c =
  unless' (drawsNoDensity c == 0) (ofDraws (drawsNoDensity c) c (firstNoDensity c) ++ " has no finite, positive density")

ofDraws :: Int -> DrawCounts -> Maybe String -> String
ofDraws k c example = show k ++ " of " ++ show (drawsMade c) ++ " draws" ++ maybe "" (", e.g. " ++) example

-- ---------------------------------------------------------------------------
-- Discrete programs sum to one

-- | How far from one the probabilities of a discrete support may sum.
massTolerance :: Double
massTolerance = 0.01

-- | Are all of these masses (dim 0)? Only then do they have to sum to one.
allMasses :: [IRValue] -> Bool
allMasses vs = and [ case v of { VProbDim _ 0 -> True; _ -> False } | v <- vs ]

-- | The total mass of distinct values: never above one, and not below it either once
-- they are the whole support.
massProblem :: Double -> Bool -> Double -> Verdict
massProblem tol wholeSupport total =
  unless' (total <= 1 + tol && (not wholeSupport || total >= 1 - tol))
          ("the probabilities of the distinct values drawn sum to " ++ show total)

-- | The distinct values a sampler has given, with their total mass: a running
-- summary whose size is the support's.
data MassLedger = MassLedger
  { mlSeen :: !(Map.Map Shape [U.Vector Double])
  , ledgerSize :: !Int
  , ledgerMass :: !Double
  , mlRepeats :: !Int   -- ^ draws since the last new value
  }

emptyLedger :: MassLedger
emptyLedger = MassLedger Map.empty 0 0 0

data LedgerStep
  = LedgerOn !MassLedger
  | NotDiscrete
    -- ^ The value has a density, not a mass.

-- | Enter one draw. Its answer is only asked for if the value is new.
addToLedger :: IRValue -> Either String (Double, Int) -> MassLedger -> Either String LedgerStep
addToLedger v answer ml
  | any (sameAtom xs) seen = Right (LedgerOn ml { mlRepeats = mlRepeats ml + 1 })
  | otherwise = case answer of
      Left err -> Left err
      Right (p, 0) -> Right (LedgerOn (MassLedger (Map.insertWith (++) shape [xs] (mlSeen ml)) (ledgerSize ml + 1) (ledgerMass ml + p) 0))
      Right _ -> Right NotDiscrete
  where
    shape = shapeOf v
    xs = U.fromList (floatsOf v)
    seen = Map.findWithDefault [] shape (mlSeen ml)

-- | 'massProblem' of a ledger. Missing mass @u@ counts once values of that mass would
-- have shown up: @k@ repeats in a row have probability @(1 - u)^k@, and the bar is
-- @exp(-20)@, about 2e-9.
ledgerProblem :: Double -> MassLedger -> Verdict
ledgerProblem tol ml = massProblem tol (fromIntegral (mlRepeats ml) * (1 - ledgerMass ml) > 20) (ledgerMass ml)

-- ---------------------------------------------------------------------------
-- Per-value queries

-- | A per-value result, decoded: probabilities, dimensions, impossibility
-- flags and the domain, all in domain order.
data PerValueAnswer = PerValueAnswer { pvProbs :: [Double], pvDims :: [Int], pvImposs :: [Bool], pvValues :: [IRValue] }
  deriving Show

decodePerValue :: IRValue -> Either String PerValueAnswer
decodePerValue (VTuple (VTensor _ ps) (VTuple (VTensor _ ds) (VTuple (VTensor _ is) (VTensor _ vs)))) =
  PerValueAnswer <$> mapM float ps <*> mapM int ds <*> mapM bool is <*> pure vs
  where float (VFloat x) = Right x
        float x = Left ("not a float: " ++ show x)
        int (VInt x) = Right x
        int x = Left ("not an int dim: " ++ show x)
        bool (VBool b) = Right b
        bool x = Left ("not a bool: " ++ show x)
decodePerValue v = Left ("not a per-value result: " ++ show v)

-- | A tuple value with the slot at @path@ set to @v@; @rest@ supplies every
-- other component (a pair whose other half is ignored at the path).
setSlot :: [SigStep] -> IRValue -> IRValue -> IRValue
setSlot path v rest = go path rest
  where
    go [] _ = v
    go (SigFst : more) (VTuple a b) = VTuple (go more a) b
    go (SigSnd : more) (VTuple a b) = VTuple a (go more b)
    go (SigFst : more) VAny = VTuple (go more VAny) VAny
    go (SigSnd : more) VAny = VTuple VAny (go more VAny)
    go _ x = x

-- | The two defining properties of a per-value answer to the query @q@: every
-- element is the point query with the slot set to that value, and the sum is the
-- point query with the slot ANY. The tolerances are for an element and for the sum.
perValueProblems :: Tolerance -> Tolerance -> (IRValue -> Either String IRValue) -> [SigStep] -> IRValue -> PerValueAnswer -> [String]
perValueProblems tolElement tolSum point path q r =
  [ "empty domain" | null (pvValues r) ]
  ++ catMaybes [ element v p d i | (v, p, d, i) <- zip4 (pvValues r) (pvProbs r) (pvDims r) (pvImposs r) ]
  ++ catMaybes [ total ]
  where
    slot = prettySlotPath path
    element v p d i = case point (setSlot path v q) of
      Right res@(VProbDim p' d') | Just i' <- resultImpossible res ->
        unless' (close tolElement p p' && d == d' && i == i')
                (at v ++ "the element " ++ show (p, d, i) ++ " is not the point query " ++ show (p', d', i'))
      Right res -> notAResult res
      Left err -> Just (at v ++ err)
    total = case point (setSlot path VAny q) of
      Right (VProbDim p _) -> unless' (close tolSum (sum (pvProbs r)) p)
                                      ("the elements sum to " ++ show (sum (pvProbs r)) ++ ", the query with the slot ANY is " ++ show p)
      Right res -> notAResult res
      Left err -> Just ("with the slot ANY: " ++ err)
    at v = slot ++ " = " ++ show v ++ ": "
    zip4 (a : as) (b : bs) (c : cs) (d : ds) = (a, b, c, d) : zip4 as bs cs ds
    zip4 _ _ _ _ = []

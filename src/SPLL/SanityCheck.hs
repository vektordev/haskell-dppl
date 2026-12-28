{-# LANGUAGE DeriveFunctor #-}
{-# LANGUAGE PatternSynonyms #-}
-- | The @sanity-check@ command (docs-repo task sanity-check-command): checks of a
-- program that need no expected values, since its own samples are the query points.
--
-- The critical one is check 1: do samples from @generate@ match the computed
-- probabilities? Its statistics are in "SPLL.SanityCheck.SampleDensity". The others
-- ('Check') are the test suite's invariants, whose judgements the two share:
-- "SPLL.SanityCheck.Invariants", "SPLL.SanityCheck.Admission" and
-- "SPLL.SanityCheck.Contract". The numbers are the task's.
--
-- This module compiles the program, always under a cap, picks arguments for
-- @main@, asks the queries and words the report. Neural programs run on their mock
-- networks ('checkOracle').
--
-- == Verdicts
--
-- Each check ends in an 'Outcome', one for each 'Part' it judges apart, and the
-- headline and the exit code follow from the outcomes alone ('statusOf',
-- @docs/testing.md@ has the table). So a new check is a 'Check' constructor with its
-- name, and a 'Result' that 'sanityCheck' or 'runQueries' puts in the list. One that
-- asks at the program's draws goes through 'overSamples', which words the outcome.
--
-- == Memory
--
-- No check keeps its samples or a result per sample, only a count and the first
-- failure ('Tally', 'MassLedger'; check 5 also up to 200 generators, 'outOfRangeSeeds'), so a longer run costs time and not memory. Beside
-- the exact compile at most one other is held at a time.
module SPLL.SanityCheck
  ( SanityOpts(..)
  , defaultSanityOpts
  , SanityReport(..)
  , Result(..)
  , Check(..)
  , Part(..)
  , Outcome(..)
  , Reason(..)
  , outcomeOf
  , failedChecks
  , sanityCheck
  , Advice(..)
  , Status(..)
  , statusOf
  , sanityStatus
  , Raising(..)
  , samplesOutcome
  , supportOutcome
  , samplerOutcome
  , Tally(..)
  , noQueries
  , Ended(..)
  , Cut(..)
  , concludeQueries
  , renderSanityReport
  , matchThreshold
  , programSubject
  , subjectWith
  , validLogits
  , mainArguments
  , givenArguments
  , OwnRaises(..)
  , raiseProblem
  , maxTreeValues
  ) where

import Control.Exception (AsyncException(..), SomeAsyncException(..), SomeException, evaluate, fromException, throwIO, try)
import Control.Monad (mfilter, replicateM)
import Control.Monad.Random (Rand, evalRand, getRandom, getRandomR)
import Data.IORef (IORef, modifyIORef', newIORef, readIORef, writeIORef)
import Control.Applicative ((<|>))
import Data.Either (isLeft, isRight)
import Data.List (find, intercalate, isInfixOf, isPrefixOf, nub, sort, sortOn)
import qualified Data.Map.Strict as Map
import Data.Maybe (fromMaybe, isJust, isNothing)
import qualified Data.Text as T
import GHC.Clock (getMonotonicTime)
import System.Directory (findExecutable)
import System.Mem (performMajorGC)
import System.Random (StdGen, mkStdGen, split)
import System.Timeout (timeout)
import Text.Printf (printf)

import MockNN (isMockSymbol, mockableBy, programMockOracle)
import SPLL.CompileCap (CapOutcome(..), HeapLimitExceeded, PointCap(..), underCap, withHeapLimit)
import SPLL.CompilerConfig (CompilerConfig(..))
import SPLL.DuplicationCensus (Duplicate(..), FunctionCensus(..), censusEnv, defaultMinSize, worstDuplicate)
import SPLL.IntermediateRepresentation (IRFunGroup(..), IRValue, lookupIREnv)
import SPLL.IR.Neural (NeuralOracle, NeuralPrimitive(..), lookupNeuralPrimitive, neuralOracle)
import SPLL.IR.PResult (pattern VProbDim, pattern VProbDimBC)
import SPLL.IR.Value (constructVList, shapeNumel)
import SPLL.PartitionPlan
import SPLL.IRTypeCheck (CheckedIR, checkedEnv)
import SPLL.IRUtil (irEnvNodeCount)
import SPLL.Lang.Lang (getSubExprs, getTypeInfo, neuralInputType, neuralValueType, prettyRType)
import SPLL.Lang.Types
import SPLL.Prelude
  ( CodeGenTarget(..), StageSnapshot, compileStagesChecked, emitCompiled, hiddenArguments, programWarnings, refusedVariantsReport, renderCompileWarning, rtypedProgram
  , runGenWith, runIntegWith, runProbWith, withTopKCutoff )
import SPLL.ReservedNames (perValuePointSuffix)
import SPLL.Rewrites (allRewrites)
import SPLL.SanityCheck.Admission
  ( AdmissionOpts(..), AdmissionReport(Checked), admissionReport, admissionVerdicts, cutAtMadeUp, errorMessages, irErrorRaise, overPromises, ownRaise, ownRaises
  , renderViolation, unfinished, violations )
import qualified SPLL.SanityCheck.Admission as Admission
import SPLL.SanityCheck.Backends
import SPLL.SanityCheck.Contract
import SPLL.SanityCheck.Invariants
import SPLL.SanityCheck.SampleDensity
import SPLL.TrySync (trySync)
import SPLL.TestKit.PythonLimits
import SPLL.TestKit.PythonSession
import SPLL.TestKit.Runner (stubTorchText, torchPythonCandidates)
import SPLL.Typing.RType (RType(..))

data SanityOpts = SanityOpts
  { soConfig :: CompilerConfig
    -- ^ How to compile; see 'sanityConfig' for what is overridden. The checks of topK
    -- and of branch counting are made if it asks for them, topK's at its cutoff.
  , soSeconds :: Double
    -- ^ How long to draw samples for in check 1, compile time excluded. Every other
    -- check that asks queries stops after 'querySeconds'.
  , soSeed :: Int
  , soArgs :: Maybe [IRValue]
    -- ^ The arguments of @main@ ('givenArguments'); 'Skip picks them ('mainArguments').
  , soMayFail :: Bool
    -- ^ The program may fail by design (the corpus's @no-normalization@): a raising
    -- draw is no failure, and a discrete program may sum to less than one.
  , soCompileCap :: PointCap
    -- ^ For each compile.
  , soHeapBytes :: Integer
    -- ^ The most memory any part may hold ('withHeapLimit').
  , soCompile :: CompilerConfig -> Program -> ([StageSnapshot], Either CompilerError CheckedIR)
    -- ^ The compiler under check: 'compileStagesChecked', but in the tests, which plant
    -- a fault in it for each check to find.
  , soEmit :: CompilerConfig -> CheckedIR -> Either CompilerError String
    -- ^ The Python code generators under check, likewise.
  , soRewrites :: Program -> [(String, Program)]
    -- ^ The programs that mean the same as this one ("SPLL.Rewrites"), likewise.
  , soPythons :: IO [FilePath]
    -- ^ The Pythons to run a scalar module on, and to compile any with: the first that works.
  , soTorchPythons :: IO [FilePath]
    -- ^ The same for a batched module, which needs torch.
  }

-- | The caps are looser than the test suite's (8 GB allocated, 80 s) because a user's
-- program may be larger than any in the corpus.
defaultSanityOpts :: CompilerConfig -> SanityOpts
defaultSanityOpts conf = SanityOpts
  { soConfig = conf, soSeconds = 10, soSeed = 0, soArgs = Nothing, soMayFail = False
  , soCompileCap = PointCap 300 64000000000, soHeapBytes = 3000000000
  , soCompile = compileStagesChecked, soEmit = emitCompiled TargetPython False, soRewrites = allRewrites
  , soPythons = maybe [] (: []) <$> findExecutable "python3", soTorchPythons = torchPythonCandidates }

-- | The time limit of every check that asks queries, but for check 1.
querySeconds :: SanityOpts -> Double
querySeconds opts = max 1 (soSeconds opts / 5)

-- | The time limit of what a Python process does before it can answer: importing torch
-- (2 s, and more from a cold disk), then running the module; and of compiling a module.
loadSeconds :: Double
loadSeconds = 60

-- | The time limit of the queries and draws of an emitted module. Each query is asked of the
-- interpreter too, and a batched module can take a second for each.
moduleSeconds :: SanityOpts -> Double
moduleSeconds opts = max 10 (querySeconds opts)

-- | The most samples such a check asks at.
maxQueryPoints :: Int
maxQueryPoints = 1000

-- | The largest support of a discrete program whose probabilities are summed, and the
-- most draws made to find it.
maxSupport, maxSupportDraws :: Int
maxSupport = 1000
maxSupportDraws = 20000

-- | The most draws of a module's own that are looked up in log space.
maxDoubted :: Int
maxDoubted = 200

data Check
  = SamplesMatch | SameUnoptimized | PythonAgrees | BatchedAgrees | CompileCaps | SamplesInSupport | SamplerNeverRaises
  | MarginalAnyIsOne | SumsToOne | LogSpaceMatches | AdmissionHolds | ContractHolds | PythonLimits
  | TopKZeroExact | TopKNeverInflates | BranchCountingNeutral | PerValueAgrees
  deriving (Show, Eq, Ord, Enum, Bounded)

-- | What a check judges apart, so that neither part hides behind the other.
data Part
  = Whole
  | Densities
  | Cumulative
  | Drawn       -- ^ Check 3: the values that an emitted module draws itself.
  deriving (Show, Eq, Ord, Enum, Bounded)

data Outcome
  = Held String               -- ^ and on what evidence
  | Failed [String]
  | NotChecked Reason String  -- ^ No verdict, and why.
  deriving (Show, Eq)

-- | Why a check has no verdict.
data Reason
  = DoesNotApply  -- ^ The program has nothing of what it checks, or the flags leave it out.
  | NoAnswer      -- ^ The queries have no answer, and that is another check's to judge or no fault.
  | NoEvidence    -- ^ The answers show nothing, like two that are too small to compare, or too few.
  | OutOfTime     -- ^ The time ran out before there was an answer ('outOfTime').
  | NoValue
    -- ^ There was nothing to judge at: no argument for @main@, one that the command
    -- picked and @main@ raises at, or, of a program that may raise, no draw with a density.
  | NoTool        -- ^ There is no Python here, or none with torch, to run the module on.
  deriving (Show, Eq, Ord, Enum, Bounded)

data Result = Result { rsCheck :: Check, rsPart :: Part, rsOutcome :: Outcome }
  deriving (Show, Eq)

data SanityReport = SanityReport
  { srWarnings :: [String]
    -- ^ The compile-time warnings ('programWarnings').
  , srArgs :: [IRValue]
    -- ^ The arguments @main@ was checked at.
  , srSamples :: Either String SampleCheck
    -- ^ What check 1 saw; 'Left' if it could not be made.
  , srResults :: [Result]
  , srAdvice :: [Advice]
    -- ^ What is reported and never fails the command: it is no 'Result', so 'statusOf'
    -- does not see it.
  , srSeconds :: Double
    -- ^ How long check 1 had.
  }

-- | A remark on the program, or a warning.
data Advice = Advice { adWarns :: Bool, adName :: String, adText :: String }
  deriving (Show, Eq)

outcomeOf :: Check -> Part -> SanityReport -> Maybe Outcome
outcomeOf c part r = rsOutcome <$> find (\x -> rsCheck x == c && rsPart x == part) (srResults r)

failedChecks :: SanityReport -> [Check]
failedChecks r = nub [ c | Result c _ (Failed _) <- srResults r ]

-- | Check 1 fails when P(match) is below this.
matchThreshold :: Double
matchThreshold = 0.01

data Status
  = Passed      -- ^ No check failed, and none that applies lacked the time, a value to judge at or a Python.
  | Violated    -- ^ A check failed.
  | Incomplete  -- ^ Neither.
  deriving (Show, Eq)

statusOf :: [Outcome] -> Status
statusOf os
  | not (null [ () | Failed _ <- os ]) = Violated
  | not (null [ () | NotChecked why _ <- os, why `elem` [OutOfTime, NoValue, NoTool] ]) = Incomplete
  | otherwise = Passed

sanityStatus :: SanityReport -> Status
sanityStatus = statusOf . map rsOutcome . srResults

-- | The exact, linear, scalar compile at the given optimizer level: a pruned
-- (@topK@) probability is not meant to match the sampler, and log space and
-- @--batched@ are other compiles than the one checked here. Quiet, since the program
-- is compiled several times.
sanityConfig :: CompilerConfig -> CompilerConfig
sanityConfig conf = conf
  { topKThreshold = Nothing, logSpace = False, batched = False, countBranches = False, extraSemirings = []
  , verbose = 0, showIntermediates = False, optStats = False }

-- ---------------------------------------------------------------------------
-- Compiling and running within limits

-- | What a compile left behind once its environment is dropped.
data CompileNote = CompileNote
  { cnConfig :: String
  , cnCap :: Maybe String        -- ^ the cap it ran into
  , cnContract :: [ContractCheck]
  }

-- | Why there is no compile.
data NoCompile = OverCap String | Crashed SomeException | Refused CompilerError

whyNot :: NoCompile -> String
whyNot n = case n of
  OverCap why -> why
  Crashed e -> "the compiler crashed: " ++ firstLine (show e)
  Refused err -> err

firstLine :: String -> String
firstLine = takeWhile (/= '\n')

-- | Run some part of the compiler under the compile cap, which must force its result.
capped :: SanityOpts -> IO a -> IO (Either NoCompile a)
capped opts act = do
  r <- underCap cap (withHeapLimit (soHeapBytes opts) act)
  case r of
    CapDone _ x -> return (Right x)
    CapHit -> over (printf "allocated more than %.0f GB" (fromInteger (capAllocBytes cap) / 1e9 :: Double))
    CapBackstop -> over (printf "took longer than %.0f s" (capSeconds cap))
    CapCrashed e
      | Just why <- outgrew e -> over why
      | Just (SomeAsyncException _) <- fromException e -> throwIO e
      | otherwise -> return (Left (Crashed e))
  where
    cap = soCompileCap opts
    over why = performMajorGC >> return (Left (OverCap why))

-- | Is this exception the memory running out? What to say, if so.
outgrew :: SomeException -> Maybe String
outgrew e
  | Just limit <- fromException e = Just (show (limit :: HeapLimitExceeded))
  | Just StackOverflow <- fromException e = Just "the stack overflowed"
  | Just HeapOverflow <- fromException e = Just "the heap overflowed"
  | otherwise = Nothing

-- | Compile, check the IR contract, and keep of the stages only the last.
compileNoted :: SanityOpts -> Program -> (String, CompilerConfig) -> IO (Either NoCompile CheckedIR, CompileNote)
compileNoted opts prog (name, conf) = do
  r <- capped opts $ evaluate $
    let stages = soCompile opts conf prog
        contract = contractChecks prog (fmap (fmap checkedEnv) stages)
        forcedEnv = either length (length . show . checkedEnv) (snd stages)
    in sum [ maybe 0 length m | (_, m) <- contract ] `seq` forcedEnv `seq` (contract, snd stages)
  return $ case r of
    Left why -> (Left why, CompileNote name (case why of { OverCap c -> Just c; _ -> Nothing })
                                            [ ("in a pass", Just m) | Crashed e <- [why], Just m <- [passViolation (show e)] ])
    Right (contract, compiled) -> (either (Left . Refused) Right compiled, CompileNote name Nothing contract)

-- | Run the queries of a check within a time and the heap limit. 'Left' if the memory
-- ran out; 'Right' 'Skip if the time did.
within :: SanityOpts -> Double -> IO a -> IO (Either String (Maybe a))
within opts seconds act = do
  r <- try (withHeapLimit (soHeapBytes opts) (timeout (max 1 (ceiling (seconds * 1e6))) act))
  case r of
    Right x -> return (Right x)
    Left e | Just why <- outgrew e -> performMajorGC >> return (Left why)
           | otherwise -> throwIO e

-- | What a raise of the program's own means: a partial operation outside its domain, or
-- its @error@ ('ownRaise').
data Raising
  = RaiseFails
  | RaiseAllowed    -- ^ @--mayFail@: it is counted and reported.
  | RaiseUnsettles
    -- ^ The command picked @main@'s arguments, and they may be outside its domain. Once
    -- it raises there is no verdict on it.
  deriving (Show, Eq)

raisingOf :: SanityOpts -> Either CompilerError [IRValue] -> Raising
raisingOf opts args
  | soMayFail opts = RaiseAllowed
  -- Without arguments that fit, main is asked nothing.
  | either (const True) (\as -> isNothing (soArgs opts) && not (null as)) args = RaiseUnsettles
  | otherwise = RaiseFails

-- | How running a check within its time ended.
data Ended a = Finished a | CutShort Cut | OutOfMemory String
  deriving (Show, Eq, Functor)

-- | What was still running at the end of the time, for how many seconds, and which part
-- of the check waited for it.
data Cut = Cut { cutPart :: Part, cutWhat :: String, cutSeconds :: Double }
  deriving (Show, Eq)

-- | Says what is about to run.
type Announce = Part -> String -> IO ()

timed :: SanityOpts -> Double -> (Announce -> IO a) -> IO (Ended a)
timed opts seconds act = do
  t0 <- getMonotonicTime
  current <- newIORef (Whole, "the check", t0)
  ran <- within opts seconds (act (\part what -> getMonotonicTime >>= \t -> writeIORef current (part, what, t)))
  now <- getMonotonicTime
  (part, what, since) <- readIORef current
  return $ case ran of
    Left why -> OutOfMemory why
    Right Nothing -> CutShort (Cut part what (now - since))
    Right (Just x) -> Finished x

-- | The one rule for time: a part of a check has no verdict if its time ended before it
-- had judged anything, or if what it waited for had by then run for longer than all
-- before it together. That is a value, or an answer, that it was to see and did not.
outOfTime :: Double -> Part -> Int -> Cut -> Maybe Outcome
outOfTime seconds part judged (Cut waiting what s)
  | judged == 0 || (stuck && waiting `elem` [Whole, part]) =
      Just (NotChecked OutOfTime (printf "%s was still running after %.1f s; %d were judged before" what s judged))
  | otherwise = Nothing
  where stuck = s > 0.5 * seconds

-- | For a verdict that stands all the same: what the end of the time cut short, if it had
-- run for more than a tenth of these seconds. It may be the first sign of a query that
-- never ends.
stillRunning :: Double -> Cut -> [String]
stillRunning seconds (Cut _ what s) = [ printf "%s was still running at the end, after %.2f s" what s | s > 0.1 * seconds ]

-- | How a part of a check that asks at many points stands.
data Tally = Tally
  { tlCompared :: !Int   -- ^ answers at a drawn value that were judged
  , tlLost :: !Int       -- ^ answers there that show nothing ('Lost')
  , tlBad :: !Int
  , tlFirst :: !(Maybe String)
  , tlRefused :: !Int
  , tlFirstRefused :: !(Maybe String)
  , tlRaised :: !Int
  , tlFirstRaised :: !(Maybe String)
  } deriving (Show, Eq)

noQueries :: Tally
noQueries = Tally 0 0 0 Nothing 0 Nothing 0 Nothing

-- | What one query showed.
data Finding
  = Compared Verdict
  | Lost              -- ^ The answers are too small, or infinite, for their agreement to mean anything.
  | Declined String   -- ^ No answer, and that is no failure of this check.
  | Raises String     -- ^ The program's own raise, where it may.

-- | The outcome of one part, from how its queries went.
concludeQueries :: Raising -> Double -> Part -> Ended () -> Tally -> Outcome
concludeQueries raising seconds part ended t
  -- Before a raise at a picked argument: a fault is one, whatever raised at another value.
  | Just why <- tlFirst t = Failed [ printf "%d of %d queries, e.g. %s" (tlBad t) (max (tlBad t) (tlCompared t)) why ]
  | RaiseUnsettles <- raising, Just why <- tlFirstRaised t = NotChecked NoValue (raisedAtPicked why)
  | OutOfMemory why <- ended = Failed [ "answering the queries, " ++ why ]
  | CutShort cut <- ended, Just late <- outOfTime seconds part answers cut = late
  | tlCompared t > 0 = Held (intercalate "; " (printf "%d queries" (tlCompared t) : rest))
  | tlLost t > 0 = NotChecked NoEvidence (intercalate "; " rest)
  | null rest = NotChecked NoAnswer "every draw raised"
  | otherwise = NotChecked NoAnswer (intercalate "; " rest)
  where
    answers = tlCompared t + tlLost t + tlRefused t + tlRaised t
    rest = [ printf "%d with answers too small, or infinite, to compare" (tlLost t) | tlLost t > 0 ]
        ++ [ printf "%d refused, e.g. %s" (tlRefused t) why | Just why <- [tlFirstRefused t] ]
        ++ [ printf "%d raised, e.g. %s" (tlRaised t) why | Just why <- [tlFirstRaised t] ]
        ++ concat [ stillRunning seconds cut | CutShort cut <- [ended], answers > 0, cutPart cut `elem` [Whole, part] ]

raisedAtPicked :: String -> String
raisedAtPicked why = "a raise at the arguments picked for it: " ++ why

-- | Ask at the values the program draws, up to 'maxQueryPoints' of them, for at most
-- 'querySeconds', and conclude for each of these parts. The first list is asked at no
-- value in particular, and is no evidence without the others.
overSamples :: SanityOpts -> Raising -> Seen -> Subject -> [Part] -> [(Part, IO Finding)] -> (IRValue -> [(Part, IO Finding)]) -> IO [(Part, Outcome)]
overSamples opts raising seen subj parts first at =
  overBatches opts (querySeconds opts) raising seen subj parts (1, 1) (map one first) (concatMap (map one . at))
  where one (part, query) = (part, (: []) <$> query)

-- | The same, asking at several values at once, with a finding for each. The batches are of
-- the first size and double up to the second, as long as one takes little of the time: a
-- batch of slow answers must not look like one that never comes ('outOfTime').
overBatches :: SanityOpts -> Double -> Raising -> Seen -> Subject -> [Part] -> (Int, Int) -> [(Part, IO [Finding])] -> ([IRValue] -> [(Part, IO [Finding])]) -> IO [(Part, Outcome)]
overBatches opts seconds raising seen subj parts (smallest, largest) first at = do
  draw <- drawingFrom seen subj
  ref <- newIORef (Map.fromList [ (p, noQueries) | p <- parts ])
  let count part f = modifyIORef' ref (Map.adjust f part)
      note :: Announce -> Int -> (Part, IO [Finding]) -> IO ()
      note announce drawn (part, query) = announce part (partQuery part) >> query >>= mapM_ (enter part drawn)
      enter part drawn finding = case finding of
        Compared verdict -> do
          -- Forced, so that the text does not hold on to the answers.
          bad <- forced verdict
          count part (\t -> t { tlCompared = tlCompared t + drawn, tlBad = tlBad t + maybe 0 (const 1) bad, tlFirst = tlFirst t <|> bad })
        Lost -> count part (\t -> t { tlLost = tlLost t + drawn })
        Declined _ | drawn == 0 -> return ()
        Declined why -> forced (Just why) >>= \w -> count part (\t -> t { tlRefused = tlRefused t + 1, tlFirstRefused = tlFirstRefused t <|> w })
        Raises why -> forced (Just why) >>= \w -> count part (\t -> t { tlRaised = tlRaised t + drawn, tlFirstRaised = tlFirstRaised t <|> w })
      loop :: Announce -> Int -> Int -> StdGen -> IO ()
      loop announce size n g | n > 0 = do
        t0 <- getMonotonicTime
        announce Whole "the sampler"
        (xs, g') <- draws (min size n) g
        if null xs then return () else mapM_ (note announce 1) (at xs)
        t <- getMonotonicTime
        loop announce (if t - t0 < seconds / 20 then min largest (2 * size) else size) (n - size) g'
      loop _ _ _ _ = return ()
      draws :: Int -> StdGen -> IO ([IRValue], StdGen)
      draws 0 g = return ([], g)
      draws k g = do
        let (g1, g') = split g
        drawn <- draw g1
        (xs, g'') <- draws (k - 1) g'
        return (either (const xs) (: xs) drawn, g'')
  ended <- timed opts seconds (\announce -> mapM_ (note announce 0) first >> loop announce smallest maxQueryPoints (mkStdGen (soSeed opts)))
  tallies <- readIORef ref
  return [ (part, concludeQueries raising seconds part ended t) | (part, t) <- Map.toList tallies ]
  where
    forced v = evaluate (maybe 0 length v `seq` v)

partQuery :: Part -> String
partQuery p = case p of
  Whole -> "a query"
  Densities -> "the density"
  Cumulative -> "the cumulative probability"
  Drawn -> "a draw of the module's own"

-- | One draw, or what it raised.
drawValue :: Subject -> StdGen -> IO (Either String IRValue)
drawValue subj g = answered <$> drawAttempt subj g

drawAttempt :: Subject -> StdGen -> IO (Either SomeException IRValue)
drawAttempt subj g = trySync (evaluate (let v = subjectDraw subj g in length (show v) `seq` v))

-- | The draws of @main@ that the interpreter has made of the seed's own stream, and how many
-- of them raised by the program's doing. Every check but the first starts that stream
-- anew, so a second reading of it is no new draw. Check 1's are others ('checkFor').
data Stream = Stream { stDraws :: !Int, stRaised :: !Int }

type Seen = IORef Stream

-- | 'drawValue', reading the stream from its start and noting the draws that are new.
drawingFrom :: Seen -> Subject -> IO (StdGen -> IO (Either String IRValue))
drawingFrom seen subj = do
  place <- newIORef 0
  return $ \g -> do
    drawn <- drawAttempt subj g
    let raised = case drawn of
          Left e -> subjectRaises subj (firstLine (show e))
          Right (VError _) -> True
          Right _ -> False
    modifyIORef' place (+ 1)
    n <- readIORef place
    modifyIORef' seen (\s -> if n <= stDraws s then s else Stream n (stRaised s + fromEnum raised))
    return (answered drawn)

answered :: Either SomeException IRValue -> Either String IRValue
answered r = case r of
  Left e -> Left (firstLine (show e))
  Right (VError msg) -> Left (firstLine msg)
  Right v -> Right v

-- | Ask one query.
ask :: Either CompilerError IRValue -> IO (Either String IRValue)
ask q = either (Left . noAnswerText) Right <$> askWhy q

-- | Why a query has no answer: a refusal, which the program or the compiler means, or
-- a crash.
data Unanswered = RefusedQuery String | CrashedQuery String

noAnswerText :: Unanswered -> String
noAnswerText n = case n of
  RefusedQuery why -> why
  CrashedQuery why -> why

askWhy :: Either CompilerError IRValue -> IO (Either Unanswered IRValue)
askWhy q = do
  r <- trySync (evaluate (either (\e -> length e `seq` q) (\v -> length (show v) `seq` q) q))
  return (case r of
    -- With the prefix of an 'IRError', which 'ownRaise' looks for.
    Left e -> Left ((if isJust (irErrorRaise (show e)) then RefusedQuery else CrashedQuery) (firstLine (show e)))
    Right (Left err) -> Left (RefusedQuery (firstLine err))
    Right (Right v) -> either (Left . RefusedQuery) Right (answered (Right v)))

-- ---------------------------------------------------------------------------
-- The checks

sanityCheck :: SanityOpts -> Program -> IO SanityReport
sanityCheck opts prog = case soArgs opts of
  Nothing -> sanityCheckAt opts prog (mainArguments prog (mkStdGen (soSeed opts)))
  -- A declaration that crashes this crashes the compiler too, and that is reported.
  Just as -> trySync (evaluate (givenArguments prog as)) >>= sanityCheckAt opts prog . either (const (Right as)) id

sanityCheckAt :: SanityOpts -> Program -> Either CompilerError [IRValue] -> IO SanityReport
sanityCheckAt opts prog args = do
  seen <- newIORef (Stream 0 0)
  warned <- capped opts (evaluate (let ws = map renderCompileWarning (programWarnings conf prog) in sum (map length ws) `seq` ws))
  -- The warnings and the typing are parts of the compile: once one ran into the cap, the
  -- rest would only do so again.
  verdicts <- either (return . Left . OverCap) (const (capped opts (admissionVerdicts conf prog))) (capLeft warned)
  (compiled, note) <- case capOf verdicts of
    Just why -> return (Left (OverCap why), CompileNote "the exact compile" (Just why) [])
    Nothing -> compileNoted opts prog ("the exact compile", conf)
  admission <- admissionCheckOf warned verdicts compiled
  unoptimized <- newIORef Nothing
  let unasked why outcome = (Left why, Result SamplesMatch Whole outcome : [ Result c p (NotChecked NoValue "check 1 could not run") | (c, p) <- plannedQueries opts prog ], [])
  (samples, asked, notes) <- case (compiled, args) of
    (Left why, _) -> return (unasked (whyNot why) (Failed ["there is no compile"]))
    (Right env, _) | Left why <- missing env -> return (unasked why (Failed ["there is no sampler or no density"]))
    (_, Left why) -> return (unasked why (NotChecked NoValue why))
    (Right env, Right as) -> runQueries opts prog conf raising seen env (writeIORef unoptimized . Just) as
  -- What the queries of the emitted modules and of the rewrites are asked at.
  let askable = case (samples, args) of
        (Left _, _) -> Left "check 1 could not run"
        (_, Left why) -> Left why
        (_, Right as) -> maybe (Right as) Left (find (const (raising == RaiseUnsettles)) [ why | Result SamplesMatch Whole (NotChecked NoValue why) <- asked ])
  (emittedResults, extra, sizes) <- case compiled of
    Left _ -> return ([ Result c Whole (NotChecked NoValue "there is no compile") | c <- [PythonAgrees, BatchedAgrees, PythonLimits] ], [], [])
    Right env -> emittedChecks opts prog conf raising seen env (scCounts <$> samples) askable
  advice <- case compiled of
    Left _ -> return []
    Right env -> do
      rewritten <- rewriteAdvice opts prog conf env askable
      copies <- readIORef unoptimized >>= maybe (duplicationAt0 opts prog conf env) return . fmap Right
      return [rewritten, duplicationAdvice copies (irEnvNodeCount (checkedEnv env)) sizes]
  let allNotes = note : notes ++ extra
  return SanityReport
    { srWarnings = either (const []) id warned
    , srArgs = either (const []) (const (either (const []) id args)) compiled
    , srSamples = samples
    , srResults = sortOn (\r -> (rsCheck r, rsPart r)) $
        [ Result CompileCaps Whole (capsOutcome allNotes), Result ContractHolds Whole (contractOutcome allNotes)
        , Result AdmissionHolds Whole admission ] ++ asked ++ emittedResults
    , srAdvice = advice
    , srSeconds = soSeconds opts
    }
  where
    conf = sanityConfig (soConfig opts)
    raising = raisingOf opts args
    capLeft r = maybe (Right ()) Left (capOf r)
    capOf :: Either NoCompile a -> Maybe String
    capOf r = case r of { Left (OverCap why) -> Just why; _ -> Nothing }
    missing env
      | absent genFun "main" || absent probFun "main" || absent probFun (pointName prog "main") =
          Left ("'main' needs both a generate and a probability function.\n" ++ refusedVariantsReport conf prog env)
      | otherwise = Right ()
      where absent :: (IRFunGroup -> Maybe a) -> String -> Bool
            absent variant name = isNothing (variant (lookupIREnv name (checkedEnv env)))

    -- Check 10. A crash anywhere in the compiler is one; which function it blames is
    -- the oracle's business.
    admissionCheckOf warned verdicts compiled = do
      report <- case (verdicts, either Left (Right . Right) compiled) of
        (Right (Right tp), Left (Crashed e)) -> judge tp (Left e)
        (Right (Right tp), Left (Refused err)) -> judge tp (Right (Left err))
        (Right (Right tp), Right ok) -> judge tp (Right ok)
        _ -> return ([], Nothing, "")
      let (bad10, open, summary) = report
          crashes = [ "computing the compile-time warnings crashes: " ++ firstLine (show e) | Left (Crashed e) <- [warned] ]
                 ++ [ "typing crashes: " ++ why | Right (Left why) <- [verdicts], isNothing (rejected compiled) ]
                 ++ [ whyNot why | null bad10, Left why@(Crashed _) <- [compiled] ]
      return $ case (crashes ++ bad10, compiled) of
        (bad@(_ : _), _) -> Failed bad
        ([], Left (OverCap _)) -> NotChecked OutOfTime "the program was not compiled"
        ([], Left (Refused _)) -> Held "a clean refusal"
        ([], Left (Crashed _)) -> Failed ["the compiler crashed"]
        ([], Right _) -> fromMaybe (Held summary) open
    rejected compiled = case compiled of { Left (Refused err) -> Just err; _ -> Nothing }
    judge tp compiled = do
      let seconds = max 1 (querySeconds opts / 5)
          evalLimit act = either (const Nothing) id <$> within opts seconds act
          compileLimit act = either (const Nothing) Just <$> capped opts act
      report <- admissionReport (AdmissionOpts evalLimit compileLimit (mkStdGen (soSeed opts)) (soMayFail opts) (raising == RaiseUnsettles))
                                conf prog (either (const []) (: []) args) tp compiled
      return ( map renderViolation (violations report ++ ownRaises report ++ overPromises report)
             , noVerdict seconds report
             , admissionSummary seconds report )
    -- Why check 10 has no verdict on a program that it finds nothing wrong with, if so.
    noVerdict :: Double -> AdmissionReport -> Maybe Outcome
    noVerdict seconds report
      | late@(_ : _) <- unfinished report = Just $ NotChecked OutOfTime $ intercalate "; "
          [ printf "%s of '%s' did not finish in %.1f s" (part (Admission.ckMode c)) (Admission.ckFunction c) seconds | c <- late ]
      | raising == RaiseUnsettles, Checked _ cs <- report
      , (why : _) <- [ w | c <- cs, Admission.ckFunction c == "main", Admission.Skipped w <- [Admission.ckOutcome c] ] =
          Just (NotChecked NoValue ("main was not judged: " ++ why))
      | otherwise = Nothing
    part :: Admission.Mode -> String
    part m = case m of
      Admission.ModeProbability -> "the density"
      Admission.ModeIntegrate -> "the cumulative probability"
      _ -> "the sampler"

-- | What the admission check saw of a program that passes it.
admissionSummary :: Double -> AdmissionReport -> String
admissionSummary seconds report = case report of
  Checked _ cs -> intercalate "; " $
    ("every admitted query type of every function is there, and " ++ show (length [ () | c <- cs, inference c, Admission.ckOutcome c == Admission.Value ]) ++ " queries were answered")
    : [ show (length whys) ++ " refused, e.g. " ++ f ++ ": " ++ firstLine why
      | whys@((f, why) : _) <- [[ (Admission.ckFunction c, why) | c <- cs, inference c, Admission.Refusal why <- [Admission.ckOutcome c] ]] ]
    ++ [ show (length whys) ++ " not asked, e.g. " ++ f ++ ": " ++ firstLine why ++ (if why == cutAtMadeUp then printf " in %.1f s" seconds else "")
       | whys@((f, why) : _) <- [[ (Admission.ckFunction c, why) | c <- cs, Admission.Skipped why <- [Admission.ckOutcome c] ]] ]
  _ -> "no verdicts"
  where inference c = Admission.ckMode c `elem` [Admission.ModeProbability, Admission.ModeIntegrate]

-- | What 'runQueries' judges of this program besides check 1.
plannedQueries :: SanityOpts -> Program -> [(Check, Part)]
plannedQueries opts prog =
  [ (c, p) | c <- [SameUnoptimized, LogSpaceMatches, SamplesInSupport] ++ [ f | f <- [TopKZeroExact, TopKNeverInflates], isJust (topKThreshold (soConfig opts)) ]
                  ++ [ BranchCountingNeutral | countBranches (soConfig opts) ]
           , p <- bothParts ]
  ++ [ (c, Whole) | c <- [SamplerNeverRaises, MarginalAnyIsOne, SumsToOne] ++ [ PerValueAgrees | not (null (perValueFunctions prog)) ] ]

bothParts :: [Part]
bothParts = [Densities, Cumulative]

-- | The functions with an @Enumerated@ signature, and where in it the slot is.
perValueFunctions :: Program -> [(String, [SigStep])]
perValueFunctions prog = [ (sigName s, path) | s <- signatures prog, [path] <- [sigEnumerated s] ]

capsOutcome :: [CompileNote] -> Outcome
capsOutcome notes = case [ cnConfig n ++ ": " ++ why | n@CompileNote { cnCap = Just why } <- notes ] of
  [] -> Held ("compiles: " ++ show (length notes))
  bad -> Failed bad

contractOutcome :: [CompileNote] -> Outcome
contractOutcome notes = case [ cnConfig n ++ ", " ++ stage ++ ": " ++ msg | n <- notes, (stage, Just msg) <- cnContract n ] of
  bad@(_ : _) -> Failed bad
  [] | null checks -> NotChecked NoAnswer "the program was not compiled"
     | otherwise -> Held (show (length checks) ++ " environments")
  where checks = concatMap cnContract notes

-- | Check 1, and every check that reads the program's answers ('plannedQueries').
-- It hands on what it saw of the @-O0@ compile's duplication, if it made one.
runQueries :: SanityOpts -> Program -> CompilerConfig -> Raising -> Seen -> CheckedIR -> (Duplication -> IO ()) -> [IRValue]
           -> IO (Either String SampleCheck, [Result], [CompileNote])
runQueries opts prog conf raising seen env sawUnoptimized args = do
  sampled <- try (withHeapLimit (soHeapBytes opts) (checkFor (soSeconds opts) subj (soSeed opts)))
             >>= either (\e -> maybe (throwIO e) (return . Left . ("while sampling, " ++)) (outgrew e)) (return . Right)
  (sampler, samplerTime) <- case scCounts <$> sampled of
    -- A slow density says nothing of the sampler, which is then asked alone.
    Right c | Just (Pending AskingDensity _) <- drawPending c, drawsMade c == 0 || isJust (outOfTime (soSeconds opts) Densities (drawsMade c) (cutOf c)) -> do
      alone <- surveyDraws (querySeconds opts) subj { subjectDensity = const (Right (1, 0)) } (soSeed opts) maxQueryPoints
      writeIORef seen (Stream (drawsMade alone) (drawsRaised alone))
      return (Right alone, querySeconds opts)
    c -> return (c, soSeconds opts)
  let ofCounts judge = either (NotChecked NoAnswer) judge
      first = [ Result SamplesMatch Whole (either (Failed . (: [])) (samplesOutcome raising (soSeconds opts)) sampled)
              , Result SamplerNeverRaises Whole (ofCounts (samplerOutcome raising samplerTime) sampler) ]
      picked = case (raising, sampled, sampler) of
        (RaiseUnsettles, Right sc, Right alone)
          -- A crash is a violation at any argument.
          | drawsCrashed alone + drawsCrashed (scCounts sc) + drawsNoDensity (scCounts sc) == 0 -> firstRaise (scCounts sc) <|> firstRaise alone <|> firstDensityRaise (scCounts sc)
        _ -> Nothing
  case picked of
    -- Nothing that main answers here is for or against it.
    Just why -> return ( sampled, [ Result SamplesMatch Whole (NotChecked NoValue (raisedAtPicked why)) ]
                                  ++ [ Result c p (NotChecked NoValue (raisedAtPicked why)) | (c, p) <- plannedQueries opts prog ], [] )
    Nothing -> do
      (results, notes) <- askedOf sampled
      return (sampled, first ++ results, notes)
  where
    askedOf sampled = do
      marginal <- if pruneAnyChecks conf then return (NotChecked DoesNotApply "--pruneAnyChecks drops ANY queries") else do
        r <- timed opts (querySeconds opts) (\announce -> announce Whole "P(ANY)" >> ask (prob env VAny))
        return $ case r of
          OutOfMemory why -> Failed ["answering P(ANY), " ++ why]
          CutShort (Cut _ what s) -> NotChecked OutOfTime (printf "%s was still running after %.1f s" what s)
          Finished (Left err)
            | excused err -> NotChecked (if raising == RaiseUnsettles then NoValue else NoAnswer) ("P(ANY) raised: " ++ err)
            | otherwise -> Failed ["P(ANY): " ++ err]
          Finished (Right v) -> maybe (Held "1 query") (Failed . (: [])) ((if raising == RaiseAllowed then anyIsAtMostOne else anyIsOne) v)
      mass <- sumsToOne opts raising seen subj
      cumulative <- if not hasCdf then return [] else overSamples opts raising seen subj [Cumulative] [] (\x -> [(Cumulative, cumulativeAt x)])
      (unoptimized, note0) <- withCompile ("-O" ++ show otherLevel, conf { optimizerLevel = otherLevel }) $ \name other -> do
        outcomes <- judgedBy name other [(SameUnoptimized, \e -> compareWith e (evidently id (sameAnswer configTolerance)))]
        sequence_ [ duplicationOf opts e >>= either (const (return ())) sawUnoptimized | otherLevel == 0, Right e <- [other] ]
        return outcomes
      (logged, noteLog) <- withCompile ("--logSpace", conf { logSpace = True }) $ \name other -> do
        outcomes <- judgedBy name other [(LogSpaceMatches, \e -> compareWith e (evidently exp (withExact (logMatchesLinear configTolerance))))]
        support <- either (return . NotChecked NoAnswer) (densitiesInSupport (either (Left . whyNot) Right other) . scCounts) sampled
        return (Result SamplesInSupport Densities support : outcomes)
      (pruned, noteTopK) <- maybe (return ([], [])) (\t ->
          against ("--topKCutoff " ++ show t, conf { topKThreshold = Just t })
                  [ (TopKZeroExact, \e -> compareWith (withTopKCutoff 0 e) (evidently id (sameAnswer configTolerance)))
                  , (TopKNeverInflates, \e -> compareWith (withTopKCutoff t e) (evidently id neverInflates)) ]) (topKThreshold (soConfig opts))
      (counted, noteCount) <- if not (countBranches (soConfig opts)) then return ([], []) else
          against ("--countBranches", conf { countBranches = True })
                  [(BranchCountingNeutral, \e -> compareWith e (evidently id (withExact (countingChangesNothing configTolerance))))]
      perValue <- mapM (fmap (Result PerValueAgrees Whole) . perValueCheck) (perValueFunctions prog)
      return ( [ Result MarginalAnyIsOne Whole marginal, Result SumsToOne Whole mass ]
               ++ withoutCdf SamplesInSupport cumulative ++ unoptimized ++ logged ++ pruned ++ counted ++ perValue
             , concat [note0, noteLog, noteTopK, noteCount] )

    oracle = checkOracle prog
    subj = programSubject prog env args
    point = pointName prog "main"
    prob e = runProbWith oracle e point args
    cdf e = runIntegWith oracle e point args
    otherLevel = if optimizerLevel conf == 0 then 2 else 0
    excused err = raising /= RaiseFails && ownRaise prog err

    hasCdf = isJust (integFun (lookupIREnv point (checkedEnv env)))
    parts = Densities : [ Cumulative | hasCdf ]
    withoutCdf c outcomes = [ Result c p o | (p, o) <- outcomes ]
                         ++ [ Result c Cumulative (NotChecked DoesNotApply "no cumulative variant") | not hasCdf ]

    withExact j exact other = case exact of
      VProbDim p d -> j (p, d) other
      v -> Just ("not a probability result: " ++ show v)

    -- The second answer, brought to linear space, says whether the two are evidence.
    evidently toLinear judge a b = case (a, b) of
      -- Check 5 has the last word on an answer that is no number.
      (VProbDim p _, _) | isNaN p -> Lost
      (VProbDim p d, VProbDim q _) -> found p d (toLinear q)
      (VProbDim p d, VProbDimBC q _ _) -> found p d (toLinear q)
      _ -> Compared (judge a b)
      where found p d q = maybe Lost Compared (evident configTolerance d p q (judge a b))

    -- Check 5, on the draws check 1 made. The ones whose density linear space may not be
    -- able to hold are drawn again, and asked for in log space.
    densitiesInSupport logEnv c
      | null (outOfRangeSeeds c) = return (supportOutcome raising (soSeconds opts) c Nothing)
      | otherwise = supportOutcome raising (soSeconds opts) c . Just <$> case logEnv of
          Left why -> return (NotChecked NoAnswer ("there is no log-space compile to judge them by: " ++ firstLine why))
          Right e -> overSeeds (reverse (outOfRangeSeeds c)) (inLogSpace e)

    -- Ask at the values these generators give.
    overSeeds :: [StdGen] -> (IRValue -> IO Verdict) -> IO Outcome
    overSeeds seeds judge = do
      done <- newIORef (0 :: Int)
      let go :: Announce -> [StdGen] -> IO Verdict
          go _ [] = return Nothing
          go announce (g : gs) = do
            announce Densities "the density in log space"
            drawn <- drawValue subj g
            verdict <- either (return . Just) judge drawn
            bad <- evaluate (maybe 0 length verdict `seq` verdict)
            modifyIORef' done (+ 1)
            maybe (go announce gs) (return . Just) bad
      ended <- timed opts (querySeconds opts) (`go` seeds)
      n <- readIORef done
      return $ case ended of
        OutOfMemory why -> Failed ["asking in log space, " ++ why]
        Finished (Just why) -> Failed [why]
        CutShort cut | Just late <- outOfTime (querySeconds opts) Densities n cut -> late
        CutShort cut -> Held (intercalate "; " (looked n : stillRunning (querySeconds opts) cut))
        Finished Nothing -> Held (looked n)
      where looked n = show n ++ " looked up in log space"

    inLogSpace e x = do
      linear <- ask (prob env x)
      logged <- ask (prob e x)
      return $ case (linear, logged) of
        (_, Left err) | excused err -> Nothing
                      | otherwise -> Just (at ("no answer in log space: " ++ err))
        (Right (VProbDim p _), Right (VProbDim q d))
          | linearLoses p q -> Nothing
          | otherwise -> Just (at (printf "%s (dim %d), %s" (show p) d (linearFault p q)))
        (l, v) -> Just (at ("not a probability result: " ++ either id show l ++ ", in log space " ++ either id show v))
      where at m = "the density at " ++ brief (show x) ++ " is " ++ m

    cumulativeAt x = do
      r <- askWhy (cdf env x)
      let at m = "cdf(" ++ brief (show x) ++ "): " ++ m
      return $ case r of
        Right v -> Compared (at <$> cumulativeProblem v)
        Left no | excused (noAnswerText no) -> Raises (at (noAnswerText no))
        Left (RefusedQuery why) | not (ownRaise prog why) -> Declined (at why)
        Left no -> Compared (Just (at ("no answer: " ++ noAnswerText no)))

    withCompile config@(name, _) k = do
      (other, note) <- compileNoted opts prog config
      r <- k name other
      return (r, [note])

    -- Another compile of the program, held against the exact one: probabilities,
    -- cumulative ones, and P(ANY).
    against config checks = withCompile config (\name other -> judgedBy name other checks)

    judgedBy name other checks = case other of
      Left why@(OverCap _) -> return [ Result c p (NotChecked OutOfTime ("its compile " ++ whyNot why)) | (c, _) <- checks, p <- bothParts ]
      Left why -> return [ Result c Whole (Failed ["the exact compile succeeds, but at " ++ name ++ ": " ++ whyNot why]) | (c, _) <- checks ]
      Right env' -> concat <$> mapM (\(c, run) -> withoutCdf c <$> run env') checks

    compareWith env' judge = overSamples opts raising seen subj parts [ onBoth Densities VAny | not (pruneAnyChecks conf) ]
                                         (\x -> [ onBoth part x | part <- parts ])
      where
        onBoth part x = (,) part $ do
          let (what, query) = if part == Cumulative then ("cdf", cdf) else ("p", prob)
              at m = what ++ "(" ++ brief (show x) ++ "): " ++ m
          exact <- ask (query env x)
          other <- ask (query env' x)
          return $ case (exact, other) of
            (Left why, _) | excused why -> Raises (at why)
            (_, Left why) | excused why -> Raises (at why)
            (Left why, Left _) -> Declined (at why)
            (Right _, Left err) -> Compared (Just (at ("only the exact compile answers: " ++ err)))
            (Left err, Right _) -> Compared (Just (at ("the exact compile does not answer: " ++ err)))
            (Right a, Right b) -> case judge a b of
              Compared verdict -> Compared (at <$> verdict)
              lost -> lost

    -- A helper's arguments are made up, and nobody can pass better ones: where it raises at
    -- them, that is not for the user to settle.
    perValueCheck (f, path)
      | f == "main" = checkAt seen raising args
      | otherwise = case argumentsOf f prog (mkStdGen (soSeed opts)) of
          Left why -> return (NotChecked NoAnswer why)
          Right [] -> newIORef (Stream 0 0) >>= \own -> checkAt own (if raising == RaiseAllowed then RaiseAllowed else RaiseFails) []
          Right as -> (\o -> case o of
            NotChecked NoValue why -> NotChecked NoAnswer (why ++ madeUp as)
            NotChecked OutOfTime why -> NotChecked OutOfTime (why ++ madeUp as)
            _ -> o) <$> (newIORef (Stream 0 0) >>= \own -> checkAt own RaiseUnsettles as)
      where
        madeUp as = "; its arguments were made up, and -p does not set them: " ++ argumentsText as
        checkAt stream rule as
          | isNothing (probFun (lookupIREnv f (checkedEnv env))) =
              return (NotChecked NoAnswer (firstLine (either id (const "") (runProbWith oracle env f as VAny))))
          | otherwise = named <$> overSamples opts rule stream (subjectWith prog oracle env (f, pointName prog f) as) [Whole]
                                              [perValueAt rule as VAny] (\x -> [perValueAt rule as x])
        named os = case os of
          [(_, Held how)] -> Held (f ++ ": " ++ how)
          [(_, NotChecked reason why)] -> NotChecked reason (f ++ ": " ++ why)
          _ -> Failed (concat [ why | (_, Failed why) <- os ])
        perValueAt rule as x = (,) Whole $ do
          r <- ask (runProbWith oracle env f as x)
          let decoded = r >>= decodePerValue
              tiny = either (const False) (\v -> and [ tooSmall configTolerance d p p | (p, d) <- zip (pvProbs v) (pvDims v) ]) decoded
          problems <- trySync (evaluate (let ps = either (: []) (perValueProblems configTolerance configTolerance (runProbWith oracle env (pointName prog f) as) path x) decoded
                                         in length (concat ps) `seq` ps))
          let at m = f ++ " at " ++ brief (show x) ++ ": " ++ m
          return $ case either (\e -> [firstLine (show e)]) id problems of
            [] | tiny -> Lost
               | otherwise -> Compared Nothing
            m : _ | rule /= RaiseFails && ownRaise prog m -> Raises (at m)
                  | otherwise -> Compared (Just (at m))

-- ---------------------------------------------------------------------------
-- The emitted Python: checks 3 and 12

-- | Emit the program for each Python backend as the user's flags have it, measure the
-- module against CPython's limits, and compare its answers with the interpreter's at the
-- program's draws ('askable', or why there is nothing to ask at). One module at a time.
-- Also gives the size of each module, in characters.
--
-- The answers a @--batched@ module is held to are those of the scalar compile with the
-- same flags, so that its own compile is under check as well. The draws are check 1's.
emittedChecks :: SanityOpts -> Program -> CompilerConfig -> Raising -> Seen -> CheckedIR -> Either String DrawCounts -> Either String [IRValue] -> IO ([Result], [CompileNote], [(String, Int)])
emittedChecks opts prog conf raising seen exact drawn askable = do
  -- Without a flag that matters here, that is the compile there is.
  (scalar, noteScalar) <- if show (userConfig False) == show conf then return (Right exact, []) else fmap (: []) <$> compileFor Scalar
  (results, limitsScalar, note1, size1) <- emitted Scalar scalar scalar
  (batchedEnv, noteBatched) <- compileFor Batched
  (results', limitsBatched, note2, size2) <- emitted Batched scalar batchedEnv
  return ( Result PythonLimits Whole (limitsOutcome [("Python", limitsScalar), ("--batched", limitsBatched)]) : results ++ results'
         , noteScalar ++ note1 ++ noteBatched : note2, size1 ++ size2 )
  where
    userConfig isBatched = (soConfig opts) { batched = isBatched, verbose = 0, showIntermediates = False, optStats = False }
    configOf mode = userConfig (mode == Batched)
    compileFor mode = compileNoted opts prog ("the compile for " ++ backendName mode, configOf mode)
    checkOf mode = case mode of { Scalar -> PythonAgrees; Batched -> BatchedAgrees }

    emitted :: Mode -> Either NoCompile CheckedIR -> Either NoCompile CheckedIR -> IO ([Result], Outcome, [CompileNote], [(String, Int)])
    emitted mode reference compiled = do
      source <- case compiled of
        Left why -> return (Left why)
        Right env -> (>>= either (Left . Refused) Right) <$> capped opts (evaluate (either (\e -> length e `seq` Left e) (\src -> let t = T.pack src in t `seq` Right t) (soEmit opts (configOf mode) env)))
      let result part o = Result (checkOf mode) part o
          notes = [ CompileNote ("the code generator for " ++ backendName mode) (Just why) [] | Left (OverCap why) <- [source], Right _ <- [compiled] ]
      case source of
        Left why -> let o = noModule why in return ([result Whole o], o, notes, [])
        Right src -> do
          limit <- moduleLimits opts src
          outcomes <- case (askable, reference) of
            (Left why, _) -> return [(Whole, NotChecked NoValue why)]
            (_, Left why) -> return [(Whole, NotChecked NoAnswer ("no scalar compile to compare with: " ++ firstLine (whyNot why)))]
            (Right args, Right env) -> moduleAgrees opts prog raising seen exact drawn mode (configOf mode) env args src
          return (map (uncurry result) outcomes, limit, notes, [(backendName mode, T.length src)])

backendName :: Mode -> String
backendName mode = case mode of { Scalar -> "Python"; Batched -> "--batched" }

-- | A program that a backend does not take is no violation; a crash is one.
noModule :: NoCompile -> Outcome
noModule why = case why of
  Crashed _ -> Failed [whyNot why]
  OverCap _ -> NotChecked OutOfTime (whyNot why)
  Refused _ -> NotChecked NoAnswer (whyNot why)

-- | Check 12 on one module. A module past a limit that is only a margin still runs.
moduleLimits :: SanityOpts -> T.Text -> IO Outcome
moduleLimits opts src = soPythons opts >>= \found -> case found of
  [] -> return (NotChecked NoTool "no python3 to compile the module with")
  python : _ -> do
    r <- measureModules python loadSeconds (soHeapBytes opts) [("m", src)]
    return $ case r of
      Left (NoDirectory why) -> NotChecked NoTool (noDirectory why)
      Left (NoProbe why) -> NotChecked NoTool ("python3 cannot measure it: " ++ why)
      Left (ProbeDied why) -> Failed ["compiling the module, " ++ why]
      Left ProbeLate -> NotChecked OutOfTime (printf "compiling the module took longer than %.0f s" loadSeconds)
      Right measured -> case Map.lookup "m" measured of
        Nothing -> Failed ["compiling the module gave no result"]
        Just ms | bad@(_ : _) <- maybe (pastLimits [Kept] ms) (: []) (doesNotCompile ms) -> Failed bad
                | otherwise -> Held (intercalate ", " ([ limitName l ++ " " ++ show (limitOf l ms) | l <- limits ] ++ map ("a Python with less room may not load it: " ++) (pastLimits [Margin] ms)))

noDirectory :: String -> String
noDirectory why = "no temporary directory for the module (TMPDIR): " ++ why

limitsOutcome :: [(String, Outcome)] -> Outcome
limitsOutcome modules
  | bad@(_ : _) <- [ name ++ ": " ++ why | (name, Failed whys) <- modules, why <- whys ] = Failed bad
  | (name, NotChecked reason why) : _ <- [ m | m@(_, NotChecked reason _) <- modules, reason /= NoAnswer ] = NotChecked reason (name ++ ": " ++ why)
  | ok@(_ : _) <- [ name ++ ": " ++ how | (name, Held how) <- modules ] = Held (intercalate "; " ok)
  | otherwise = NotChecked NoAnswer (intercalate "; " [ name ++ ": " ++ firstLine why | (name, NotChecked _ why) <- modules ])

-- | Check 3 on one module: its answers against the interpreter's on this compile, and its
-- own draws against its own density.
moduleAgrees :: SanityOpts -> Program -> Raising -> Seen -> CheckedIR -> Either String DrawCounts -> Mode -> CompilerConfig -> CheckedIR -> [IRValue] -> T.Text -> IO [(Part, Outcome)]
moduleAgrees opts prog raising seen exact drawn mode conf reference args src
 | mode == Batched, holdsSymbol (adts prog) returned = return (whole (NotChecked NoAnswer "a Symbol in main's result has no batched form"))
 | otherwise = do
  passed <- trySync (evaluate (let r = (\own -> [ (m, hidden m ++ own) | m <- [minBound .. maxBound] ]) <$> backendArguments (adts prog) mode types args in length (show r) `seq` r))
  case either (Left . firstLine . show) id passed of
    Left why -> return [(Whole, NotChecked NoAnswer ("an argument that Python has no form for: " ++ why))]
    Right passing -> do
      pythons <- if mode == Batched then soTorchPythons opts else soPythons opts
      attempt [] pythons SessionSpec
        { ssPython = "", ssMode = mode, ssModule = if mode == Batched then src else stubTorchText src
        , ssNetworks = backendNetworks prog oracle, ssArgs = \m -> fromMaybe [] (lookup m passing), ssSeed = soSeed opts
        , ssMemory = soHeapBytes opts, ssSeconds = 3 * loadSeconds + moduleSeconds opts }
  where
    oracle = checkOracle prog
    (types, returned) = maybe ([], NotSetYet) functionType (either (const Nothing) (lookup "main" . functions) (rtypedProgram prog))
    hidden m = map plainArgument $ case m of
      Forward -> fst (hiddenArguments reference)
      Unpruned -> fst (hiddenArguments unpruned)
      Integrate -> snd (hiddenArguments reference)
      Generate -> []
    unpruned = maybe reference (const (withTopKCutoff 0 reference)) (topKThreshold conf)
    point = pointName prog "main"
    hasCdf = isJust (integFun (lookupIREnv point (checkedEnv reference)))
    parts = [Densities, Drawn] ++ [ Cumulative | hasCdf ]
    whole o = [(Whole, o)]

    -- The first Python that can import the runtime is the one.
    attempt said [] _ = return (whole (NotChecked NoTool (tool ++ concat [ " (" ++ firstLine why ++ ")" | why <- take 1 (reverse said) ])))
    attempt said (python : others) spec = do
      r <- withPythonSession spec { ssPython = python } $ \s -> do
        up <- timed opts loadSeconds (\_ -> loadRuntime s)
        case up of
          Finished (Left why) -> return (Left why)
          Finished (Right ()) -> Right <$> (timed opts loadSeconds (\_ -> loadModule s) >>= started "loading the module" (questions s))
          _ -> Right <$> started "importing the runtime library" (return []) (fmap (const (Right ())) up)
      case r of
        Left (NoPlace why) -> return (whole (NotChecked NoTool (noDirectory why)))
        Left (NoPython why) -> attempt (why : said) others spec
        Right (Left why) -> attempt (why : said) others spec
        Right (Right outcomes) -> return outcomes
    tool = if mode == Batched then "no Python that can import torch; NEST_TORCH_PYTHON names one" else "no python3"

    started :: String -> IO [(Part, Outcome)] -> Ended (Either String ()) -> IO [(Part, Outcome)]
    started what next ended = case ended of
      Finished (Right ()) -> next
      Finished (Left why) -> return (whole (Failed [what ++ " raises " ++ why]))
      CutShort _ -> return (whole (NotChecked OutOfTime (printf "%s was still running after %.0f s" what loadSeconds)))
      OutOfMemory why -> return (whole (Failed [what ++ ", " ++ why]))

    questions s = do
      doubted <- newIORef []
      raises <- newIORef (OwnRaises 0 0 0 Nothing)
      outcomes <- overBatches opts (moduleSeconds opts) raising seen (programSubject prog exact args) parts sizes
                    (if pruneAnyChecks conf then [] else [(Densities, compareAt s Forward point [VAny])])
                    (\xs -> [ (Densities, compareAt s Forward point xs) ]
                         ++ [ (Densities, compareAt s Forward "main" xs) | point /= "main" ]
                         ++ [ (Cumulative, compareAt s Integrate point xs) | hasCdf ]
                         ++ [ (Drawn, drawnAt s doubted raises (length xs)) ])
      doubts <- readIORef doubted
      stream <- readIORef seen
      let interpreted = either (const 0) drawsMade drawn + stDraws stream
      blame <- if sawIn drawsRaised || stRaised stream > 0 then return Nothing else raiseProblem interpreted <$> readIORef raises
      settled <- mapM (\(p, o) -> (,) p <$> if p == Drawn then settleDraws (reverse doubts) (blamed blame o) else return o) outcomes
      return (settled ++ [ (Cumulative, NotChecked DoesNotApply "no cumulative variant") | not hasCdf ])
    -- Several at once, for faults that a batch of one hides.
    sizes = if mode == Batched then (2, 16) else (1, 1)

    query method e f x = case method of
      Forward -> runProbWith oracle e f args x
      Integrate -> runIntegWith oracle e f args x
      _ -> runProbWith oracle unpruned f args x

    compareAt s method f xs = do
      expected <- mapM (askWhy . query method reference f) xs
      answers <- askAll s f method xs
      sequence (zipWith3 (judged method f) xs expected answers)

    askAll s f method xs = do
      together <- askModule s f method xs
      case together of
        Right as -> return as
        -- A raise is of the whole batch. Whose it is shows when each is asked alone.
        Left why | length xs == 1 -> return [Left why]
                 | otherwise -> do
          alone <- mapM (\x -> either Left (concatEither why) <$> askModule s f method [x]) xs
          return (if any isLeft alone then alone else map (const (Left ("a batch of " ++ show (length xs) ++ " raises, and none of it alone: " ++ why))) xs)
    concatEither why as = case as of { [a] -> a; _ -> Left why }

    -- topK drops a branch below its cutoff, and rounding decides for one that is at it. An
    -- answer that the interpreter gives just beside the cutoff is then no fault, and no
    -- evidence either.
    judged method f x expected answer = case (judge method f x expected answer, topKThreshold conf) of
      (Compared (Just bad), Just t) -> do
        beside <- mapM (\k -> askWhy (query method (withTopKCutoff (t * k) reference) f x)) [1 - 1e-9, 1 + 1e-9]
        let isFault e = case judge method f x e answer of { Compared (Just _) -> True; _ -> False }
        return (if all isFault beside then Compared (Just bad) else Lost)
      (finding, _) -> return finding

    judge method f x expected answer = case (expected, answer) of
      -- What may raise by design still raises in both.
      (Left why, Right _) | raising == RaiseAllowed, RefusedQuery _ <- why, ownRaise prog (noAnswerText why) -> onlyModule why
      (Left why, _) | noFault why -> Raises (at (noAnswerText why))
      (Left why, Left _) -> Declined (at (noAnswerText why))
      (Left why, Right _) -> onlyModule why
      (Right _, Left why) | picked && raisesOwn why -> Raises (at ("the module raises " ++ why))
                          | otherwise -> Compared (Just (at ("only the interpreter answers; the module raises " ++ why)))
      (Right a, Right b) -> case backendAgrees (logSpace conf) a b of
        Nothing -> Lost
        Just Nothing -> Compared Nothing
        Just bad -> Compared (at <$> bad)
      where onlyModule why = Compared (Just (at ("the interpreter does not answer (" ++ noAnswerText why ++ "), the module does: " ++ either id show answer)))
            at m = (if method == Integrate then "cdf(" else "p(") ++ brief (show x) ++ (if f == "main" || f == point then "" else ", " ++ f) ++ "): " ++ m

    picked = isNothing (soArgs opts) && not (null args)

    -- At an argument that the command picked, neither a raise nor a crash of the
    -- interpreter says anything of the module.
    noFault why = raising /= RaiseFails && ownRaise prog (noAnswerText why)
               || picked && (case why of { CrashedQuery _ -> True; RefusedQuery _ -> False })

    -- The module may evaluate an arm that the interpreter does not take, and a picked
    -- argument may be outside the domain of a partial operation there. The batched
    -- runtime has one message for a head, a tail and an index. A theta tree is a plain
    -- list, whose end only a batched module reads past where the interpreter does not.
    raisesOwn why = ownRaise prog why || "IndexError: InferenceList index out of range" `isInfixOf` why
                 || why `elem` map ("Exception: " ++) (errorMessages prog)
                 || (mode == Batched && "IndexError: list index out of range" `isInfixOf` why)

    -- Have the module draw, and ask its own density at the draws, with topK pruning
    -- nothing. The random numbers are its own, so there is no draw of the interpreter's to
    -- compare with. The first draws with a density of 0, infinity or NaN are kept in
    -- 'doubted'.
    drawnAt :: Session -> IORef [(IRValue, Double)] -> IORef OwnRaises -> Int -> IO [Finding]
    drawnAt s doubted raises n = drawModule s "main" n >>= \r -> case r of
      -- A batch raises as a whole, where only some of the draws may have to. The single
      -- draws are new ones, so they don't clear it as they would a query: if none of them
      -- raises, the batch counts as one raise in its n draws.
      Left why | n > 1 && drawsOwn why -> do
        before <- orRaised <$> readIORef raises
        alone <- replicateM n (drawnAt s doubted raises 1)
        after <- orRaised <$> readIORef raises
        batch <- if after > before then return [] else (: []) <$> noDraw raises n why
        return (batch ++ concat alone)
               | otherwise -> (: []) <$> noDraw raises n why
      Right draws -> do
        modifyIORef' raises (\o -> o { orDraws = orDraws o + length (filter isRight draws) })
        let values = [ v | Right v <- draws ]
        answers <- if null values then return [] else askAll s point Unpruned values
        found <- sequence (zipWith (ownDensity doubted) values answers)
        none <- sequence [ noDraw raises 1 why | Left why <- draws ]
        return (none ++ found)

    -- A raise of so many draws at once. One of the program's own kind is counted, and may be
    -- excused ('excusedAtPicked', or the interpreter's sampler raised in this run) or
    -- blamed ('raiseProblem') in the end.
    noDraw raises n why
      | "unexpected answer: ?function" `isPrefixOf` why = return (Declined "the module draws a function, which has no form here")
      | "NotImplementedError: batched generate: " `isPrefixOf` why = return (Declined said)
      | not (drawsOwn why) = return (Compared (Just said))
      | otherwise = do
          if picked && excusedAtPicked why then return () else evaluate (length said) >>
            modifyIORef' raises (\o -> o { orDraws = orDraws o + n, orRaised = orRaised o + 1, orBatches = orBatches o + fromEnum (n > 1), orFirst = orFirst o <|> Just said })
          -- Without '--mayFail', check 6 judges the program for it.
          return ((if raising == RaiseFails then Declined else Raises) said)
      where said = "the module's generate raises " ++ why

    blamed problem outcome = case outcome of
      Failed _ -> outcome
      _ -> maybe outcome (Failed . (: [])) problem

    -- A read past the end of a theta tree is an IndexError of a plain list, and nothing
    -- else in a scalar module is.
    drawsOwn why = excusedAtPicked why || (readsThetas && "IndexError: list index out of range" `isInfixOf` why)

    -- A batched module has no other word for an @error@ of the program's that is reached.
    excusedAtPicked why = raisesOwn why
                || (mode == Batched && not (null (errorMessages prog)) && "generate: result is an unmasked poison()" `isInfixOf` why)

    ownDensity doubted v answer = case answer of
      Right (VProbDim p _) -> positive p
      Right (VProbDimBC p _ _) -> positive p
      Right other -> return (fault ("its own density there is no probability result: " ++ show other))
      Left why -> askWhy (query Unpruned reference point v) >>= \expected -> return $ case judge Unpruned point v expected answer of
        -- Check 5 has judged a program whose own draws have no density.
        Declined _ | not (sawIn drawsNoDensity || sawIn drawsDensityRaised) -> fault ("its own density there raises " ++ why)
        finding -> finding
      where
        fault m = Compared (Just (drawnValue v m))
        positive p
          | not (isNaN p || isInfinite p) && (logSpace conf || p > 0) = return (Compared Nothing)
          | otherwise = modifyIORef' doubted (\vs -> if length vs < maxDoubted then (v, p) : vs else vs) >> return Lost
    drawnValue v m = "the module draws " ++ brief (show v) ++ ", and " ++ m

    sawIn count = either (const False) ((> 0) . count) drawn
    readsThetas = or [ case e of { ThetaI _ _ -> True; Subtree _ _ -> True; _ -> False } | e <- expressions prog ]

    -- A density of 0, infinity or NaN at a draw is right only where linear space cannot
    -- hold it, which the interpreter's log-space compile tells, as in check 5.
    settleDraws doubts outcome = case outcome of
      Failed _ -> return outcome
      _ | null doubts -> return outcome
      _ -> do
        (compiled, _) <- compileNoted opts prog ("--logSpace", (sanityConfig (soConfig opts)) { logSpace = True })
        case compiled of
          Left why -> return (NotChecked (case why of { OverCap _ -> OutOfTime; _ -> NoAnswer }) ("the module's density at a draw is 0, infinity or NaN, and there is no log-space compile to judge it by: " ++ firstLine (whyNot why)))
          Right e -> do
            ended <- timed opts (moduleSeconds opts) (\announce -> announce Drawn "the density in log space" >> firstFault e doubts)
            return $ case ended of
              Finished (Just why) -> Failed [why]
              Finished Nothing -> outcome
              OutOfMemory why -> Failed ["asking in log space, " ++ why]
              CutShort (Cut _ what t) -> NotChecked OutOfTime (printf "%s was still running after %.1f s" what t)
    firstFault _ [] = return Nothing
    firstFault e ((v, p) : rest) = do
      logged <- ask (runProbWith oracle e point args v)
      let fault m = let why = drawnValue v ("its own density there is " ++ show p ++ ", " ++ m) in length why `seq` return (Just why)
      case logged of
        Right (VProbDim q _) | not (logSpace conf) && linearLoses p q -> firstFault e rest
                             | logSpace conf -> fault ("in log space, where the interpreter has " ++ show q)
                             | otherwise -> fault (linearFault p q)
        other -> fault ("and in log space there is no answer: " ++ either id show other)

-- | The draws of an emitted module, and those that raised as the program itself may, with
-- no picked argument to excuse it. A batch
-- that raised, and none of its draws alone, is one raise.
data OwnRaises = OwnRaises
  { orDraws :: !Int
  , orRaised :: !Int
  , orBatches :: !Int          -- ^ the raises of a batch alone
  , orFirst :: !(Maybe String) -- ^ what the first raise said
  }

-- | Are these raises the module's fault, given the number of the interpreter's draws, none
-- of which raised? A program may raise so rarely that the interpreter just did not meet it.
-- Had both the same chance to raise, the raises would be any of all the draws, and the
-- probability that they are all the module's is hypergeometric. The module is blamed if that
-- is below 0.001.
raiseProblem :: Int -> OwnRaises -> Maybe String
raiseProblem interpreted (OwnRaises made raised batches first) = case first of
  Just why | chance < (0.001 :: Double) ->
    Just (printf "%s, e.g. %s; the interpreter's sampler raised in none of %d draws" how why interpreted)
  _ -> Nothing
  where
    chance = product [ fromIntegral (made - i) / fromIntegral (made + interpreted - i) | i <- [0 .. raised - 1] ]
    how | batches == raised = printf "%d batches raise (only in batches: redrawn one at a time, none does)" raised
        | otherwise = printf "%d raises in %d draws" raised made :: String

-- ---------------------------------------------------------------------------
-- What is reported and never fails the command

-- | The values the rewritten programs are asked at.
rewritePoints :: Int
rewritePoints = 5

-- | Do programs that mean the same ("SPLL.Rewrites") answer alike? One after the other,
-- for 'querySeconds' in all.
rewriteAdvice :: SanityOpts -> Program -> CompilerConfig -> CheckedIR -> Either String [IRValue] -> IO Advice
rewriteAdvice _ _ _ _ (Left why) = return (Advice False "rewrites" ("not compared: " ++ firstLine why))
rewriteAdvice opts prog conf env (Right args) = do
  ref <- newIORef (0 :: Int, [], [], 0 :: Int)
  ended <- timed opts (querySeconds opts) $ \announce -> do
    announce Whole "the program at its draws"
    points <- answeredDraws rewritePoints (50 :: Int) (mkStdGen (soSeed opts))
    if null points then return False else do
      let go rest = trySync (evaluate (nextRewrite rest)) >>= \next -> case next of
            Left e -> evaluateFinding "a rewrite of the program" (Left (True, "making it crashes: " ++ show e)) >>= modifyIORef' ref
            Right Nothing -> return ()
            Right (Just ((name, p), others)) -> do
              announce Whole (brief name)
              judged points p >>= evaluateFinding name >>= modifyIORef' ref
              go others
      go (soRewrites opts prog)
      return True
  (alike, bad, crashed, refused) <- readIORef ref
  let count n what = [ printf "%d %s" n what | n > 0 ] :: [String]
      counts = intercalate ", " (count alike "answer alike" ++ count (length bad) "do not" ++ count (length crashed) "crash the compiler or a query" ++ count refused "have no answer")
      text = (if null counts then "no program compared" else "of the programs that mean the same, " ++ counts)
          ++ (case ended of { CutShort cut -> "; then the time ran out" ++ concatMap (": " ++) (stillRunning (querySeconds opts) cut); OutOfMemory why -> "; then " ++ why; Finished _ -> "" })
          ++ concat [ ", e.g. " ++ why | why : _ <- [reverse bad ++ reverse crashed] ]
  return $ case ended of
    Finished False -> Advice False "rewrites" "not compared: the program has no answer at its draws"
    _ -> Advice (not (null bad && null crashed)) "rewrites" text
  where
    prob p e x = runProbWith (checkOracle p) e (pointName p "main") args x
    subj = programSubject prog env args
    -- The next one, made in full, since that may crash.
    nextRewrite rest = case rest of
      [] -> Nothing
      one@(name, p) : others -> length name `seq` length (show p) `seq` Just (one, others)
    answeredDraws 0 _ _ = return []
    answeredDraws _ 0 _ = return []
    answeredDraws k tries g = do
      let (g1, g') = split g
      drawn <- drawValue subj g1
      answer <- either (return . Left) (\x -> fmap ((,) x) <$> ask (prob prog env x)) drawn
      case answer of
        Right (x, VProbDim p d) | not (isNaN p) -> ((x, (p, d)) :) <$> answeredDraws (k - 1 :: Int) (tries - 1) g'
        _ -> answeredDraws k (tries - 1) g'

    -- What there is to say of a program: 'Right' of a difference, 'Left' of no answer.
    judged points p = do
      compiled <- capped opts (evaluate (let c = snd (soCompile opts conf p) in either length (length . show . checkedEnv) c `seq` c))
      case compiled of
        Left (Crashed e) -> return (Left (True, firstLine (show e)))
        Left why -> return (Left (False, whyNot why))
        Right (Left err) -> return (Left (False, err))
        Right (Right e) -> firstOf points (\(x, a) -> askWhy (prob p e x) >>= \r -> return $ case r of
          Right (VProbDim q d) -> maybe (Right Nothing) (Right . Just . (("p(" ++ brief (show x) ++ "): ") ++)) (sameMeasure configTolerance a (q, d))
          Right v -> Right (Just ("not a probability result: " ++ show v))
          Left (CrashedQuery why) -> Left (True, why)
          Left (RefusedQuery why) -> Left (False, why))
    firstOf [] _ = return (Right Nothing)
    firstOf (x : xs) f = f x >>= \r -> case r of { Right Nothing -> firstOf xs f; _ -> return r }
    evaluateFinding name r = do
      let say why = let t = name ++ ": " ++ firstLine why in length t `seq` t
      return $ \(alike, bad, crashed, refused) -> case r of
        Right Nothing -> (alike + 1, bad, crashed, refused)
        Right (Just why) -> let t = say why in t `seq` (alike, t : bad, crashed, refused)
        Left (True, why) -> let t = say why in t `seq` (alike, bad, t : crashed, refused)
        Left (False, _) -> (alike, bad, crashed, refused + 1)

-- | The most copies of one piece of code in the @-O0@ IR ("SPLL.DuplicationCensus"), what
-- it is, and how large that IR is.
data Duplication = Duplication { duCopies :: !Int, duNodes :: !Int, duAllNodes :: !Int, duWhere :: String }

duplicationOf :: SanityOpts -> CheckedIR -> IO (Either NoCompile Duplication)
duplicationOf opts env = capped opts $ evaluate $
  let e = checkedEnv env
      most = [ (dupCount d, dupSize d, fcGroup c ++ "'s " ++ fcVariant c) | c <- censusEnv defaultMinSize e, Just d <- [worstDuplicate c] ]
      (n, size, at) = if null most then (1, 0, "") else maximum most
  in length at `seq` Duplication n size (irEnvNodeCount e) at

-- | The same for a program whose @-O0@ compile no check has made.
duplicationAt0 :: SanityOpts -> Program -> CompilerConfig -> CheckedIR -> IO (Either NoCompile Duplication)
duplicationAt0 opts prog conf env
  | optimizerLevel conf == 0 = duplicationOf opts env
  | otherwise = fst <$> compileNoted opts prog ("-O0", conf { optimizerLevel = 0 }) >>= either (return . Left) (duplicationOf opts)

-- | More copies of one piece of code than this are a warning. In the corpus
-- (@test/duplication-census-pins.txt@) the counts leave a gap from 48, small arithmetic
-- programs, to 105, large scenes and tuples whose compile really suffers.
manyCopies :: Int
manyCopies = 64

duplicationAdvice :: Either NoCompile Duplication -> Int -> [(String, Int)] -> Advice
duplicationAdvice counted optimized sizes = case counted of
  Left why -> Advice False "duplication" ("not counted, " ++ firstLine (whyNot why) ++ "; " ++ size)
  Right d
    | duCopies d <= 1 -> Advice False "duplication" (printf "no piece of code occurs twice; %d IR nodes at -O0, " (duAllNodes d) ++ size)
    | otherwise -> Advice (duCopies d > manyCopies) "duplication"
        (printf "a piece of %d IR nodes occurs %d times in %s; %d IR nodes at -O0, " (duNodes d) (duCopies d) (duWhere d) (duAllNodes d) ++ size)
  where size = intercalate ", " ((show optimized ++ " optimized") : [ printf "%.0f kB of %s" (fromIntegral n / 1000 :: Double) name | (name, n) <- sizes ])

-- | What the end of check 1's time cut short.
cutOf :: DrawCounts -> Cut
cutOf c = case drawPending c of
  Just (Pending Sampling s) -> Cut Whole "the sampler" s
  Just (Pending AskingDensity s) -> Cut Densities "the density of a draw" s
  Just (Pending AskingNearby s) -> Cut Densities "the density near a draw" s
  Nothing -> Cut Whole "the sampler" 0

-- | Check 1's outcome, given how long it had.
samplesOutcome :: Raising -> Double -> SampleCheck -> Outcome
samplesOutcome raising seconds sc
  | RaiseUnsettles <- raising, Just why <- firstRaise c <|> firstDensityRaise c = NotChecked NoValue (raisedAtPicked why)
  | scMatch sc < matchThreshold = Failed [ printf "P(match) is %.2g" (scMatch sc) ]
  | Just late <- outOfTime seconds Densities (drawsMade c) (cutOf c) = late
  | scRounds sc == 0 = NotChecked (if withDensity > 0 then NoEvidence else OutOfTime)
                                  (printf "%d draws with a density in %.0f s are too few for a test point; raise -t" withDensity seconds)
  | isNothing (worstPoint sc) = NotChecked NoEvidence "no test point could be judged"
  | otherwise = Held (printf "P(match) is %.3f" (scMatch sc))
  where c = scCounts sc
        withDensity = drawsMade c - drawsRaised c - drawsCrashed c - drawsNoDensity c - drawsDensityRaised c

-- | Check 6's, on draws that may have been cut short after so many seconds.
samplerOutcome :: Raising -> Double -> DrawCounts -> Outcome
samplerOutcome raising seconds c
  | Just why <- raisedProblem (raising /= RaiseFails) c = Failed [why]
  | RaiseUnsettles <- raising, Just why <- firstRaise c = NotChecked NoValue (raisedAtPicked why)
  | Just late <- outOfTime seconds Whole (drawsMade c) (cutOf c) = late
  | drawsMade c == drawsRaised c = NotChecked NoValue ("every draw raised" ++ maybe "" (", e.g. " ++) (firstRaise c))
  | otherwise = Held (show (drawsMade c) ++ " draws" ++ raised)
  where raised = (if drawsRaised c == 0 then "" else ", " ++ show (drawsRaised c) ++ " of them raised")
              ++ concat [ "; " ++ late | Just (Pending Sampling _) <- [drawPending c], late <- stillRunning seconds (cutOf c) ]

-- | The outcome of check 5's densities, on the draws check 1 made. The last argument is
-- what log space said of the ones that are 0, infinite or NaN, if there are any.
supportOutcome :: Raising -> Double -> DrawCounts -> Maybe Outcome -> Outcome
supportOutcome raising seconds c logged
  | whys@(_ : _) <- maybe id (:) (logSupportProblem (raising /= RaiseFails) c) inLog = Failed whys
  | RaiseUnsettles <- raising, Just why <- firstDensityRaise c = NotChecked NoValue (raisedAtPicked why)
  | Just late <- outOfTime seconds Densities (drawsMade c) (cutOf atDraws) = late
  | drawsMade c == drawsRaised c + drawsCrashed c + drawsDensityRaised c =
      NotChecked NoValue ("no draw has a density: " ++ fromMaybe "every draw raised" (firstDensityRaise c))
  | Just (NotChecked reason why) <- logged = NotChecked reason (outOfRangeText ++ "; " ++ why)
  | otherwise = Held (intercalate "; " ((show (drawsMade c) ++ " draws") : raised
                        ++ [ outOfRangeText ++ ", which linear space cannot hold; " ++ how ++ ", and finite there" | Just (Held how) <- [logged] ]))
  where
    -- Densities elsewhere are check 1's business.
    atDraws = c { drawPending = mfilter ((/= AskingNearby) . pendingPhase) (drawPending c) }
    inLog = case logged of { Just (Failed whys) -> map ((outOfRangeText ++ "; ") ++) whys; _ -> [] }
    raised = [ printf "at %d the density raised, e.g. %s" (drawsDensityRaised c) why | Just why <- [firstDensityRaise c] ]
    outOfRangeText = printf "%d of %d have density 0, infinity or NaN" (drawsOutOfRange c) (drawsMade c)

-- | Check 8: the probabilities of a discrete program's values sum to one, if there are
-- few enough of them. A sum cut short is no evidence, and no reason to call the run
-- incomplete: a program too slow for a small support shows in the other checks.
sumsToOne :: SanityOpts -> Raising -> Seen -> Subject -> IO Outcome
sumsToOne opts raising seen subj = do
  draw <- drawingFrom seen subj
  ref <- newIORef emptyLedger
  ended <- timed opts (querySeconds opts) (\announce -> loop draw announce ref maxSupportDraws (mkStdGen (soSeed opts)))
  ledger <- readIORef ref
  return $ case ended of
    OutOfMemory why -> Failed ["summing the probabilities, " ++ why]
    Finished (Just outcome) -> outcome
    Finished Nothing | ledgerSize ledger == 0 -> NotChecked NoAnswer "every draw raised"
                     | otherwise -> fromMaybe (NotChecked NoEvidence (summary ledger ++ ", and there may be more")) (whole ledger)
    CutShort (Cut _ what s)
      | ledgerSize ledger == 0 -> NotChecked OutOfTime (printf "%s was still running after %.1f s; no value was judged before" what s)
      | otherwise -> case whole ledger of
          Just (Held how) -> Held (how ++ late)
          _ -> NotChecked NoEvidence (summary ledger ++ " when the time ran out, and there may be more" ++ late)
      where late = concatMap ("; " ++) (stillRunning (querySeconds opts) (Cut Whole what s))
  where
    mayFail = raising == RaiseAllowed
    problem | mayFail = massProblem massTolerance False . ledgerMass
            | otherwise = ledgerProblem massTolerance
    -- 'Just' once the question is settled.
    loop :: (StdGen -> IO (Either String IRValue)) -> Announce -> IORef MassLedger -> Int -> StdGen -> IO (Maybe Outcome)
    loop _ _ _ 0 _ = return Nothing
    loop draw announce ref n g = do
      let (g1, g') = split g
      announce Whole "the sampler"
      drawn <- draw g1
      case drawn of
        Left _ -> loop draw announce ref (n - 1) g'
        Right v -> do
          announce Densities "the density"
          answer <- trySync (evaluate (either (\e -> length e `seq` Left e) (\(p, d) -> p `seq` d `seq` Right (p, d)) (subjectDensity subj v)))
          ledger <- readIORef ref
          case addToLedger v (either (Left . firstLine . show) id answer) ledger of
            Left err -> return (Just (NotChecked (if raising == RaiseUnsettles && subjectRaises subj err then NoValue else NoAnswer)
                                                 ("no probability at " ++ brief (show v) ++ ": " ++ firstLine err)))
            Right NotDiscrete -> return (Just (NotChecked DoesNotApply "not a discrete program"))
            Right (LedgerOn ledger')
              | ledgerSize ledger' > maxSupport -> return (Just (NotChecked DoesNotApply ("more than " ++ show maxSupport ++ " values")))
              | Just why <- problem ledger' -> return (Just (Failed [why]))
              | otherwise -> writeIORef ref ledger' >> loop draw announce ref (n - 1) g'
    whole ledger | mayFail || isNothing (massProblem massTolerance True (ledgerMass ledger)) = Just (Held (summary ledger))
                 | otherwise = Nothing
    summary ledger = printf "%d values, summing to %.4f" (ledgerSize ledger) (ledgerMass ledger) :: String

-- | The function that answers a function's point queries: its own name, but for a
-- per-value function ("SPLL.PerValue"), whose own query answers a vector.
pointName :: Program -> String -> String
pointName prog f
  | or [ sigName s == f && not (null (sigEnumerated s)) | s <- signatures prog ] = f ++ perValuePointSuffix
  | otherwise = f

-- | Shorten a value for the report. A tensor argument runs to thousands of
-- characters; the seed brings it back.
brief :: String -> String
brief s = case splitAt 200 s of
  (_, []) -> s
  (start, _) -> start ++ "..."

-- | A compiled program's @main@ at the given arguments: a compile without topK. A
-- per-value @main@ answers its own query with a vector, so the density is its point
-- query ('pointName').
programSubject :: Program -> CheckedIR -> [IRValue] -> Subject
programSubject prog env = subjectWith prog (checkOracle prog) env ("main", pointName prog "main")

-- | The sampler of one compiled function and the density of another, at the same
-- arguments.
subjectWith :: Program -> NeuralOracle -> CheckedIR -> (String, String) -> [IRValue] -> Subject
subjectWith prog oracle env (gen, prob) args = Subject
  { subjectDraw = evalRand (runGenWith oracle env gen args)
  , subjectDensity = \x -> runProbWith oracle env prob args x >>= \r -> case r of
      VProbDim p d -> Right (p, d)
      v -> Left ("not a probability result: " ++ show v)
  , subjectRaises = ownRaise prog
  }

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
-- tree ('thetaTree') are below 1 as well, so that they can serve as a probability.
-- 'Left' for a type with no value to draw, such as a function.
mainArguments :: Program -> StdGen -> Either CompilerError [IRValue]
mainArguments = argumentsOf "main"

-- | The arguments that the user gave, if they fit @main@'s parameters. One that doesn't
-- makes the interpreter crash, or leaves a function where a value was due, and every check
-- would blame the compiler for it.
givenArguments :: Program -> [IRValue] -> Either CompilerError [IRValue]
givenArguments prog as = case rtypedProgram prog of
  -- There is no compile either, and that is reported.
  Left _ -> Right as
  Right typed
    | Just body <- lookup "main" (functions typed), not (fits (parameters (functionType body))) ->
        Left (printf "-p gives %d value%s that do%s not fit main's parameters: main has %s%s" (length as) (if one then "" else "s" :: String) (if one then "es" else "" :: String)
                     (described (parameters (functionType body))) (hints (parameters (functionType body))))
    | otherwise -> Right as
  where
    one = length as == 1
    -- main may return a function that it does not spell as a lambda.
    parameters (ts, r) = ts ++ arrows r
    arrows t = case t of { TArrow a b -> a : arrows b; _ -> [] }
    fits ts = length ts == length as && and (zipWith (hasType (adts prog) (fitsMock prog)) ts as)
    hints ts = concat ([ "; " ++ functionGiven | any (holdsFunction (adts prog)) ts ] ++ [ "; " ++ mockForms | any (holdsSymbol (adts prog)) ts ])
    described [] = "none"
    described ts = intercalate ", " (map prettyRType ts)

functionGiven, mockForms :: String
functionGiven = "a parameter of function type cannot be given with -p"
mockForms = "a Symbol is a mock network: (0, SEED) a random one, (1, (VALUE, SEED)) one that favours VALUE, (2, [P, ...]) one with these outputs, as many as the network has"

-- | Can a network of the program's that takes a @Symbol@ be mocked by this value? Which one
-- a parameter reaches is not known, so one that can is enough. Without such a network, only the
-- form counts.
fitsMock :: Program -> IRValue -> Bool
fitsMock prog v = isMockSymbol v && (null plans || any (`mockableBy` v) plans)
  where plans = [ makePartitionPlan (adts prog) out (resolvePartitionAnnotation (writeLogitsDecls prog) out tag)
                | (_, ty, tag) <- neurals prog, neuralInputType ty == Just TSymbol, Just out <- [neuralValueType ty] ]

-- | Is this a value of the type? Where the type leaves it open, it is. The predicate says
-- it of a @Symbol@.
hasType :: [ADTDecl] -> (IRValue -> Bool) -> RType -> IRValue -> Bool
hasType decls symbol = go
  where
    go t v = case (t, v) of
      (TFloat, _) -> case v of { VFloat _ -> True; _ -> False }
      (TInt, _) -> case v of { VInt _ -> True; _ -> False }
      (TBool, _) -> case v of { VBool _ -> True; _ -> False }
      (TUnit, _) -> case v of { VUnit -> True; _ -> False }
      (Tuple a b, _) -> case v of { VTuple x y -> go a x && go b y; _ -> False }
      (TEither a b, _) -> case v of { VEither (Left x) -> go a x; VEither (Right y) -> go b y; _ -> False }
      (ListOf a, _) -> case v of { VList xs -> all (go a) xs; _ -> False }
      (TTensor sh a, _) -> case v of { VTensor sh' xs -> sh == sh' && all (go a) xs; _ -> False }
      (TThetaTree, _) -> case v of { VThetaTree _ -> True; _ -> False }
      (TADT name, _) -> case v of
        VADT c xs -> or [ length xs == length fs && and (zipWith (go . snd) fs xs)
                        | d <- decls, dataName d == name, (c', fs) <- constructors d, c' == c ]
        _ -> False
      (TSymbol, _) -> symbol v
      (TArrow _ _, _) -> False
      _ -> True

-- | The types of a typed function's parameters, and of its result.
functionType :: Expr -> ([RType], RType)
functionType e = case node e of
  Lambda _ b | TArrow a _ <- rType (getTypeInfo e) -> let (as, r) = functionType b in (a : as, r)
  _ -> ([], rType (getTypeInfo e))

argumentsOf :: String -> Program -> StdGen -> Either CompilerError [IRValue]
argumentsOf f prog g = do
  typed <- rtypedProgram prog
  body <- maybe (Left ("the program has no " ++ f)) Right (lookup f (functions typed))
  gens <- mapM (\t -> maybe (Left (noValue t)) Right (drawOf (3 :: Int) t)) (fst (functionType body))
  return (evalRand (sequence gens) g)
  where
    noValue t = f ++ " has a parameter of type " ++ show t
             ++ ", which no value can be drawn for; " ++ (if holdsFunction (adts prog) t then functionGiven else "pass the parameters with -p")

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
      TThetaTree -> Just (VThetaTree <$> thetaTree prog)
      _ -> Nothing
    float = VFloat <$> getRandomR (0.1, 2)

-- | A theta tree that holds what the program reads. The indices are literals, so every node
-- has parameters up to the largest one read, and subtrees up to the largest of those; the
-- subtrees that no index names are left empty. How deep a program goes shows only when it
-- runs, since it may pass a subtree on to itself. So the tree is as deep as
-- 'maxTreeValues' and 'maxTreeDepth' allow. Two kinds of program outgrow it: one that
-- recurses into subtrees, and one that needs more values than that, as with a very large
-- index and a subtree. Their read past its end is a raise at a picked argument
-- ('SPLL.IR.Value.thetaTreeTooSmall').
thetaTree :: Program -> Rand StdGen ThetaTree
thetaTree prog = node' depth
  where
    thetas = min maxTreeValues (1 + maximum (0 : [ i | ThetaI _ i <- expressions prog ]))
    named = subtreeReads prog
    width = 1 + maximum (-1 : named)
    -- Of a tree so deep, in values and subtrees. No sum here is far above the bound.
    size :: Int -> Int
    size d = (nodesTo d) * thetas + (if d == 0 then 0 else nodesTo (d - 1) * width)
    nodesTo d = sum (take (d + 1) (iterate (* length named) 1))
    depth = if null named then 0 else last (0 : takeWhile ((<= maxTreeValues) . size) [1 .. maxTreeDepth])
    node' :: Int -> Rand StdGen ThetaTree
    node' d = ThetaTree <$> replicateM thetas (getRandomR (0.1, 0.9))
                        <*> (if d == 0 then return [] else mapM (\i -> if i `elem` named then node' (d - 1) else return (ThetaTree [] [])) [0 .. width - 1])

-- | The most parameters and subtrees in a picked theta tree, and the most levels below its
-- root. The bounds keep it quick to pass to a Python module, whose brackets it nests twice a level.
maxTreeValues, maxTreeDepth :: Int
maxTreeValues = 10000
maxTreeDepth = 32

-- | The subtrees that the program names, by index.
subtreeReads :: Program -> [Int]
subtreeReads prog = sort (nub [ i | Subtree _ i <- expressions prog, i >= 0 ])

expressions :: Program -> [ExprF Expr]
expressions prog = concatMap (go . snd) (functions prog)
  where go e = node e : concatMap go (getSubExprs e)

renderSanityReport :: SanityReport -> String
renderSanityReport r = unlines $
  renderSamples r
  ++ [ "=== Other checks ===" ]
  ++ concatMap line [ x | x <- srResults r, rsCheck x /= SamplesMatch ]
  ++ [ "=== Never a failure ===" | not (null (srAdvice r)) ]
  ++ [ (if adWarns a then "  WARNING       " else "  ok            ") ++ adName a ++ ": " ++ adText a | a <- srAdvice r ]
  ++ [ "=== sanity-check: " ++ headline r ++ " ===" ]
  where
    line x = case rsOutcome x of
      Held how -> [ "  ok            " ++ title x ++ " (" ++ how ++ ")" ]
      NotChecked reason why -> [ "  " ++ printf "%-14s" (reasonName reason) ++ title x ++ ": " ++ firstLine why ]
      Failed whys -> ("  FAILED        " ++ title x) : [ "    " ++ l | why <- whys, l <- lines why ]
    title x = maybe "" (const (checkLabel (rsCheck x) ++ ", ")) (checkNumber (rsCheck x)) ++ describeCheck (rsCheck x) ++ partSuffix (rsPart x)

-- | The verdict, with every check that has none and should have.
headline :: SanityReport -> String
headline r = verdict ++ concat [ "; warnings: " ++ intercalate ", " warnings | not (null warnings) ]
  where
    warnings = map adName (filter adWarns (srAdvice r))
    verdict = case sanityStatus r of
      Violated -> "FAILED (" ++ intercalate ", " (map checkLabel (failedChecks r)) ++ ")"
      Incomplete -> "INCOMPLETE (" ++ intercalate "; " (late ++ valueless ++ toolless) ++ ")"
      Passed -> "ok" ++ concat [ "; no verdict: " ++ intercalate ", " open | not (null open) ]
    without reasons = nub [ checkLabel c ++ partSuffix p ++ moreTime c why | Result c p (NotChecked why _) <- srResults r, why `elem` reasons ]
    moreTime c why = if c == SamplesMatch && why == NoEvidence && either (const False) ((== 0) . scRounds) (srSamples r)
                       then " (too few draws, raise -t)" else ""
    open = without [NoAnswer, NoEvidence]
    late = [ "out of time: " ++ intercalate ", " cs | cs <- [without [OutOfTime]], not (null cs) ]
    valueless = take 1 [ "nothing to judge main at: " ++ firstLine why ++ passThem | Result _ _ (NotChecked NoValue why) <- srResults r ]
    toolless = nub [ checkLabel c ++ " not run: " ++ firstLine why | Result c _ (NotChecked NoTool why) <- srResults r ]
    passThem | null (srArgs r) = ""
             | otherwise = "; main was at " ++ argumentsText (srArgs r) ++ ", pass others with -p"

argumentsText :: [IRValue] -> String
argumentsText args = unwords (map (\a -> "(" ++ brief (show a) ++ ")") args)

reasonName :: Reason -> String
reasonName why = case why of
  DoesNotApply -> "n/a"
  NoAnswer -> "refused"
  NoEvidence -> "no evidence"
  OutOfTime -> "out of time"
  NoValue -> "no value"
  NoTool -> "no tool"

partSuffix :: Part -> String
partSuffix p = case p of { Whole -> ""; Densities -> " (densities)"; Cumulative -> " (cumulative)"; Drawn -> " (draws)" }

checkLabel :: Check -> String
checkLabel c = maybe (featureName c) (("check " ++) . show) (checkNumber c) ++ case c of
  PythonAgrees -> " (Python)"
  BatchedAgrees -> " (--batched)"
  _ -> ""

-- | A check's number in the task; the ones that depend on a feature have none.
checkNumber :: Check -> Maybe Int
checkNumber c = lookup c
  [ (SamplesMatch, 1), (SameUnoptimized, 2), (PythonAgrees, 3), (BatchedAgrees, 3), (CompileCaps, 4), (SamplesInSupport, 5), (SamplerNeverRaises, 6), (MarginalAnyIsOne, 7)
  , (SumsToOne, 8), (LogSpaceMatches, 9), (AdmissionHolds, 10), (ContractHolds, 11), (PythonLimits, 12) ]

featureName :: Check -> String
featureName c = case c of
  TopKZeroExact -> "topK at 0"
  TopKNeverInflates -> "topK"
  BranchCountingNeutral -> "branch counting"
  PerValueAgrees -> "per-value queries"
  _ -> show c

describeCheck :: Check -> String
describeCheck c = case c of
  SamplesMatch -> "the samples match the density"
  SameUnoptimized -> "-O0 and the optimized compile agree"
  PythonAgrees -> "the emitted Python answers as the interpreter does"
  BatchedAgrees -> "the emitted --batched Python answers as the interpreter does"
  CompileCaps -> "every compile stays within its time and memory cap"
  SamplesInSupport -> "every sample has a finite, positive density and a cumulative probability"
  SamplerNeverRaises -> "the sampler never raises"
  MarginalAnyIsOne -> "P(ANY) is 1"
  SumsToOne -> "discrete probabilities sum to 1"
  LogSpaceMatches -> "log space and linear space agree"
  AdmissionHolds -> "the compiler neither crashes nor drops a query type it admitted"
  ContractHolds -> "the IR type-checks before and after the optimizer"
  PythonLimits -> "the emitted Python is within CPython's static limits"
  TopKZeroExact -> "topK at threshold 0 is exact"
  TopKNeverInflates -> "topK never raises a probability"
  BranchCountingNeutral -> "branch counting changes no answer"
  PerValueAgrees -> "per-value queries agree with point queries"

renderSamples :: SanityReport -> [String]
renderSamples r = case srSamples r of
  Left why -> [ "=== Samples against the density: NOT RUN ===", "  " ++ why ]
  Right sc -> renderSampleCheck (rsOutcome <$> find ((== SamplesMatch) . rsCheck) (srResults r)) (srSeconds r) (srArgs r) sc

renderSampleCheck :: Maybe Outcome -> Double -> [IRValue] -> SampleCheck -> [String]
renderSampleCheck outcome seconds args sc =
  [ "=== Samples against the density: " ++ verdict ++ " ===" ]
  ++ [ "  main at: " ++ argumentsText args | not (null args) ]
  ++ [ "  no verdict: " ++ firstLine why | Just (NotChecked reason why) <- [outcome], reason /= NoEvidence || scRounds sc == 0 ]
  ++ [ printf "  P(match) = %s, P(mismatch) = %s" (percent (scMatch sc)) (percent (1 - scMatch sc))
     , printf "  %d test points judged by %d fresh draws (%d draws in all, %d rounds)"
         (length [ () | PointResult { prEvidence = Right _ } <- scPoints sc ]) (scRoundDraws sc) made (scRounds sc) ]
  ++ gaps
  ++ worst
  ++ [ printf "  not checked: %s of the draws have a density on a lower-dimensional manifold" (share (drawsOnManifold counts))
     | drawsOnManifold counts > 0 ]
  ++ [ printf "  not checked: %s of the draws have no density that this check reads, e.g. %s" (share (drawsNoDensity counts + drawsDensityRaised counts + drawsOutOfRange counts)) (brief why)
     | Just why <- [firstNoDensity counts <|> firstDensityRaise counts <|> firstOutOfRange counts] ]
  -- The other checks may never meet the value that a density does not end at.
  ++ [ "  " ++ late | isJust (drawPending counts), late <- stillRunning seconds (cutOf counts) ]
  where
    counts = scCounts sc
    made = drawsMade counts
    verdict = case outcome of
      Just (Failed _) -> "FAILED"
      Just (Held _) -> "ok"
      Just (NotChecked reason _) -> reasonName reason
      Nothing -> "not judged"
    -- What P(match) does not speak for, or why there is nothing for it to speak for.
    gaps
      | scRounds sc == 0 = [ "  no test point: no round of draws finished in the time" ]
      | null (scPoints sc) = [ "  no test point: every draw for one raised" ]
      | null (leftOut sc) = []
      | otherwise =
          [ printf "  %d of %d test points left out, and P(match) says nothing about them:"
              (sum (map snd (leftOut sc))) (length (scPoints sc))
          , "    " ++ intercalate "; " [ show n ++ ": " ++ why | (why, n) <- leftOut sc ] ]
    worst = case worstPoint sc of
      Nothing -> []
      Just (p, ev) ->
        [ "  worst point: " ++ show (prValue p)
        , printf "    P(match) = %s, P(mismatch) = %s; sampled %.4g times as often as computed"
            (percent (pointMatch ev)) (percent (1 - pointMatch ev)) (exp (evLogRatio ev)) ]
    share :: Int -> String
    share k = percent (fromIntegral k / fromIntegral (max 1 made))
    percent :: Double -> String
    percent x = printf "%.1f%%" (100 * x)

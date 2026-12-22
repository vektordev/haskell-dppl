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
  ) where

import Control.Exception (AsyncException(..), SomeAsyncException(..), SomeException, evaluate, fromException, throwIO, try)
import Control.Monad (mfilter, replicateM)
import Control.Monad.Random (Rand, evalRand, getRandom, getRandomR)
import Data.IORef (IORef, modifyIORef', newIORef, readIORef, writeIORef)
import Control.Applicative ((<|>))
import Data.List (find, intercalate, nub, sortOn)
import qualified Data.Map.Strict as Map
import Data.Maybe (fromMaybe, isJust, isNothing)
import GHC.Clock (getMonotonicTime)
import System.Mem (performMajorGC)
import System.Random (StdGen, mkStdGen, split)
import System.Timeout (timeout)
import Text.Printf (printf)

import MockNN (programMockOracle)
import SPLL.CompileCap (CapOutcome(..), HeapLimitExceeded, PointCap(..), underCap, withHeapLimit)
import SPLL.CompilerConfig (CompilerConfig(..))
import SPLL.IntermediateRepresentation (IRFunGroup(..), IRValue, lookupIREnv)
import SPLL.IR.Neural (NeuralOracle, NeuralPrimitive(..), lookupNeuralPrimitive, neuralOracle)
import SPLL.IR.PResult (pattern VProbDim, pattern VProbDimBC)
import SPLL.IR.Value (constructVList, shapeNumel)
import SPLL.PartitionPlan
import SPLL.IRTypeCheck (CheckedIR, checkedEnv)
import SPLL.Lang.Lang (getTypeInfo, neuralInputType, neuralValueType)
import SPLL.Lang.Types
import SPLL.Prelude
  ( StageSnapshot, compileStagesChecked, programWarnings, refusedVariantsReport, renderCompileWarning, rtypedProgram
  , runGenWith, runIntegWith, runProbWith, withTopKCutoff )
import SPLL.ReservedNames (perValuePointSuffix)
import SPLL.SanityCheck.Admission
  ( AdmissionOpts(..), AdmissionReport(Checked), admissionReport, admissionVerdicts, irErrorRaise, overPromises, ownRaise
  , renderViolation, unfinished, violations )
import qualified SPLL.SanityCheck.Admission as Admission
import SPLL.SanityCheck.Contract
import SPLL.SanityCheck.Invariants
import SPLL.SanityCheck.SampleDensity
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
    -- ^ The arguments of @main@; 'Skip picks them ('mainArguments').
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
  }

-- | The caps are looser than the test suite's (8 GB allocated, 80 s) because a user's
-- program may be larger than any in the corpus.
defaultSanityOpts :: CompilerConfig -> SanityOpts
defaultSanityOpts conf = SanityOpts conf 10 0 Nothing False (PointCap 300 64000000000) 3000000000 compileStagesChecked

-- | The time limit of every check that asks queries, but for check 1.
querySeconds :: SanityOpts -> Double
querySeconds opts = max 1 (soSeconds opts / 5)

-- | The most samples such a check asks at.
maxQueryPoints :: Int
maxQueryPoints = 1000

-- | The largest support of a discrete program whose probabilities are summed, and the
-- most draws made to find it.
maxSupport, maxSupportDraws :: Int
maxSupport = 1000
maxSupportDraws = 20000

data Check
  = SamplesMatch | SameUnoptimized | CompileCaps | SamplesInSupport | SamplerNeverRaises | MarginalAnyIsOne
  | SumsToOne | LogSpaceMatches | AdmissionHolds | ContractHolds
  | TopKZeroExact | TopKNeverInflates | BranchCountingNeutral | PerValueAgrees | BatchedCompiles
  deriving (Show, Eq, Ord, Enum, Bounded)

-- | What a check judges apart, so that neither part hides behind the other.
data Part = Whole | Densities | Cumulative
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
  | NoEvidence    -- ^ The answers show nothing, like two that are too small to compare.
  | OutOfTime     -- ^ The time ran out before there was a verdict.
  | NoValue
    -- ^ There was nothing to judge at: no argument for @main@, one that the command
    -- picked and @main@ raises at, or, of a program that may raise, no draw with a density.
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
  }

outcomeOf :: Check -> Part -> SanityReport -> Maybe Outcome
outcomeOf c part r = rsOutcome <$> find (\x -> rsCheck x == c && rsPart x == part) (srResults r)

failedChecks :: SanityReport -> [Check]
failedChecks r = nub [ c | Result c _ (Failed _) <- srResults r ]

-- | Check 1 fails when P(match) is below this.
matchThreshold :: Double
matchThreshold = 0.01

data Status
  = Passed      -- ^ No check failed, and none that applies lacked the time or a value to judge at.
  | Violated    -- ^ A check failed.
  | Incomplete  -- ^ Neither.
  deriving (Show, Eq)

statusOf :: [Outcome] -> Status
statusOf os
  | not (null [ () | Failed _ <- os ]) = Violated
  | not (null [ () | NotChecked why _ <- os, why `elem` [OutOfTime, NoValue] ]) = Incomplete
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
  | isNothing (soArgs opts) && either (const True) (not . null) args = RaiseUnsettles
  | otherwise = RaiseFails

-- | How running a check within its time ended.
data Ended a = Finished a | CutShort Cut | OutOfMemory String
  deriving (Show, Eq)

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
  | RaiseUnsettles <- raising, Just why <- tlFirstRaised t = NotChecked NoValue (raisedAtPicked why)
  | Just why <- tlFirst t = Failed [ printf "%d of %d queries, e.g. %s" (tlBad t) (max (tlBad t) (tlCompared t)) why ]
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

raisedAtPicked :: String -> String
raisedAtPicked why = "a raise at the arguments picked for it: " ++ why

-- | Ask at the values the program draws, up to 'maxQueryPoints' of them, for at most
-- 'querySeconds', and conclude for each of these parts. The first list is asked at no
-- value in particular, and is no evidence without the others.
overSamples :: SanityOpts -> Raising -> Subject -> [Part] -> [(Part, IO Finding)] -> (IRValue -> [(Part, IO Finding)]) -> IO [(Part, Outcome)]
overSamples opts raising subj parts first at = do
  ref <- newIORef (Map.fromList [ (p, noQueries) | p <- parts ])
  let count part f = modifyIORef' ref (Map.adjust f part)
      note :: Announce -> Int -> (Part, IO Finding) -> IO ()
      note announce drawn (part, query) = do
        announce part (partQuery part)
        finding <- query
        case finding of
          Compared verdict -> do
            -- Forced, so that the text does not hold on to the answers.
            bad <- forced verdict
            count part (\t -> t { tlCompared = tlCompared t + drawn, tlBad = tlBad t + maybe 0 (const 1) bad, tlFirst = tlFirst t <|> bad })
          Lost -> count part (\t -> t { tlLost = tlLost t + drawn })
          Declined _ | drawn == 0 -> return ()
          Declined why -> forced (Just why) >>= \w -> count part (\t -> t { tlRefused = tlRefused t + 1, tlFirstRefused = tlFirstRefused t <|> w })
          Raises why -> forced (Just why) >>= \w -> count part (\t -> t { tlRaised = tlRaised t + drawn, tlFirstRaised = tlFirstRaised t <|> w })
      loop :: Announce -> Int -> StdGen -> IO ()
      loop _ 0 _ = return ()
      loop announce n g = do
        let (g1, g') = split g
        announce Whole "the sampler"
        drawn <- drawValue subj g1
        either (const (return ())) (mapM_ (note announce 1) . at) drawn
        loop announce (n - 1) g'
  ended <- timed opts seconds (\announce -> mapM_ (note announce 0) first >> loop announce maxQueryPoints (mkStdGen (soSeed opts)))
  tallies <- readIORef ref
  return [ (part, concludeQueries raising seconds part ended t) | (part, t) <- Map.toList tallies ]
  where
    seconds = querySeconds opts
    forced v = evaluate (maybe 0 length v `seq` v)

partQuery :: Part -> String
partQuery p = case p of
  Whole -> "a query"
  Densities -> "the density"
  Cumulative -> "the cumulative probability"

-- | One draw, or what it raised.
drawValue :: Subject -> StdGen -> IO (Either String IRValue)
drawValue subj g = answered <$> trySync (evaluate (let v = subjectDraw subj g in length (show v) `seq` v))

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
    Left e -> Left (maybe (CrashedQuery (firstLine (show e))) RefusedQuery (irErrorRaise (show e)))
    Right (Left err) -> Left (RefusedQuery (firstLine err))
    Right (Right v) -> either (Left . RefusedQuery) Right (answered (Right v)))

-- ---------------------------------------------------------------------------
-- The checks

sanityCheck :: SanityOpts -> Program -> IO SanityReport
sanityCheck opts prog = do
  warned <- capped opts (evaluate (let ws = map renderCompileWarning (programWarnings conf prog) in sum (map length ws) `seq` ws))
  -- The warnings and the typing are parts of the compile: once one ran into the cap, the
  -- rest would only do so again.
  verdicts <- either (return . Left . OverCap) (const (capped opts (admissionVerdicts conf prog))) (capLeft warned)
  (compiled, note) <- case capOf verdicts of
    Just why -> return (Left (OverCap why), CompileNote "the exact compile" (Just why) [])
    Nothing -> compileNoted opts prog ("the exact compile", conf)
  admission <- admissionCheckOf warned verdicts compiled
  let unasked why outcome = (Left why, Result SamplesMatch Whole outcome : [ Result c p (NotChecked NoValue "check 1 could not run") | (c, p) <- plannedQueries opts prog ], [])
  (samples, asked, notes) <- case (compiled, args) of
    (Left why, _) -> return (unasked (whyNot why) (Failed ["there is no compile"]))
    (Right env, _) | Left why <- missing env -> return (unasked why (Failed ["there is no sampler or no density"]))
    (_, Left why) -> return (unasked why (NotChecked NoValue why))
    (Right env, Right as) -> runQueries opts prog conf raising env as
  (batchedChecks, extra) <- case capOf compiled of
    _ | not (batched (soConfig opts)) -> return ([], [])
    Just _ -> return ([Result BatchedCompiles Whole (NotChecked OutOfTime "the exact compile ran into its cap")], [])
    Nothing -> do
      (r, n) <- compileNoted opts prog ("--batched", conf { batched = True })
      return ([Result BatchedCompiles Whole (batchedOutcome r)], [n])
  let allNotes = note : notes ++ extra
  return SanityReport
    { srWarnings = either (const []) id warned
    , srArgs = either (const []) (const (either (const []) id args)) compiled
    , srSamples = samples
    , srResults = sortOn (\r -> (rsCheck r, rsPart r)) $
        [ Result CompileCaps Whole (capsOutcome allNotes), Result ContractHolds Whole (contractOutcome allNotes)
        , Result AdmissionHolds Whole admission ] ++ asked ++ batchedChecks
    }
  where
    conf = sanityConfig (soConfig opts)
    args = maybe (mainArguments prog (mkStdGen (soSeed opts))) Right (soArgs opts)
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
      return ( map renderViolation (violations report ++ overPromises report)
             , noVerdict seconds report
             , admissionSummary report )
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
admissionSummary :: AdmissionReport -> String
admissionSummary report = case report of
  Checked _ cs -> intercalate "; " $
    ("every admitted query type of every function is there, and " ++ show (length [ () | c <- cs, inference c, Admission.ckOutcome c == Admission.Value ]) ++ " queries were answered")
    : [ show (length whys) ++ " refused, e.g. " ++ f ++ ": " ++ firstLine why
      | whys@((f, why) : _) <- [[ (Admission.ckFunction c, why) | c <- cs, inference c, Admission.Refusal why <- [Admission.ckOutcome c] ]] ]
    ++ [ show (length whys) ++ " not asked, e.g. " ++ f ++ ": " ++ firstLine why
       | whys@((f, why) : _) <- [[ (Admission.ckFunction c, why) | c <- cs, Admission.Skipped why <- [Admission.ckOutcome c] ]] ]
  _ -> "no verdicts"
  where inference c = Admission.ckMode c `elem` [Admission.ModeProbability, Admission.ModeIntegrate]

-- | The batched compile must not crash. It may refuse a program.
batchedOutcome :: Either NoCompile a -> Outcome
batchedOutcome r = case r of
  Right _ -> Held "compiles"
  Left why@(Crashed _) -> Failed [whyNot why]
  Left why@(OverCap _) -> NotChecked OutOfTime (whyNot why)
  Left why -> NotChecked NoAnswer (whyNot why)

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
capsOutcome notes = case [ cnConfig n ++ " " ++ why | n@CompileNote { cnCap = Just why } <- notes ] of
  [] -> Held ("compiles: " ++ show (length notes))
  bad -> Failed bad

contractOutcome :: [CompileNote] -> Outcome
contractOutcome notes = case [ cnConfig n ++ ", " ++ stage ++ ": " ++ msg | n <- notes, (stage, Just msg) <- cnContract n ] of
  bad@(_ : _) -> Failed bad
  [] | null checks -> NotChecked NoAnswer "the program was not compiled"
     | otherwise -> Held (show (length checks) ++ " environments")
  where checks = concatMap cnContract notes

-- | Check 1, and every check that reads the program's answers ('plannedQueries').
runQueries :: SanityOpts -> Program -> CompilerConfig -> Raising -> CheckedIR -> [IRValue]
           -> IO (Either String SampleCheck, [Result], [CompileNote])
runQueries opts prog conf raising env args = do
  sampled <- try (withHeapLimit (soHeapBytes opts) (checkFor (soSeconds opts) subj (soSeed opts)))
             >>= either (\e -> maybe (throwIO e) (return . Left . ("while sampling, " ++)) (outgrew e)) (return . Right)
  (sampler, samplerTime) <- case scCounts <$> sampled of
    -- A slow density says nothing of the sampler, which is then asked alone.
    Right c | Just (Pending AskingDensity _) <- drawPending c, drawsMade c == 0 || isJust (outOfTime (soSeconds opts) Densities (drawsMade c) (cutOf c)) -> do
      alone <- surveyDraws (querySeconds opts) subj { subjectDensity = const (Right (1, 0)) } (soSeed opts) maxQueryPoints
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
      mass <- sumsToOne opts raising subj
      cumulative <- if not hasCdf then return [] else overSamples opts raising subj [Cumulative] [] (\x -> [(Cumulative, cumulativeAt x)])
      (unoptimized, note0) <- against ("-O" ++ show otherLevel, conf { optimizerLevel = otherLevel })
                                      [(SameUnoptimized, \e -> compareWith e (evidently id (sameAnswer configTolerance)))]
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
        _ -> Held (show n ++ " looked up in log space")

    inLogSpace e x = do
      linear <- ask (prob env x)
      logged <- ask (prob e x)
      return $ case (linear, logged) of
        (_, Left err) | excused err -> Nothing
                      | otherwise -> Just (at ("no answer in log space: " ++ err))
        (Right (VProbDim p _), Right (VProbDim q d))
          | linearLoses p q -> Nothing
          | isNaN q || isInfinite q -> Just (at (printf "%s, and its log is %s" (show p) (show q)))
          | otherwise -> Just (at (printf "%s, but its log is %s (dim %d), which linear space can hold; --logSpace answers it" (show p) (show q) d))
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

    compareWith env' judge = overSamples opts raising subj parts [ onBoth Densities VAny | not (pruneAnyChecks conf) ]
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

    -- A helper's arguments are made up, and nobody can pass better ones: where it has no
    -- verdict on their account, that is not for the user to settle.
    perValueCheck (f, path)
      | f == "main" = checkAt raising args
      | otherwise = case argumentsOf f prog (mkStdGen (soSeed opts)) of
          Left why -> return (NotChecked NoAnswer why)
          Right [] -> checkAt (if raising == RaiseAllowed then RaiseAllowed else RaiseFails) []
          Right as -> (\o -> case o of { NotChecked _ why -> NotChecked NoAnswer why; _ -> o }) <$> checkAt RaiseUnsettles as
      where
        checkAt rule as
          | isNothing (probFun (lookupIREnv f (checkedEnv env))) =
              return (NotChecked NoAnswer (firstLine (either id (const "") (runProbWith oracle env f as VAny))))
          | otherwise = named <$> overSamples opts rule (subjectWith prog oracle env (f, pointName prog f) as) [Whole]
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
  | scRounds sc == 0 = NotChecked OutOfTime (printf "%d draws in %.0f s are too few for a single test point" (drawsMade c) seconds)
  | isNothing (worstPoint sc) = NotChecked NoEvidence "no test point could be judged"
  | otherwise = Held (printf "P(match) is %.3f" (scMatch sc))
  where c = scCounts sc

-- | Check 6's, on draws that may have been cut short after so many seconds.
samplerOutcome :: Raising -> Double -> DrawCounts -> Outcome
samplerOutcome raising seconds c
  | Just why <- raisedProblem (raising /= RaiseFails) c = Failed [why]
  | RaiseUnsettles <- raising, Just why <- firstRaise c = NotChecked NoValue (raisedAtPicked why)
  | Just late <- outOfTime seconds Whole (drawsMade c) (cutOf c) = late
  | drawsMade c == drawsRaised c = NotChecked NoValue ("every draw raised" ++ maybe "" (", e.g. " ++) (firstRaise c))
  | otherwise = Held (show (drawsMade c) ++ " draws" ++ raised)
  where raised = if drawsRaised c == 0 then "" else ", " ++ show (drawsRaised c) ++ " of them raised"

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
-- few enough of them.
sumsToOne :: SanityOpts -> Raising -> Subject -> IO Outcome
sumsToOne opts raising subj = do
  ref <- newIORef emptyLedger
  ended <- timed opts (querySeconds opts) (\announce -> loop announce ref maxSupportDraws (mkStdGen (soSeed opts)))
  ledger <- readIORef ref
  return $ case ended of
    OutOfMemory why -> Failed ["summing the probabilities, " ++ why]
    Finished (Just outcome) -> outcome
    Finished Nothing | ledgerSize ledger == 0 -> NotChecked NoAnswer "every draw raised"
                     | otherwise -> fromMaybe (NotChecked NoEvidence (summary ledger ++ ", and there may be more")) (whole ledger)
    CutShort (Cut _ what s)
      | ledgerSize ledger == 0 -> NotChecked OutOfTime (printf "%s was still running after %.1f s; no value was judged before" what s)
      | otherwise -> fromMaybe (NotChecked OutOfTime (summary ledger ++ " when the time ran out, and there may be more")) (whole ledger)
  where
    mayFail = raising == RaiseAllowed
    problem | mayFail = massProblem massTolerance False . ledgerMass
            | otherwise = ledgerProblem massTolerance
    -- 'Just' once the question is settled.
    loop :: Announce -> IORef MassLedger -> Int -> StdGen -> IO (Maybe Outcome)
    loop _ _ 0 _ = return Nothing
    loop announce ref n g = do
      let (g1, g') = split g
      announce Whole "the sampler"
      drawn <- drawValue subj g1
      case drawn of
        Left _ -> loop announce ref (n - 1) g'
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
              | otherwise -> writeIORef ref ledger' >> loop announce ref (n - 1) g'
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
-- tree are below 1 as well, so that they can serve as a probability. 'Left' for a
-- type with no value to draw, such as a function.
mainArguments :: Program -> StdGen -> Either CompilerError [IRValue]
mainArguments = argumentsOf "main"

argumentsOf :: String -> Program -> StdGen -> Either CompilerError [IRValue]
argumentsOf f prog g = do
  typed <- rtypedProgram prog
  body <- maybe (Left ("the program has no " ++ f)) Right (lookup f (functions typed))
  gens <- mapM (\t -> maybe (Left (noValue t)) Right (drawOf (3 :: Int) t)) (paramTypes body)
  return (evalRand (sequence gens) g)
  where
    noValue t = f ++ " has a parameter of type " ++ show t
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
renderSanityReport r = unlines $
  renderSamples r
  ++ [ "=== Other checks ===" ]
  ++ concatMap line [ x | x <- srResults r, rsCheck x /= SamplesMatch ]
  ++ [ "=== sanity-check: " ++ headline r ++ " ===" ]
  where
    line x = case rsOutcome x of
      Held how -> [ "  ok            " ++ title x ++ " (" ++ how ++ ")" ]
      NotChecked reason why -> [ "  " ++ printf "%-14s" (reasonName reason) ++ title x ++ ": " ++ firstLine why ]
      Failed whys -> ("  FAILED        " ++ title x) : [ "    " ++ l | why <- whys, l <- lines why ]
    title x = maybe "" (const (checkLabel (rsCheck x) ++ ", ")) (checkNumber (rsCheck x)) ++ describeCheck (rsCheck x) ++ partSuffix (rsPart x)

-- | The verdict, with every check that has none and should have.
headline :: SanityReport -> String
headline r = case sanityStatus r of
  Violated -> "FAILED (" ++ intercalate ", " (map checkLabel (failedChecks r)) ++ ")"
  Incomplete -> "INCOMPLETE (" ++ intercalate "; " (late ++ valueless) ++ ")"
  Passed -> "ok" ++ concat [ "; no verdict: " ++ intercalate ", " open | not (null open) ]
  where
    without reasons = nub [ checkLabel c ++ partSuffix p | Result c p (NotChecked why _) <- srResults r, why `elem` reasons ]
    open = without [NoAnswer, NoEvidence]
    late = [ "out of time: " ++ intercalate ", " cs | cs <- [without [OutOfTime]], not (null cs) ]
    valueless = take 1 [ "nothing to judge main at: " ++ firstLine why ++ passThem | Result _ _ (NotChecked NoValue why) <- srResults r ]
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

partSuffix :: Part -> String
partSuffix p = case p of { Whole -> ""; Densities -> " (densities)"; Cumulative -> " (cumulative)" }

checkLabel :: Check -> String
checkLabel c = maybe (featureName c) (("check " ++) . show) (checkNumber c)

-- | A check's number in the task; the ones that depend on a feature have none.
checkNumber :: Check -> Maybe Int
checkNumber c = lookup c
  [ (SamplesMatch, 1), (SameUnoptimized, 2), (CompileCaps, 4), (SamplesInSupport, 5), (SamplerNeverRaises, 6), (MarginalAnyIsOne, 7)
  , (SumsToOne, 8), (LogSpaceMatches, 9), (AdmissionHolds, 10), (ContractHolds, 11) ]

featureName :: Check -> String
featureName c = case c of
  TopKZeroExact -> "topK at 0"
  TopKNeverInflates -> "topK"
  BranchCountingNeutral -> "branch counting"
  PerValueAgrees -> "per-value queries"
  BatchedCompiles -> "--batched"
  _ -> show c

describeCheck :: Check -> String
describeCheck c = case c of
  SamplesMatch -> "the samples match the density"
  SameUnoptimized -> "-O0 and the optimized compile agree"
  CompileCaps -> "every compile stays within its time and memory cap"
  SamplesInSupport -> "every sample has a finite, positive density and a cumulative probability"
  SamplerNeverRaises -> "the sampler never raises"
  MarginalAnyIsOne -> "P(ANY) is 1"
  SumsToOne -> "discrete probabilities sum to 1"
  LogSpaceMatches -> "log space and linear space agree"
  AdmissionHolds -> "the compiler neither crashes nor drops a query type it admitted"
  ContractHolds -> "the IR type-checks before and after the optimizer"
  TopKZeroExact -> "topK at threshold 0 is exact"
  TopKNeverInflates -> "topK never raises a probability"
  BranchCountingNeutral -> "branch counting changes no answer"
  PerValueAgrees -> "per-value queries agree with point queries"
  BatchedCompiles -> "the batched compile does not crash"

renderSamples :: SanityReport -> [String]
renderSamples r = case srSamples r of
  Left why -> [ "=== Samples against the density: NOT RUN ===", "  " ++ why ]
  Right sc -> renderSampleCheck (rsOutcome <$> find ((== SamplesMatch) . rsCheck) (srResults r)) (srArgs r) sc

renderSampleCheck :: Maybe Outcome -> [IRValue] -> SampleCheck -> [String]
renderSampleCheck outcome args sc =
  [ "=== Samples against the density: " ++ verdict ++ " ===" ]
  ++ [ "  main at: " ++ argumentsText args | not (null args) ]
  ++ [ "  no verdict: " ++ firstLine why | Just (NotChecked reason why) <- [outcome], reason /= NoEvidence ]
  ++ [ printf "  P(match) = %s, P(mismatch) = %s" (percent (scMatch sc)) (percent (1 - scMatch sc))
     , printf "  %d test points judged by %d fresh draws (%d draws in all, %d rounds)"
         (length [ () | PointResult { prEvidence = Right _ } <- scPoints sc ]) (scRoundDraws sc) made (scRounds sc) ]
  ++ gaps
  ++ worst
  ++ [ printf "  not checked: %s of the draws have a density on a lower-dimensional manifold" (share (drawsOnManifold counts))
     | drawsOnManifold counts > 0 ]
  ++ [ printf "  not checked: %s of the draws have no density that this check reads, e.g. %s" (share (drawsNoDensity counts + drawsDensityRaised counts + drawsOutOfRange counts)) (brief why)
     | Just why <- [firstNoDensity counts <|> firstDensityRaise counts <|> firstOutOfRange counts] ]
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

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
-- == Memory
--
-- No check keeps its samples or a result per sample, only a count and the first
-- failure ('Tally', 'MassLedger'), so a longer run costs time and not memory. Beside
-- the exact compile at most one other is held at a time.
module SPLL.SanityCheck
  ( SanityOpts(..)
  , defaultSanityOpts
  , SanityReport(..)
  , Check(..)
  , Outcome(..)
  , outcomeOf
  , failedChecks
  , sanityCheck
  , sanityFailed
  , renderSanityReport
  , matchThreshold
  , programSubject
  , pointSubject
  , subjectWith
  , validLogits
  , mainArguments
  ) where

import Control.Exception (AsyncException(..), SomeAsyncException(..), SomeException, evaluate, fromException, throwIO, try)
import Control.Monad (replicateM)
import Control.Monad.Random (Rand, evalRand, getRandom, getRandomR)
import Data.IORef (IORef, modifyIORef', newIORef, readIORef, writeIORef)
import Data.List (find, intercalate)
import Data.Maybe (isJust, isNothing)
import System.Mem (performMajorGC)
import System.Random (StdGen, mkStdGen, split)
import System.Timeout (timeout)
import Text.Printf (printf)

import MockNN (programMockOracle)
import SPLL.CompileCap (CapOutcome(..), HeapLimitExceeded, PointCap(..), underCap, withHeapLimit)
import SPLL.CompilerConfig (CompilerConfig(..))
import SPLL.IntermediateRepresentation (IRFunGroup(..), IRValue, lookupIREnv)
import SPLL.IR.Neural (NeuralOracle, NeuralPrimitive(..), lookupNeuralPrimitive, neuralOracle)
import SPLL.IR.PResult (pattern VProbDim)
import SPLL.IR.Value (constructVList, shapeNumel)
import SPLL.PartitionPlan
import SPLL.IRTypeCheck (CheckedIR, checkedEnv)
import SPLL.Lang.Lang (getTypeInfo, neuralInputType, neuralValueType)
import SPLL.Lang.Types
import SPLL.Prelude
  ( compileStagesChecked, programWarnings, refusedVariantsReport, renderCompileWarning, rtypedProgram
  , runGenWith, runIntegWith, runProbWith, withTopKCutoff )
import SPLL.ReservedNames (perValuePointSuffix)
import SPLL.SanityCheck.Admission (admissionReport, admissionVerdicts, overPromises, renderViolation, violations)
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
    -- ^ The arguments of @main@; 'Nothing' picks them ('mainArguments').
  , soMayFail :: Bool
    -- ^ The program may fail by design (the corpus's @no-normalization@): a raising
    -- draw is no failure, and a discrete program may sum to less than one.
  , soCompileCap :: PointCap
    -- ^ For each compile.
  , soHeapBytes :: Integer
    -- ^ The most memory any part may hold ('withHeapLimit').
  }

-- | The caps are looser than the test suite's (8 GB allocated, 80 s) because a user's
-- program may be larger than any in the corpus.
defaultSanityOpts :: CompilerConfig -> SanityOpts
defaultSanityOpts conf = SanityOpts conf 10 0 Nothing False (PointCap 300 64000000000) 3000000000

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

-- | The checks besides check 1.
data Check
  = SameUnoptimized | CompileCaps | SamplesInSupport | SamplerNeverRaises | MarginalAnyIsOne
  | SumsToOne | LogSpaceMatches | AdmissionHolds | ContractHolds
  | TopKZeroExact | TopKNeverInflates | BranchCountingNeutral | PerValueAgrees
  deriving (Show, Eq, Ord, Enum, Bounded)

data Outcome
  = Held String       -- ^ and on what evidence
  | Failed [String]
  | NotChecked String -- ^ and why. No failure.
  deriving (Show, Eq)

data SanityReport = SanityReport
  { srWarnings :: [String]
    -- ^ The compile-time warnings ('programWarnings').
  , srArgs :: [IRValue]
    -- ^ The arguments @main@ was checked at.
  , srSamples :: Either String SampleCheck
    -- ^ Check 1, samples against the density; 'Left' if it could not be made, which
    -- counts as a failure.
  , srChecks :: [(Check, Outcome)]
  }

outcomeOf :: Check -> SanityReport -> Maybe Outcome
outcomeOf c = lookup c . srChecks

failedChecks :: SanityReport -> [Check]
failedChecks r = [ c | (c, Failed _) <- srChecks r ]

-- | Check 1 fails when P(match) is below this.
matchThreshold :: Double
matchThreshold = 0.01

samplesFailed :: SanityReport -> Bool
samplesFailed = either (const True) ((< matchThreshold) . scMatch) . srSamples

sanityFailed :: SanityReport -> Bool
sanityFailed r = samplesFailed r || not (null (failedChecks r))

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
    let stages = compileStagesChecked conf prog
        contract = contractChecks prog (fmap (fmap checkedEnv) stages)
        forcedEnv = either length (length . show . checkedEnv) (snd stages)
    in sum [ maybe 0 length m | (_, m) <- contract ] `seq` forcedEnv `seq` (contract, snd stages)
  return $ case r of
    Left why -> (Left why, CompileNote name (case why of { OverCap c -> Just c; _ -> Nothing })
                                            [ ("in a pass", Just m) | Crashed e <- [why], Just m <- [passViolation (show e)] ])
    Right (contract, compiled) -> (either (Left . Refused) Right compiled, CompileNote name Nothing contract)

-- | Run the queries of a check within a time and the heap limit. 'Left' if the memory
-- ran out; 'Right' 'Nothing' if the time did.
within :: SanityOpts -> Double -> IO a -> IO (Either String (Maybe a))
within opts seconds act = do
  r <- try (withHeapLimit (soHeapBytes opts) (timeout (max 1 (ceiling (seconds * 1e6))) act))
  case r of
    Right x -> return (Right x)
    Left e | Just why <- outgrew e -> performMajorGC >> return (Left why)
           | otherwise -> throwIO e

-- | How a check that asks at many points stands.
data Tally = Tally { tlAsked :: !Int, tlBad :: !Int, tlFirst :: !(Maybe String) }

-- | What one query showed. 'Nothing': there was nothing to compare.
type Finding = Maybe Verdict

-- | Ask at the values the program draws, up to 'maxQueryPoints' of them, for at most
-- 'querySeconds'. The first list is asked at no value in particular.
overSamples :: SanityOpts -> Subject -> [IO Finding] -> (IRValue -> [IO Finding]) -> IO Outcome
overSamples opts subj first at = do
  ref <- newIORef (Tally 0 0 Nothing)
  let note finding = finding >>= \f -> case f of
        Nothing -> return ()
        Just verdict -> do
          -- Forced, so that the text does not hold on to the answers.
          bad <- evaluate (maybe 0 length verdict `seq` verdict)
          modifyIORef' ref (\t -> Tally (tlAsked t + 1) (tlBad t + maybe 0 (const 1) bad) (maybe bad Just (tlFirst t)))
      loop :: Int -> StdGen -> IO ()
      loop 0 _ = return ()
      loop n g = do
        let (g1, g') = split g
        drawn <- drawValue subj g1
        either (const (return ())) (mapM_ note . at) drawn
        loop (n - 1) g'
  ran <- within opts (querySeconds opts) (mapM_ note first >> loop maxQueryPoints (mkStdGen (soSeed opts)))
  Tally asked bad example <- readIORef ref
  return $ case (ran, example) of
    (_, Just why) -> Failed [ printf "%d of %d queries, e.g. %s" bad asked why ]
    (Left why, _) -> Failed [ "answering the queries, " ++ why ]
    _ | asked == 0 -> NotChecked (printf "no query was answered in %.0f s" (querySeconds opts))
      | otherwise -> Held (show asked ++ " queries")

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
ask q = do
  r <- trySync (evaluate (either (\e -> length e `seq` q) (\v -> length (show v) `seq` q) q))
  return (case r of
    Left e -> Left (firstLine (show e))
    Right (Left err) -> Left (firstLine err)
    Right (Right v) -> answered (Right v))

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
  let argsOf env = missing env >> maybe (mainArguments prog (mkStdGen (soSeed opts))) Right (soArgs opts)
      ready = either (Left . whyNot) (\env -> (,) env <$> argsOf env) compiled
  admission <- admissionCheckOf warned verdicts compiled
  (samples, asked, notes) <- case ready of
    Left why -> return (Left why, [ (c, NotChecked "check 1 could not run") | c <- queryChecks ], [])
    Right (env, args) -> runQueries opts prog conf env args
  extra <- mapM (fmap snd . compileNoted opts prog) [ ("--batched", conf { batched = True }) | batched (soConfig opts), isNothing (capOf compiled) ]
  let allNotes = note : notes ++ extra
  return SanityReport
    { srWarnings = either (const []) id warned
    , srArgs = either (const []) snd ready
    , srSamples = samples
    , srChecks = [ (c, o) | c <- [minBound .. maxBound]
                          , Just o <- [ lookup c ([ (CompileCaps, capsOutcome allNotes), (ContractHolds, contractOutcome allNotes)
                                                  , (AdmissionHolds, admission) ] ++ asked) ] ]
    }
  where
    conf = sanityConfig (soConfig opts)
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
        _ -> return []
      let crashes = [ "computing the compile-time warnings crashes: " ++ firstLine (show e) | Left (Crashed e) <- [warned] ]
                 ++ [ "typing crashes: " ++ why | Right (Left why) <- [verdicts], isNothing (rejected compiled) ]
                 ++ [ whyNot why | null report, Left why@(Crashed _) <- [compiled] ]
      return $ case (crashes ++ report, compiled) of
        (bad@(_ : _), _) -> Failed bad
        ([], Left (OverCap _)) -> NotChecked "the program was not compiled"
        ([], Left (Refused _)) -> Held "a clean refusal"
        ([], Left (Crashed _)) -> Failed ["the compiler crashed"]
        ([], Right _) -> Held "every admitted query type of every function is there and answers"
    rejected compiled = case compiled of { Left (Refused err) -> Just err; _ -> Nothing }
    judge tp compiled = do
      let args = maybe (either (const []) (: []) (mainArguments prog (mkStdGen (soSeed opts)))) (: []) (soArgs opts)
          limit act = either (const Nothing) id <$> within opts (querySeconds opts / 5) act
      report <- admissionReport limit conf prog args tp compiled
      return (map renderViolation (violations report ++ overPromises report))

-- | The checks that ask queries of the exact compile.
queryChecks :: [Check]
queryChecks = [ SameUnoptimized, SamplesInSupport, SamplerNeverRaises, MarginalAnyIsOne, SumsToOne, LogSpaceMatches ]

capsOutcome :: [CompileNote] -> Outcome
capsOutcome notes = case [ cnConfig n ++ " " ++ why | n@CompileNote { cnCap = Just why } <- notes ] of
  [] -> Held ("compiles: " ++ show (length notes))
  bad -> Failed bad

contractOutcome :: [CompileNote] -> Outcome
contractOutcome notes = case [ cnConfig n ++ ", " ++ stage ++ ": " ++ msg | n <- notes, (stage, Just msg) <- cnContract n ] of
  bad@(_ : _) -> Failed bad
  [] | null checks -> NotChecked "the program was not compiled"
     | otherwise -> Held (show (length checks) ++ " environments")
  where checks = concatMap cnContract notes

-- | Check 1, and every check that reads the program's answers.
runQueries :: SanityOpts -> Program -> CompilerConfig -> CheckedIR -> [IRValue]
           -> IO (Either String SampleCheck, [(Check, Outcome)], [CompileNote])
runQueries opts prog conf env args = do
  sampled <- try (withHeapLimit (soHeapBytes opts) (checkFor (soSeconds opts) (programSubject prog env args) (soSeed opts)))
             >>= either (\e -> maybe (throwIO e) (return . Left . ("while sampling, " ++)) (outgrew e)) (return . Right)
  marginal <- if pruneAnyChecks conf then return (NotChecked "--pruneAnyChecks drops ANY queries") else do
    r <- within opts (querySeconds opts) (ask (prob env VAny))
    return $ case r of
      Left why -> Failed ["answering P(ANY), " ++ why]
      Right Nothing -> NotChecked "P(ANY) took too long"
      Right (Just (Left err)) -> Failed ["P(ANY): " ++ err]
      Right (Just (Right v)) -> maybe (Held "1 query") (Failed . (: [])) (anyIsOne v)
  mass <- sumsToOne opts subj
  (unoptimized, note0) <- against ("-O" ++ show otherLevel, conf { optimizerLevel = otherLevel })
                                  [(SameUnoptimized, id, sameAnswer configTolerance)]
  (logged, noteLog) <- against ("--logSpace", conf { logSpace = True })
                               [(LogSpaceMatches, id, withExact (logMatchesLinear configTolerance))]
  (pruned, noteTopK) <- maybe (return ([], [])) (\t ->
      against ("--topKCutoff " ++ show t, conf { topKThreshold = Just t })
              [ (TopKZeroExact, withTopKCutoff 0, sameAnswer configTolerance)
              , (TopKNeverInflates, withTopKCutoff t, neverInflates) ]) (topKThreshold (soConfig opts))
  (counted, noteCount) <- if not (countBranches (soConfig opts)) then return ([], []) else
      against ("--countBranches", conf { countBranches = True })
              [(BranchCountingNeutral, id, withExact (countingChangesNothing configTolerance))]
  perValue <- if null marked then return [] else (\os -> [(PerValueAgrees, mergeOutcomes os)]) <$> mapM perValueCheck marked
  -- Check 1 has already placed every draw it made, by the same density unless @main@ is
  -- a per-value function.
  counts <- if point == "main" then return (scCounts <$> sampled) else
    either (Left . ("while sampling, " ++)) (maybe (Left "no draws") Right) <$>
      within opts (2 * querySeconds opts) (surveyDraws (querySeconds opts) subj (soSeed opts) maxSupportDraws)
  let
      fromDraws verdict = case counts of
        Left why -> NotChecked why
        Right c | drawsMade c == 0 -> NotChecked "not a single draw finished in time"
                | otherwise -> maybe (Held (show (drawsMade c) ++ " draws")) (Failed . (: [])) (verdict c)
  return ( sampled
         , [ (SamplesInSupport, fromDraws supportProblem), (SamplerNeverRaises, fromDraws (raisedProblem (soMayFail opts)))
           , (MarginalAnyIsOne, marginal), (SumsToOne, mass) ] ++ unoptimized ++ logged ++ pruned ++ counted ++ perValue
         , concat [note0, noteLog, noteTopK, noteCount] )
  where
    oracle = checkOracle prog
    subj = pointSubject prog env args
    point = pointName prog "main"
    prob e = runProbWith oracle e point args
    cdf e = runIntegWith oracle e point args
    otherLevel = if optimizerLevel conf == 0 then 2 else 0
    marked = [ (sigName s, path) | s <- signatures prog, [path] <- [sigEnumerated s] ]

    withExact j exact other = case exact of
      VProbDim p d -> j (p, d) other
      v -> Just ("not a probability result: " ++ show v)

    -- Another compile of the program, held against the exact one: probabilities,
    -- cumulative ones, and P(ANY).
    against config@(name, _) checks = do
      (other, note) <- compileNoted opts prog config
      outcomes <- case other of
        Left why@(OverCap _) -> return [ (c, NotChecked ("its compile " ++ whyNot why)) | (c, _, _) <- checks ]
        Left why -> return [ (c, Failed ["the exact compile succeeds, but at " ++ name ++ ": " ++ whyNot why]) | (c, _, _) <- checks ]
        Right env' -> mapM (\(c, adjust, judge) -> (,) c <$> compareWith (adjust env') judge) checks
      return (outcomes, [note])

    compareWith env' judge = overSamples opts subj [ onBoth "p" prob VAny | not (pruneAnyChecks conf) ]
                                                   (\x -> onBoth "p" prob x : [ onBoth "cdf" cdf x | hasCdf ])
      where
        hasCdf = isJust (integFun (lookupIREnv point (checkedEnv env)))
        onBoth what query x = do
          exact <- ask (query env x)
          other <- ask (query env' x)
          let at m = what ++ "(" ++ brief (show x) ++ "): " ++ m
          return $ case (exact, other) of
            (Left _, Left _) -> Nothing
            (Right _, Left err) -> Just (Just (at ("only the exact compile answers: " ++ err)))
            (Left err, Right _) -> Just (Just (at ("the exact compile does not answer: " ++ err)))
            -- Check 5 has the last word on a probability that is no number.
            (Right (VProbDim p _), _) | isNaN p -> Nothing
            (Right a, Right b) -> Just (at <$> judge a b)

    perValueCheck (f, path) = case maybeArgs of
      Left why -> return (NotChecked (f ++ ": " ++ why))
      Right as
        | isNothing (probFun (lookupIREnv f (checkedEnv env))) ->
            return (NotChecked (firstLine (either id (const "") (runProbWith oracle env f as VAny))))
        | otherwise -> overSamples opts (subjectWith oracle env (f, pointName prog f) as) [perValueAt as VAny] (\x -> [perValueAt as x])
      where
        maybeArgs | f == "main" = Right args
                  | otherwise = argumentsOf f prog (mkStdGen (soSeed opts))
        perValueAt as x = do
          r <- ask (runProbWith oracle env f as x)
          problems <- trySync (evaluate (let ps = either (: []) (perValueProblems configTolerance configTolerance (runProbWith oracle env (pointName prog f) as) path x)
                                                               (r >>= decodePerValue)
                                         in length (concat ps) `seq` ps))
          return $ Just $ case problems of
            Left e -> Just (f ++ " at " ++ brief (show x) ++ ": " ++ firstLine (show e))
            Right [] -> Nothing
            Right (m : _) -> Just (f ++ " at " ++ brief (show x) ++ ": " ++ m)

mergeOutcomes :: [Outcome] -> Outcome
mergeOutcomes os
  | not (null bad) = Failed bad
  | not (null held) = Held (intercalate ", " held)
  | otherwise = NotChecked (intercalate "; " [ w | NotChecked w <- os ])
  where bad = concat [ ws | Failed ws <- os ]
        held = [ h | Held h <- os ]

-- | Check 8: the probabilities of a discrete program's values sum to one, if there are
-- few enough of them.
sumsToOne :: SanityOpts -> Subject -> IO Outcome
sumsToOne opts subj = do
  ref <- newIORef emptyLedger
  ran <- within opts (querySeconds opts) (loop ref maxSupportDraws (mkStdGen (soSeed opts)))
  ledger <- readIORef ref
  return $ case ran of
    Left why -> Failed ["summing the probabilities, " ++ why]
    Right (Just (Just outcome)) -> outcome
    Right _ -> atEnd ledger
  where
    problem | soMayFail opts = massProblem massTolerance False . ledgerMass
            | otherwise = ledgerProblem massTolerance
    -- 'Just' once the question is settled.
    loop :: IORef MassLedger -> Int -> StdGen -> IO (Maybe Outcome)
    loop _ 0 _ = return Nothing
    loop ref n g = do
      let (g1, g') = split g
      drawn <- drawValue subj g1
      case drawn of
        Left _ -> loop ref (n - 1) g'
        Right v -> do
          answer <- trySync (evaluate (either (\e -> length e `seq` Left e) (\(p, d) -> p `seq` d `seq` Right (p, d)) (subjectDensity subj v)))
          ledger <- readIORef ref
          case addToLedger v (either (Left . firstLine . show) id answer) ledger of
            Left err -> return (Just (NotChecked ("no probability at " ++ brief (show v) ++ ": " ++ firstLine err)))
            Right NotDiscrete -> return (Just (NotChecked "not a discrete program"))
            Right (LedgerOn ledger')
              | ledgerSize ledger' > maxSupport -> return (Just (NotChecked ("more than " ++ show maxSupport ++ " values")))
              | Just why <- problem ledger' -> return (Just (Failed [why]))
              | otherwise -> writeIORef ref ledger' >> loop ref (n - 1) g'
    atEnd ledger
      | ledgerSize ledger == 0 = NotChecked "no value was drawn in time"
      | soMayFail opts || isNothing (massProblem massTolerance True (ledgerMass ledger)) = Held summary
      | otherwise = NotChecked (summary ++ ", and there may be more")
      where summary = printf "%d values, summing to %.4f" (ledgerSize ledger) (ledgerMass ledger)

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

-- | A compiled program's @main@ at the given arguments: a compile without topK. What
-- check 1 judges. A per-value @main@ answers it with a vector, which is no density
-- (docs-repo task sanity-check-command-check-1-fails-correct-programs); 'pointSubject'
-- is the subject that has one.
programSubject :: Program -> CheckedIR -> [IRValue] -> Subject
programSubject prog env = subjectWith (checkOracle prog) env ("main", "main")

-- | 'programSubject', but for a per-value @main@ the density is its point query
-- ('pointName'). What every other check asks.
pointSubject :: Program -> CheckedIR -> [IRValue] -> Subject
pointSubject prog env = subjectWith (checkOracle prog) env ("main", pointName prog "main")

-- | The sampler of one compiled function and the density of another, at the same
-- arguments.
subjectWith :: NeuralOracle -> CheckedIR -> (String, String) -> [IRValue] -> Subject
subjectWith oracle env (gen, prob) args = Subject
  { subjectDraw = evalRand (runGenWith oracle env gen args)
  , subjectDensity = \x -> runProbWith oracle env prob args x >>= \r -> case r of
      VProbDim p d -> Right (p, d)
      v -> Left ("not a probability result: " ++ show v)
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
  ++ concatMap line (srChecks r)
  ++ [ "=== sanity-check: " ++ (if null failed then "ok" else "FAILED (" ++ intercalate ", " failed ++ ")") ++ " ===" ]
  where
    failed = [ "check 1" | samplesFailed r ] ++ map label (failedChecks r)
    line (c, o) = case o of
      Held how -> [ "  ok           " ++ title c ++ " (" ++ how ++ ")" ]
      NotChecked why -> [ "  not checked  " ++ title c ++ ": " ++ firstLine why ]
      Failed whys -> ("  FAILED       " ++ title c) : [ "    " ++ l | why <- whys, l <- lines why ]
    title c = maybe "" (const (label c ++ ", ")) (checkNumber c) ++ describeCheck c
    label c = maybe (featureName c) (("check " ++) . show) (checkNumber c)

-- | A check's number in the task; the ones that depend on a feature have none.
checkNumber :: Check -> Maybe Int
checkNumber c = lookup c
  [ (SameUnoptimized, 2), (CompileCaps, 4), (SamplesInSupport, 5), (SamplerNeverRaises, 6), (MarginalAnyIsOne, 7)
  , (SumsToOne, 8), (LogSpaceMatches, 9), (AdmissionHolds, 10), (ContractHolds, 11) ]

featureName :: Check -> String
featureName c = case c of
  TopKZeroExact -> "topK at 0"
  TopKNeverInflates -> "topK"
  BranchCountingNeutral -> "branch counting"
  PerValueAgrees -> "per-value queries"
  _ -> show c

describeCheck :: Check -> String
describeCheck c = case c of
  SameUnoptimized -> "-O0 and the optimized compile agree"
  CompileCaps -> "every compile stays within its time and memory cap"
  SamplesInSupport -> "every sample has a finite, positive density"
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

renderSamples :: SanityReport -> [String]
renderSamples r = case srSamples r of
  Left why -> [ "=== Samples against the density: NOT RUN ===", "  " ++ why ]
  Right sc -> renderSampleCheck (samplesFailed r) (srArgs r) sc

renderSampleCheck :: Bool -> [IRValue] -> SampleCheck -> [String]
renderSampleCheck failed args sc =
  [ "=== Samples against the density: " ++ verdict ++ " ===" ]
  ++ [ "  main at: " ++ unwords (map (\a -> "(" ++ brief (show a) ++ ")") args) | not (null args) ]
  ++ [ printf "  P(match) = %s, P(mismatch) = %s" (percent (scMatch sc)) (percent (1 - scMatch sc))
     , printf "  %d test points judged by %d fresh draws (%d draws in all, %d rounds)"
         (length [ () | PointResult { prEvidence = Right _ } <- scPoints sc ]) (scRoundDraws sc) made (scRounds sc) ]
  ++ worst
  ++ [ printf "  not checked: %s of the draws have a density on a lower-dimensional manifold" (share (drawsOnManifold counts))
     | drawsOnManifold counts > 0 ]
  ++ [ printf "  not checked: %s of the draws have no density that this check reads, e.g. %s" (share (drawsNoDensity counts)) (brief why)
     | Just why <- [firstNoDensity counts] ]
  where
    counts = scCounts sc
    made = drawsMade counts
    verdict | failed = "FAILED"
            | null worst = "no evidence"
            | otherwise = "ok"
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

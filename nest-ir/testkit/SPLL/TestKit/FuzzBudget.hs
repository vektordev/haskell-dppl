-- | The fuzz tier's budgets and scale knob, shared by the frontend's
-- @TestFuzz@ and the IR suite's backend agreement property
-- (@nest-ir-test@, @TestIRBackendsAgree@): 'fuzzScale' (@NEST_FUZZ_SCALE@),
-- the per-case and whole-property wall-clock budgets ('withinBudgetScaled'),
-- and the once-per-process torch lookup and notes. Moved out of
-- @test/TestFuzz.hs@ so the IR suite can run its fuzz property under the same
-- rules without importing the frontend (design ir-self-contained-test-suite,
-- umbrella pass). Everything here is process-global; see 'propertyDeadlines'.
module SPLL.TestKit.FuzzBudget
  ( discardVacuous
  , fuzzScaleEnvVar, defaultFuzzSize, defaultPerCaseBudgetMicros, scaleFuzz, maxFuzzScale
  , parseFuzzScale, fuzzScale, fuzzCases, fuzzScaleLabel, perCaseBudgetMicros, fuzzSize
  , defaultPropertyBudgetMicros, propertyBudgetMicros, budgetStep, claimBudget, noteExhaustion
  , hangCeilingFactor, timeoutRetrying, perCaseTimeout, hangMessage
  , withinBudget, withinBudgetScaled
  , cachedTorchPython, noteOnce
  ) where

import Control.Concurrent (ThreadId, myThreadId)
import Control.Concurrent.MVar (MVar, newMVar, modifyMVar, takeMVar, putMVar)
import Control.Exception (evaluate, bracket_)
import Data.IORef (IORef, newIORef, readIORef, writeIORef)
import Data.Word (Word64)
import GHC.Clock (getMonotonicTimeNSec)
import System.Environment (lookupEnv)
import System.IO (hPutStrLn, stderr)
import System.IO.Unsafe (unsafePerformIO)
import System.Timeout (timeout)
import Test.QuickCheck (Property, (==>), counterexample)
import Text.Read (readMaybe)

import SPLL.TestKit.Runner (findTorchPython)

-- | A properly-discarded QuickCheck test case (via the standard '==>'
-- mechanism, same idiom as 'testSamplingProb' in Spec.hs), for the "this
-- draw had nothing to check" branches below (a crash swallowed by
-- 'compileSafe', a generate-only program with no probFun, ...). Earlier
-- these branches returned a bare 'property True', which silently counts as
-- a real pass; measured empirically (see memory: project_fuzz_quickcheck),
-- ~68% of 'genTypedProgram' draws hit one of these branches, so a bare
-- 'property True' there was inflating the reported success count with
-- vacuous passes instead of surfacing (via QuickCheck's own discard-ratio
-- accounting, visible as "N successes; M discarded" or a "gave up" failure
-- if the ratio gets too extreme) how much of the nominal sample size is
-- actually exercising the invariant.
discardVacuous :: Property
discardVacuous = False ==> True

-- | The compiler is not (yet) known to terminate on arbitrary/ill-typed
-- input -- e.g. unification over a self-referential Var/Apply/Lambda soup
-- can loop -- so the crash-freedom properties below bound each draw's
-- wall-clock budget rather than risk hanging the whole Slow group. A timeout
-- is reported as a failure (with its quickcheck-replay seed), same as a
-- crash: a compiler that never terminates on some input is exactly the kind
-- of robustness gap this module exists to surface.
--
-- Was 1s (task fuzz-qc-compiler-bugs, 2026-09-02 review: re-evaluate it,
-- since Slow can afford more than a tight per-case bound). At 1s, a
-- legitimately-terminating topK-guarded and\/or-heavy Int compile (the
-- residual this module's own history already documents -- see
-- IRCompiler's topK-guarded IfThenElse notes) was routinely timing out and
-- being misreported as a hang, which is a false failure, not a finding.
-- Measured directly: replaying the two \'TopKZeroMatchesExact\'\/
-- \'TopKNeverInflates\' seeds recorded against a 1s budget, both completed
-- in 4.2-4.6s once given the room. 5s covers that with margin while keeping
-- a Slow run's aggregate wall-clock bounded (this module has one property,
-- \'MixtureFollowsCombinationRules\', already scaled 10x above this
-- constant). It does not make the timeout vacuous: replaying past-1s
-- failures at a 30s\/300s-scaled budget still produced a genuine
-- non-terminating draw (filed as its own item, not fixed here) rather than
-- merely a slow one, which is exactly the "never terminates" signal this
-- comment already commits to treating as a real failure.
-- ---------------------------------------------------------------------------
-- The depth knob (design typed-program-generator-expansion, Axis 4).
--
-- Structural size and case count are the two dials that decide how much
-- program space a run actually visits, and before this they moved
-- independently: 'fuzzSize' was a source constant (an edit, a rebuild) while
-- the count was a command-line flag ('stack test --ta \'--quickcheck-tests
-- N\''). "Same code, shallow in CI, deep nightly" needed both turned
-- together, so a cron could not express it in one switch.
--
-- 'NEST_FUZZ_SCALE' is that switch: a positive multiplier, default 1,
-- applied to the structural size, to every property's success count, and
-- (upwards only, see 'perCaseBudgetMicros') to the per-case wall-clock
-- budget. It reads the environment once through 'unsafePerformIO' because
-- the things it feeds -- 'resize', 'withMaxSuccess' -- are pure and are
-- evaluated while tasty builds the tree, before any property runs.
--
-- It deliberately scales *down* as well as up, which is not what Axis 4
-- originally asked for. The Slow \'Fuzz\' group does not currently complete on
-- this machine (see docs\/fuzz-testing.md): the draws that hang are the large
-- structured ones, so @NEST_FUZZ_SCALE=0.5@ is the mechanism for getting a
-- verdict out of the already-written oracles while the underlying bugs are
-- drained, rather than having no run at all.
fuzzScaleEnvVar :: String
fuzzScaleEnvVar = "NEST_FUZZ_SCALE"

-- | The unscaled structural size. See 'fuzzSize'.
defaultFuzzSize :: Int
defaultFuzzSize = 12

-- | The unscaled per-case budget. See 'perCaseBudgetMicros'.
defaultPerCaseBudgetMicros :: Int
defaultPerCaseBudgetMicros = 5 * 1000 * 1000

-- | The scaling law, factored out so the default suite can pin it without an
-- environment. Never returns less than 1: a scale small enough to round a
-- count or a size to zero must still run one case at the smallest size, since
-- a silently empty property is indistinguishable from a passing one.
scaleFuzz :: Double -> Int -> Int
scaleFuzz s n = max 1 (round (fromIntegral n * s))

-- | The largest setting that is taken at face value; anything above it is
-- clamped to it. Rejecting-to-1 would be wrong here (a deliberate 5000 is a
-- typo for nothing, and silently running shallow is the failure mode the knob
-- exists to avoid), but accepting an arbitrary Double is worse than it looks:
-- 'scaleFuzz' rounds @fromIntegral n * s@ into an 'Int', so
-- @NEST_FUZZ_SCALE=1e30@ overflows, and 'scaleFuzz''s @max 1@ catches a
-- negative result but not a wrapped-positive one. A wrapped-negative
-- 'perCaseBudgetMicros' is the sharp end: @System.Timeout.timeout n@ with
-- @n < 0@ never fires, so the per-case bound would be *disabled* by a typo --
-- exactly the "leave the suite doing its ordinary job" promise inverted.
-- 1000 is far past any run anyone would wait for (120000s of property budget)
-- and keeps every product here inside 'Int'.
maxFuzzScale :: Double
maxFuzzScale = 1000

-- | Reading of 'fuzzScaleEnvVar'. Anything that is not a positive, finite
-- number -- unset, empty, unparseable, zero, negative, NaN, infinity --
-- falls back to 1 rather than failing the run: this is a convenience dial on
-- a test suite, and a typo in a cron line should leave the suite doing its
-- ordinary job, not report a fake regression. An absurdly large finite
-- setting is clamped to 'maxFuzzScale' rather than dropped, for the reasons
-- given there.
parseFuzzScale :: Maybe String -> Double
parseFuzzScale ms = case ms >>= readMaybe of
  Just d | d > 0, not (isNaN d), not (isInfinite d) -> min maxFuzzScale d
  _                                                 -> 1

{-# NOINLINE fuzzScale #-}
fuzzScale :: Double
fuzzScale = parseFuzzScale (unsafePerformIO (lookupEnv fuzzScaleEnvVar))

-- | Scale a property's success count. Every @withMaxSuccess@ in this module
-- goes through this, so one switch moves the whole module's case budget.
fuzzCases :: Int -> Int
fuzzCases = scaleFuzz fuzzScale

-- | The knob's effective setting, for the coverage property's own output.
fuzzScaleLabel :: String
fuzzScaleLabel = show fuzzScale ++ " (size " ++ show fuzzSize ++ ")"

-- The constant itself is 'defaultPerCaseBudgetMicros'; the knob scales it
-- *upwards only*. A deeper run draws bigger programs and needs the room, but
-- a shallower one must not have its budget shrunk with it: the budget exists
-- to tell a hang from a slow draw, and a scaled-down budget would start
-- reporting ordinary draws as hangs, which is the false failure the 1s-to-5s
-- history above already paid for once.
perCaseBudgetMicros :: Int
perCaseBudgetMicros = scaleFuzz (max 1 fuzzScale) defaultPerCaseBudgetMicros

-- | QuickCheck's default size schedule grows 0..~99 across a property's
-- successes; left unbounded, later draws produce deeply nested expressions
-- that can take a long time in RInfer/ModalityInfer/IROptimizer (a couple of
-- genuinely exponential passes have already needed fixing here before, see
-- memory: parser paren backtracking, IROptimizer CSE) even without hitting an
-- actual non-termination bug. 'withinBudget' is the safety net for real
-- hangs; capping structural size keeps ordinary draws fast so a whole
-- property doesn't spend its entire run on a handful of huge programs.
-- Scaled by 'fuzzScaleEnvVar'; the unscaled value is 'defaultFuzzSize'.
fuzzSize :: Int
fuzzSize = scaleFuzz fuzzScale defaultFuzzSize

-- ---------------------------------------------------------------------------
-- Two budgets, and they bound different things.
--
-- 'perCaseBudgetMicros' bounds *one case*. That is what tells a hang from a
-- slow draw, and it works: run at a reduced 'NEST_FUZZ_SCALE', a
-- non-terminating draw is caught, reported as a counterexample and shrunk.
--
-- It does not bound the *property*, and the difference is not academic.
-- QuickCheck keeps drawing until it has 'withMaxSuccess' successes or has
-- discarded 'maxDiscardRatio' times as many, and it re-runs the case for
-- every shrink candidate besides. A property that discards most of its draws
-- (the twin oracle discards ~95%: most generated programs have no probability
-- function to compare) and meets a draw that reliably burns its whole per-case
-- budget therefore multiplies the two together. Measured: at scale 1 the twin
-- oracle was abandoned after 40 minutes against a nominal worst case of 18,
-- and a full 'Fuzz' run stalled for over 25 minutes inside a property nothing
-- had changed. The group stopped completing on this machine, which costs more
-- than any single verdict it might have produced -- a test that does not
-- terminate reports nothing at all, and the two already-written oracles
-- ('prop_Fuzz_NeuralMaterializedTwinAgrees', 'fuzzSamplingMatchesPDF') have
-- still never returned one.
--
-- So each property also gets a whole-property wall-clock budget. Once it is
-- spent, remaining cases are *discarded* rather than failed: a discard costs
-- nothing, so the property drains in milliseconds instead of burning a
-- per-case budget per remaining draw, and QuickCheck's own "Gave up! Passed
-- only N tests" is then the verdict. Failing instead would be worse than
-- useless -- every shrink candidate would also be over budget and fail
-- instantly, so the run would report some arbitrary minimal program as the
-- counterexample for what is really a timekeeping event.
--
-- This is a wall-clock bound on a test, so it is machine-dependent in exactly
-- the way the per-case budget already is; that trade was made deliberately
-- there and is made again here for the same reason. The default is set well
-- above what any property needs when it is behaving (the slowest,
-- 'prop_Fuzz_GeneratorCoverage', takes ~11s at scale 1), so hitting it means
-- something is genuinely wrong rather than that the bound was tight.
defaultPropertyBudgetMicros :: Int
defaultPropertyBudgetMicros = 120 * 1000 * 1000

-- | Scaled *upwards only*, on the same reasoning as 'perCaseBudgetMicros': a
-- shallow run must not have its budget shrunk with it, or ordinary draws start
-- being reported as a stall.
propertyBudgetMicros :: Int
propertyBudgetMicros = scaleFuzz (max 1 fuzzScale) defaultPropertyBudgetMicros

-- | Deadline per property name, in monotonic microseconds. An assoc list
-- rather than a 'Map': there are a dozen properties and this is read once per
-- case.
--
-- Process-global and never reset, which is a real constraint on the harness
-- rather than an oversight: this table (and 'exhaustionAnnounced') assumes the
-- test tree is executed at most *once* per process. Run it twice in one
-- process -- @tasty-rerun@, a second 'defaultMain', a future retry option --
-- and every deadline is already in the past on the second pass, so every case
-- of every fuzz property is discarded and the group reports a uniform "gave
-- up" having executed nothing. Nothing in 'Spec.hs' does that today. Anything
-- that starts to must reset both tables between passes (to @[]@) and should
-- key them by pass rather than by name alone if the passes are meant to be
-- independent.
--
-- Both tables are 'MVar's, updated only through 'claimBudget' and
-- 'noteExhaustion', which evaluate the new table completely before releasing
-- it. They used to be 'IORef's updated with 'atomicModifyIORef'', and that
-- deadlocked the Slow Fuzz group in ~20-28% of runs (GHC 9.6.7 and 9.12.4
-- alike). 'atomicModifyIORef'' installs the *unevaluated* application
-- @f old@ and only then forces it, and every property makes its first update
-- in the same ~100us on its own thread. The dozen updates chain into thunks,
-- each built on the previous one and each comparing property-name strings,
-- that several threads evaluate at once. Stack dumps of hung runs showed every
-- test thread blocked on a black hole inside this bookkeeping, before any
-- per-case 'timeout' could start (docs-repo task
-- fuzz-tier-blackhole-deadlock-at-property-start). Under the lock only one
-- thread ever evaluates a table, and no other thread sees one half-evaluated.
{-# NOINLINE propertyDeadlines #-}
propertyDeadlines :: MVar [(String, Word64)]
propertyDeadlines = unsafePerformIO (newMVar [])

-- | Names whose exhaustion has already been announced, so the note is printed
-- once per property rather than once per drained draw.
{-# NOINLINE exhaustionAnnounced #-}
exhaustionAnnounced :: MVar [String]
exhaustionAnnounced = unsafePerformIO (newMVar [])

-- | Record this case against the property's deadline ('budgetStep') and say
-- whether it may run. The new table is forced -- every name and deadline --
-- while 'propertyDeadlines' is held; see that table for why.
claimBudget :: Int -> String -> IO Bool
claimBudget budget name = do
  now <- nowMicros
  modifyMVar propertyDeadlines $ \table -> do
    let (table', ok) = budgetStep budget name now table
    _ <- evaluate (foldr (\(n, d) acc -> length n `seq` d `seq` acc) () table')
    ok' <- evaluate ok
    return (table', ok')

nowMicros :: IO Word64
nowMicros = (`div` 1000) <$> getMonotonicTimeNSec

-- | The pure core of the deadline bookkeeping, split out of
-- 'withinBudgetScaled' so the default suite can pin it without a clock or an
-- environment -- the same reason 'parseFuzzScale' and 'scaleFuzz' are split
-- out of 'fuzzScale'. A budget that silently never fired would let the stall
-- it exists to bound come back unnoticed.
--
-- The first case of a property establishes the deadline and always runs: a
-- budget of zero must still buy one case, or a property could report "gave up"
-- having executed nothing.
budgetStep :: Int -> String -> Word64 -> [(String, Word64)] -> ([(String, Word64)], Bool)
budgetStep budget name now table = case lookup name table of
  Just deadline -> (table, now < deadline)
  Nothing       -> ((name, now + fromIntegral (max 0 budget)) : table, True)

-- | Printed to stderr rather than carried in the property's own output,
-- because a discarded case's 'label'/'counterexample' does not survive into
-- QuickCheck's give-up report -- and "Gave up! Passed only N tests" without
-- this line would leave a reader unable to tell a genuinely picky precondition
-- from a property that ran out of clock.
noteExhaustion :: String -> Int -> IO ()
noteExhaustion name budget = do
  fresh <- modifyMVar exhaustionAnnounced $ \seen ->
    if name `elem` seen
      then return (seen, False)
      else evaluate (length name) >> return (name : seen, True)
  if fresh
    then hPutStrLn stderr
           (name ++ ": property wall-clock budget of " ++ show budget
              ++ "us exhausted; remaining draws are discarded. Raise it with "
              ++ fuzzScaleEnvVar ++ ".")
    else return ()

-- ---------------------------------------------------------------------------
-- The per-case budget is wall-clock, so load can spend it (docs-repo task
-- fuzz-per-case-budget-load-sensitive).
--
-- 'System.Timeout.timeout' measures elapsed time, not the time the case was
-- actually scheduled. On a shared machine (several workers, another suite's
-- run) a draw that takes ~1s alone can overrun 5s, and the property then
-- *fails* with a "did not terminate" counterexample that passes when
-- replayed alone. Measured: replay 920900 of
-- 'prop_Fuzz_NeuralMaterializedTwinAgrees' passes in 8s alone and failed
-- with 8 busy loops sharing its core.
--
-- CPU-time accounting would be the precise fix, but GHC offers no per-Haskell-
-- thread CPU clock: 'getCPUTime' is the whole process (every parallel test
-- thread), and a thread's OS thread changes under @-N@. So an overrun is
-- *retried once*, at 'hangCeilingFactor' times the budget, before it is
-- reported. A slow draw that a load spike pushed over the line finishes on
-- the retry; a real hang overruns the ceiling as well and is reported as
-- before, only later. The retry re-runs the same action, and since GHC
-- suspends rather than discards a thunk interrupted by the timeout, work the
-- first attempt shared with the retry is resumed, not redone.
--
-- Retries take 'retrySlot', so at most one retried case runs at a time across
-- the fuzz properties (which tasty runs in parallel): when load is what made
-- several cases overrun together, their retries do not compete with each
-- other as well. Waiting for the slot is outside the retry's timeout. The slot
-- is reentrant, because some properties nest a guarded check inside a guarded
-- case ('prop_Fuzz_AdmissionTotality'): the inner retry of a thread that
-- already holds the slot runs at once rather than deadlocking on it.

-- | How far past the per-case budget a retried case may run before it is
-- reported as a hang. Ten covers the repro above (eight busy loops on one
-- core); a hang costs 11 budgets instead of one, which the property budget
-- still bounds.
hangCeilingFactor :: Int
hangCeilingFactor = 10

{-# NOINLINE retrySlot #-}
retrySlot :: MVar ()
retrySlot = unsafePerformIO (newMVar ())

{-# NOINLINE retrySlotHolder #-}
retrySlotHolder :: IORef (Maybe ThreadId)
retrySlotHolder = unsafePerformIO (newIORef Nothing)

withRetrySlot :: IO a -> IO a
withRetrySlot act = do
  me <- myThreadId
  holder <- readIORef retrySlotHolder
  if holder == Just me
    then act
    else bracket_ (takeMVar retrySlot >> writeIORef retrySlotHolder (Just me))
                  (writeIORef retrySlotHolder Nothing >> putMVar retrySlot ())
                  act

-- | @timeoutRetrying factor budget act@: run @act@ within @budget@
-- microseconds, and on an overrun run it once more, alone among retries,
-- within @factor * budget@. 'Nothing' only if both attempts overran.
timeoutRetrying :: Int -> Int -> IO a -> IO (Maybe a)
timeoutRetrying factor budget act = do
  first <- timeout budget act
  case first of
    Just r  -> return (Just r)
    Nothing -> withRetrySlot (timeout (factor * budget) act)

-- | 'timeoutRetrying' at 'hangCeilingFactor', and the message a double
-- overrun reports.
perCaseTimeout :: Int -> IO a -> IO (Maybe a)
perCaseTimeout = timeoutRetrying hangCeilingFactor

hangMessage :: Int -> String
hangMessage budget = "did not terminate within " ++ show budget ++ "us, nor within "
  ++ show (hangCeilingFactor * budget) ++ "us on a retry"

withinBudget :: String -> IO Property -> IO Property
withinBudget name = withinBudgetScaled name 1

-- | 'withinBudget' for properties that do more than one compile per draw, so
-- that a slow-but-terminating draw is not reported as a hang.
--
-- The name is passed explicitly rather than derived, so that adding a property
-- is a compile error until it has said which budget it draws against.
withinBudgetScaled :: String -> Int -> IO Property -> IO Property
withinBudgetScaled name factor act = do
  hasBudget <- claimBudget propertyBudgetMicros name
  if not hasBudget
    then noteExhaustion name propertyBudgetMicros >> return discardVacuous
    else do
      let budget = factor * perCaseBudgetMicros
      result <- perCaseTimeout budget act
      return $ case result of
        Just prop -> prop
        Nothing -> counterexample (hangMessage budget) False


-- | 'findTorchPython', looked up once per process: each lookup imports torch
-- in a subprocess, about a second.
{-# NOINLINE torchPythonCache #-}
torchPythonCache :: MVar (Maybe (Maybe FilePath))
torchPythonCache = unsafePerformIO (newMVar Nothing)

cachedTorchPython :: IO (Maybe FilePath)
cachedTorchPython = modifyMVar torchPythonCache $ \cached -> case cached of
  Just r -> return (cached, r)
  Nothing -> do
    r <- findTorchPython
    return (Just r, r)

-- | Printed once per process: the Julia arm skips, visibly, where there is no
-- @julia@ -- the same convention 'BatchedPython' follows for a missing torch.
{-# NOINLINE notesAnnounced #-}
notesAnnounced :: MVar [String]
notesAnnounced = unsafePerformIO (newMVar [])

noteOnce :: String -> IO ()
noteOnce msg = do
  fresh <- modifyMVar notesAnnounced $ \seen ->
    if msg `elem` seen then return (seen, False) else evaluate (length msg) >> return (msg : seen, True)
  if fresh then hPutStrLn stderr msg else return ()

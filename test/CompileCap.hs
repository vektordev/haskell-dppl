-- | Running an action under an allocation cap with a wall-clock backstop, and
-- measuring what it allocated. Shared by the known-issues performance pins
-- ("TestKnownIssues") and the compile-cost ledger ("TestCompileCost").
--
-- The cap is GHC's per-thread allocation limit ('enableAllocationLimit') on
-- the bytes this Haskell thread allocates, so tests running in parallel do not
-- pollute it, and the action must force its work on this thread for it to be
-- counted. Bounding allocation also bounds what the action can retain. The
-- wall-clock 'timeout' is only a backstop for an action that stops allocating
-- (docs-repo task perf-pin-caps-allocation-first): allocation does not move
-- with machine load, wall time does.
module CompileCap
  ( CapOutcome(..)
  , underCap
  ) where

import Control.Exception (AllocationLimitExceeded(..), SomeException, finally, fromException, try)
import System.Mem (disableAllocationLimit, enableAllocationLimit, getAllocationCounter, setAllocationCounter)
import System.Timeout (timeout)

import TestCaseParser (PointCap(..))

data CapOutcome a
  = CapDone Integer a          -- ^ finished: the bytes this thread allocated, and the result
  | CapHit                     -- ^ ran into the allocation cap
  | CapBackstop                -- ^ ran into the wall-clock backstop without reaching the cap
  | CapCrashed SomeException   -- ^ threw (anything but the cap)

-- | Run the action under the cap. The allocated figure covers the whole
-- action, so whatever the action leaves unforced is not counted.
underCap :: PointCap -> IO a -> IO (CapOutcome a)
underCap cap act = do
  let micros = max 1 (round (capSeconds cap * 1e6))
  r <- try $ timeout micros $ flip finally disableAllocationLimit $ do
    setAllocationCounter (fromInteger (capAllocBytes cap))
    enableAllocationLimit
    x <- act
    left <- getAllocationCounter
    return (capAllocBytes cap - toInteger left, x)
  return $ case r of
    Left ex -> case fromException ex of
      Just AllocationLimitExceeded -> CapHit
      Nothing -> CapCrashed ex
    Right Nothing -> CapBackstop
    Right (Just (a, x)) -> CapDone a x

-- | Running an action under an allocation cap with a wall-clock backstop, and
-- measuring what it allocated. Shared by the known-issues performance pins
-- (@TestKnownIssues@), the compile-cost ledger (@TestCompileCost@) and the
-- @sanity-check@ command ("SPLL.SanityCheck").
--
-- The cap is GHC's per-thread allocation limit ('enableAllocationLimit') on
-- the bytes this Haskell thread allocates, so tests running in parallel do not
-- pollute it, and the action must force its work on this thread for it to be
-- counted. Bounding allocation also bounds what the action can retain. The
-- wall-clock 'timeout' is only a backstop for an action that stops allocating
-- (docs-repo task perf-pin-caps-allocation-first): allocation does not move
-- with machine load, wall time does.
--
-- An allocation cap generous enough for a large program bounds the memory in use
-- only loosely. 'withHeapLimit' bounds that itself, for a process that does one
-- thing at a time.
module SPLL.CompileCap
  ( PointCap(..)
  , CapOutcome(..)
  , underCap
  , HeapLimitExceeded(..)
  , withHeapLimit
  ) where

import Control.Concurrent (forkIO, killThread, myThreadId, threadDelay, throwTo)
import Control.Exception
  ( AllocationLimitExceeded(..), Exception(..), SomeException, asyncExceptionFromException
  , asyncExceptionToException, bracket, finally, try )
import GHC.Stats (GCDetails(..), RTSStats(..), getRTSStats, getRTSStatsEnabled)
import System.Mem (disableAllocationLimit, enableAllocationLimit, getAllocationCounter, setAllocationCounter)
import System.Timeout (timeout)

-- | The hard limit of one compile. The allocation limit decides; 'capSeconds'
-- is a wall-clock backstop for a compile that stops allocating.
data PointCap = PointCap
  { capSeconds    :: Double
  , capAllocBytes :: Integer
  } deriving (Show, Eq)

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

-- | The process's heap outgrew 'withHeapLimit''s bytes. An asynchronous
-- exception, so a handler for the action's own errors lets it through.
newtype HeapLimitExceeded = HeapLimitExceeded Integer

instance Show HeapLimitExceeded where
  show (HeapLimitExceeded bytes) = "the heap outgrew " ++ show (bytes `div` 1000000) ++ " MB"

instance Exception HeapLimitExceeded where
  toException = asyncExceptionToException
  fromException = asyncExceptionFromException

-- | Run the action, and throw 'HeapLimitExceeded' to it when the heap holds more
-- than so many bytes. The heap is the whole process's, read ten times a second as
-- of the last garbage collection. Needs the RTS to keep statistics (@+RTS -T@, on
-- for the CLI); without them there is no limit.
withHeapLimit :: Integer -> IO a -> IO a
withHeapLimit bytes act = getRTSStatsEnabled >>= \on -> if not on then act else do
  runner <- myThreadId
  let watch = do
        threadDelay 100000
        stats <- getRTSStats
        if toInteger (gcdetails_live_bytes (gc stats)) > bytes
          then throwTo runner (HeapLimitExceeded bytes)
          else watch
  bracket (forkIO watch) killThread (const act)

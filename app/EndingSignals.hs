{-# LANGUAGE CPP #-}
-- | SIGTERM and SIGHUP end a Haskell program on the spot: no 'Control.Exception.bracket'
-- cleans up. @sanity-check@ has a Python process and temporary directories to clean up,
-- and @timeout@ sends SIGTERM.
module EndingSignals (cleaningUpOnSignals) where

#if defined(mingw32_HOST_OS)

cleaningUpOnSignals :: IO a -> IO a
cleaningUpOnSignals = id

#else

import Control.Concurrent (myThreadId, throwTo)
import Control.Exception (Exception(..), SomeException, asyncExceptionFromException, asyncExceptionToException, mask, throwIO, try)
import Data.Foldable (for_)
import Data.IORef (atomicModifyIORef', newIORef)
import Foreign.C.Types (CInt(..))
import Foreign.Ptr (FunPtr, castPtrToFunPtr, nullFunPtr, nullPtr, plusPtr)
import System.Posix.Signals (Handler(..), Signal, installHandler, raiseSignal, sigHUP, sigTERM)

-- | Asynchronous, so that nobody takes it for a failure of the program under check.
newtype Ended = Ended Signal
  deriving Show

instance Exception Ended where
  toException = asyncExceptionToException
  fromException = asyncExceptionFromException

-- | Run the action. On SIGTERM or SIGHUP it is ended by an exception, as on SIGINT, and
-- the process then dies of the signal after all, so that its caller sees which it was. A
-- second signal does not disturb the cleaning up. One that the caller had ignored (@nohup@)
-- stays ignored.
cleaningUpOnSignals :: IO a -> IO a
cleaningUpOnSignals act = mask $ \unmask -> do
  runner <- myThreadId
  state <- newIORef Running
  signals <- concat <$> mapM (\s -> (\ignored -> [ s | not ignored ]) <$> isIgnored s) [sigTERM, sigHUP]
  for_ signals $ \s -> installHandler s (Catch $ do
    before <- atomicModifyIORef' state (\st -> (case st of { Running -> Ending s; _ -> st }, st))
    case before of
      Running -> throwTo runner (Ended s)
      Ending _ -> return ()
      -- It came while the action ended. The handlers are gone by now.
      Over -> raiseSignal s) Nothing
  -- Masked from here on, so that a signal after the action's end escapes nowhere.
  result <- try (unmask act)
  for_ signals $ \s -> installHandler s Default Nothing
  ended <- atomicModifyIORef' state (\st -> (case st of { Running -> Over; _ -> st }, st))
  case ended of
    Ending s -> raiseSignal s >> throwIO (Ended s)
    _ -> either rethrow return result

rethrow :: SomeException -> IO a
rethrow = throwIO

data State = Running | Ending Signal | Over

-- | Did the process start with this signal ignored? 'installHandler' does not tell: it
-- knows only what was set through it. So ask the C library, which answers when a handler
-- is set, and set back what there was.
isIgnored :: Signal -> IO Bool
isIgnored s = do
  before <- c_signal s nullFunPtr
  let ignored = before == castPtrToFunPtr (nullPtr `plusPtr` 1)
  if ignored then True <$ c_signal s before else return False

foreign import ccall unsafe "signal.h signal" c_signal :: CInt -> FunPtr () -> IO (FunPtr ())

#endif

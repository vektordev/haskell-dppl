-- | The one 'try' for a handler that turns an action's failure into a value.
module SPLL.TrySync (trySync) where

import Control.Exception (SomeAsyncException(..), SomeException, fromException, throwIO, try)

-- | Catch only synchronous exceptions. An asynchronous one rethrows: a
-- 'System.Timeout.timeout' cancellation, the allocation limit's
-- 'Control.Exception.AllocationLimitExceeded', the heap limit
-- (@SPLL.CompileCap@). Those belong to whoever set the bound. A plain 'try' on
-- 'SomeException' catches them, reads a cut-off action as a failed one and
-- leaves the rest of it unbounded, since each fires only once.
trySync :: IO a -> IO (Either SomeException a)
trySync act = try act >>= \r -> case r of
  Left e | Just (SomeAsyncException _) <- fromException e -> throwIO e
  _ -> return r

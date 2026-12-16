{-# OPTIONS_GHC -fno-full-laziness #-}
-- -fno-full-laziness: 'fetchCompile' must build its compile inside the IO
-- action, once per call. Floated out of the action, the compile would be a
-- thunk in the closure of a partially applied 'fetchCompile', and a test
-- tree that holds that closure would hold the compile for the rest of the
-- run: the retention this module exists to avoid.

-- | Corpus compiles that tests share without the test tree keeping them.
--
-- Tasty keeps the whole 'Test.Tasty.TestTree' until the run ends, and with it
-- every value a test's closure captures. A compile bound outside a test (a
-- map of every program's compile, or a @let c = compile ...@ the property
-- closes over) is a thunk the first test to force it updates in place, so
-- the compiled IR stays resident until exit: with @NEST_SLOW_TESTS=1@ that
-- was every corpus program at -O2 and -O0 (docs-repo investigation
-- slow-tier-memory-slimming).
--
-- A store hands out a program's compile from inside the test's IO action.
-- It holds each compile through a weak pointer only: tests running at the
-- same time share it, and once no test holds it the garbage collector may
-- drop it, and the next request compiles it again. Only cost changes, never
-- an answer, since a compile is a pure function of the configuration and the
-- program. Two tests that miss at once both compile (no shared thunk is
-- forced by several threads: docs-repo task
-- fuzz-tier-blackhole-deadlock-at-property-start).
module CompileStore
  ( CompileStore
  , newCompileStore
  , fetchCompile
  , offerCompile
  , storeConfig
  , withCompile
  , CompileRegistry
  , newCompileRegistry
  , registryStore
  , compileDigest
  ) where

import Control.Concurrent.MVar (MVar, modifyMVar, modifyMVar_, newEmptyMVar, newMVar, putMVar, readMVar)
import Control.Exception (SomeException, evaluate, mask, throwIO, try)
import qualified Data.Map as Map
import System.Mem.Weak (Weak, deRefWeak, mkWeakPtr)
import Test.QuickCheck (Property, ioProperty)

import SPLL.Prelude (compile)
import SPLL.CompilerConfig (CompilerConfig)
import SPLL.IRTypeCheck (CheckedIR)
import SPLL.Lang.Types (Program, CompilerError)
import ImpactManifest (hashKey)

-- | The compiles of one configuration, by program name.
data CompileStore = CompileStore CompilerConfig (MVar (Map.Map String (Weak (Either CompilerError CheckedIR))))

newCompileStore :: CompilerConfig -> IO CompileStore
newCompileStore conf = CompileStore conf <$> newMVar Map.empty

-- | The program's compile under the store's configuration: the one a running
-- test still holds, else a fresh one. Evaluated to its 'Either' constructor.
fetchCompile :: CompileStore -> String -> Program -> IO (Either CompilerError CheckedIR)
fetchCompile (CompileStore conf var) name prog = do
  held <- readMVar var
  hit <- maybe (return Nothing) deRefWeak (Map.lookup name held)
  case hit of
    Just c -> return c
    Nothing -> do
      c <- evaluate (compile conf prog)
      w <- mkWeakPtr c Nothing
      modifyMVar_ var (evaluate . Map.insert name w)
      return c
{-# NOINLINE fetchCompile #-}

-- | Hand the store a compile made elsewhere under the store's configuration
-- ('storeConfig'), held like one of its own. The compile-cost ledger
-- (TestCompileCost) measures the allocation of a compile it makes itself, so
-- it cannot read a shared one; it offers its compile here instead, and a test
-- that wants the same program while it is still held does not compile again.
offerCompile :: CompileStore -> String -> Either CompilerError CheckedIR -> IO ()
offerCompile (CompileStore _ var) name c = do
  w <- mkWeakPtr c Nothing
  modifyMVar_ var (evaluate . Map.insert name w)

-- | The configuration a store compiles under.
storeConfig :: CompileStore -> CompilerConfig
storeConfig (CompileStore conf _) = conf

-- | A property over a program's compile, fetched when the property runs.
withCompile :: CompileStore -> String -> Program -> (Either CompilerError CheckedIR -> Property) -> Property
withCompile store name prog k = ioProperty (k <$> fetchCompile store name prog)

-- | The compiles of every configuration the main binary's corpus sweeps read,
-- shared across sweeps (docs-repo task
-- impact-key-compiles-shared-across-sweeps): one 'CompileStore' per
-- configuration, and per (configuration, program) the digest of the compile
-- that impact keys hash.
--
-- A skipped check needs only its key, so a sweep whose compiles another sweep
-- already digested skips without compiling at all: each (program,
-- configuration) pair is compiled at most once per run for its key. The
-- digests are 64-character hashes held strongly (a few hundred per run); the
-- compiles themselves stay behind the stores' weak pointers, so a check that
-- executes may compile again, as before.
data CompileRegistry = CompileRegistry
  (MVar (Map.Map String CompileStore))
  (MVar (Map.Map (String, String) (MVar (Maybe String))))

newCompileRegistry :: IO CompileRegistry
newCompileRegistry = CompileRegistry <$> newMVar Map.empty <*> newMVar Map.empty

-- | The registry's store for a configuration, made on first request.
-- Configurations are told apart by their 'Show'.
registryStore :: CompileRegistry -> CompilerConfig -> IO CompileStore
registryStore (CompileRegistry stores _) conf = modifyMVar stores $ \m ->
  case Map.lookup (show conf) m of
    Just st -> return (m, st)
    Nothing -> do
      st <- newCompileStore conf
      return (Map.insert (show conf) st m, st)

-- | The digest of the program's compile under the configuration: the hash of
-- the compile as shown, a refusal included. Computed once and remembered for
-- the run.
--
-- The first request claims the (configuration, program) slot with an empty
-- cell and computes; a request that arrives meanwhile waits on the cell
-- rather than compiling the same pair again (the plan-engine sweeps run side
-- by side and want the same budget-0 compile). The wait is on an 'MVar', not
-- on a shared thunk (docs-repo task
-- fuzz-tier-blackhole-deadlock-at-property-start). If the computation fails
-- or its thread is killed (a timeout), the slot is cleared and the cell
-- answers 'Nothing', so the waiters compute it themselves.
compileDigest :: CompileRegistry -> CompilerConfig -> String -> Program -> IO String
compileDigest reg@(CompileRegistry _ digests) conf name prog = mask $ \restore -> do
  let k = (show conf, name)
  (cell, mine) <- modifyMVar digests $ \m -> case Map.lookup k m of
    Just c -> return (m, (c, False))
    Nothing -> do
      c <- newEmptyMVar
      return (Map.insert k c m, (c, True))
  if not mine
    then restore (readMVar cell) >>= maybe (restore (compileDigest reg conf name prog)) return
    else do
      r <- try $ restore $ do
        st <- registryStore reg conf
        c <- fetchCompile st name prog
        d <- evaluate (hashKey [show c])
        _ <- evaluate (length d)
        return d
      case r of
        Right d -> putMVar cell (Just d) >> return d
        Left ex -> do
          modifyMVar_ digests (return . Map.delete k)
          putMVar cell Nothing
          throwIO (ex :: SomeException)
{-# NOINLINE compileDigest #-}

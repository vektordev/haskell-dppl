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
  , withCompile
  ) where

import Control.Concurrent.MVar (MVar, modifyMVar_, newMVar, readMVar)
import Control.Exception (evaluate)
import qualified Data.Map as Map
import System.Mem.Weak (Weak, deRefWeak, mkWeakPtr)
import Test.QuickCheck (Property, ioProperty)

import SPLL.Prelude (compile)
import SPLL.CompilerConfig (CompilerConfig)
import SPLL.IRTypeCheck (CheckedIR)
import SPLL.Lang.Types (Program, CompilerError)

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

-- | A property over a program's compile, fetched when the property runs.
withCompile :: CompileStore -> String -> Program -> (Either CompilerError CheckedIR -> Property) -> Property
withCompile store name prog k = ioProperty (k <$> fetchCompile store name prog)

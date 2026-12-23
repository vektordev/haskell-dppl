{-# LANGUAGE ScopedTypeVariables #-}
-- | The corpus guard for CPython's static limits (task
-- python-nesting-limits-stress-test): every corpus program's scalar Python
-- module, at -O2 and -O0 (the compiles the text backends already share), is
-- compiled -- not run -- by @python3@, one process per program, and
-- measured against each limit CPython puts on a module's shape
-- ("SPLL.TestKit.PythonLimits", shared with @sanity-check@). A program fails
-- past any of them, also the two whose bound is only a margin. A test passes with the
-- module's measures as its info line; 'pythonLimitsSummary' prints the
-- corpus's maxima against each limit, which is how close the corpus runs to
-- the edge.
module TestPythonLimits
  ( pythonLimitsSweep
  ) where

import Data.IORef (newIORef, readIORef, atomicModifyIORef')
import Control.Exception (SomeException, evaluate, try)
import Data.List (intercalate)
import qualified Data.Map.Strict as Map
import qualified Data.Text as T
import Test.Tasty (TestTree, testGroup, after, DependencyType(..))
import Test.Tasty.HUnit (testCaseInfo, assertFailure)

import CorpusSweep
import SPLL.Lang.Types (CompilerError)
import SPLL.IRTypeCheck (CheckedIR)
import qualified SPLL.CodeGenPyTorch as Scalar
import SPLL.TestKit.PythonLimits

-- | The per-program guard, one test per program, over the shared -O2 and -O0
-- compiles (each test forces its own, so tasty runs them in parallel), and a
-- last test printing the corpus's maxima once the others have run.
pythonLimitsSweep :: Corpus -> String -> (CorpusEntry -> IO (Either CompilerError CheckedIR))
                  -> (CorpusEntry -> IO (Either CompilerError CheckedIR)) -> IO TestTree
pythonLimitsSweep corpus path opt unopt =
  corpusSweepAll corpus SweepSpec
    { sweepName = path ++ ".PythonLimits", sweepTier = Slow, sweepSlow = IgnoreSlow
    , sweepSelect = notSlowForCompileCost
    , sweepNote = "each scalar Python module (-O2, -O0) compiles in python3 and stays inside CPython's static limits" } $ \es -> do
      seen <- newIORef []
      return $ testGroup "PythonLimits" $
        [ testCaseInfo (ceName e) (checkProgram seen e) | e <- es ]
        ++ [ after AllFinish "/PythonLimits/ && !/corpus maxima/" $
               testCaseInfo "corpus maxima against each limit" (summary <$> readIORef seen) ]
  where
    checkProgram seen e = do
      o <- opt e
      u <- unopt e
      m <- measureAll [("O2", o), ("O0", u)]
      let found = Map.toList m
      atomicModifyIORef' seen (\acc -> ([ (ceName e ++ "@" ++ cfg, ms) | (cfg, ms) <- found ] ++ acc, ()))
      let failures = concat [ check cfg ms | (cfg, ms) <- found ]
      if null failures
        then return (intercalate "; " [ cfg ++ ": " ++ brief ms | (cfg, ms) <- found ])
        else assertFailure (unlines failures)
    check cfg ms = map ((cfg ++ ": ") ++) (maybe id (:) (doesNotCompile ms) (pastLimits [Kept, Margin] ms))
    brief ms = intercalate ", " [ name ++ " " ++ show (f ms) | Limit { limitName = name, limitOf = f } <- limits ]
    summary found = intercalate "; "
      [ name ++ " " ++ show best ++ "/" ++ show lim ++ " (" ++ who ++ ")"
      | Limit { limitName = name, limitOf = f, limitMax = lim } <- limits
      , let scored = [ (f ms, k) | (k, ms) <- found ]
            (best, who) = if null scored then (0, "none") else maximum scored ]

-- | Measure the modules that generate, keyed as given. A compile or codegen that
-- fails has no entry (the program's other sweeps report that).
measureAll :: [(String, Either CompilerError CheckedIR)] -> IO (Map.Map String Measures)
measureAll envs = do
  modules <- concat <$> mapM emitted envs
  measureModules "python3" 600 (10 ^ (13 :: Int)) modules >>= either (fail . ("the probe failed: " ++) . show) return
  where
    emitted (k, Right c) = do
      r <- try (evaluate (T.pack (unlines (Scalar.generateFunctionsWith False True c))))
      return (either (\(_ :: SomeException) -> []) (\src -> [(k, src)]) r)
    emitted (_, Left _) = return []

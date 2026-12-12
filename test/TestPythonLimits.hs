{-# LANGUAGE ScopedTypeVariables #-}
-- | The corpus guard for CPython's static limits (task
-- python-nesting-limits-stress-test): every corpus program's scalar Python
-- module, at -O2 and -O0 (the compiles the text backends already share), is
-- compiled -- not run -- by @python3@, one process per program ('pythonLimitsProbe'), and
-- measured against each limit CPython puts on a module's shape: bracket
-- nesting, indentation, statically nested blocks, the parser's stack (an
-- @elif@ chain) and the compiler's recursion (AST depth).
--
-- The first three have a mechanism in the backends that keeps a module inside
-- them ('SPLL.PythonNesting'), so a module past one is a hole in that
-- mechanism and fails at the limit the mechanism keeps (for brackets the
-- backends' own budget, 160, which leaves room for the parser's stack). The last two have none -- nothing
-- the backends emit comes near them today -- so they fail at a margin, half
-- the limit, well before a module would stop loading. A test passes with the
-- module's measures as its info line; 'pythonLimitsSummary' prints the
-- corpus's maxima against each limit, which is how close the corpus runs to
-- the edge.
module TestPythonLimits
  ( pythonLimitsSweep
  , pythonLimitsProbe
  ) where

import Data.IORef (newIORef, readIORef, atomicModifyIORef')
import Control.Exception (SomeException, evaluate, try)
import Data.List (intercalate)
import qualified Data.Map.Strict as Map
import System.IO.Temp (withSystemTempDirectory)
import System.Exit (ExitCode(..))
import System.FilePath ((</>))
import System.Process (readProcessWithExitCode)
import Test.Tasty (TestTree, testGroup, after, DependencyType(..))
import Test.Tasty.HUnit (testCaseInfo, assertFailure)

import CorpusSweep
import SPLL.Lang.Types (CompilerError)
import SPLL.IRTypeCheck (CheckedIR)
import qualified SPLL.CodeGenPyTorch as Scalar
import SPLL.PythonNesting (pythonNestingBudget, pythonMaxIndent, pythonMaxBlocks)

-- | The script that compiles and measures the modules.
pythonLimitsProbe :: FilePath
pythonLimitsProbe = "test/python_limits_probe.py"

-- | One module's measures, as the probe prints them.
data Measures = Measures
  { mStatus :: String, mBracket :: Int, mIndent :: Int, mBlocks :: Int
  , mElif :: Int, mAstDepth :: Int, mError :: String }

-- | The limits a measure is held to: CPython's own where the backends keep a
-- module inside it, a margin of half the limit where nothing does.
limits :: [(String, Measures -> Int, Int, String)]
limits =
  [ ("bracket nesting", mBracket, pythonNestingBudget, "the backends' budget, under CPython's 200 and its parser stack; 'SPLL.PythonNesting.spillDeep'")
  , ("indentation", mIndent, pythonMaxIndent, "CPython's 99; the backends' block hoisting")
  , ("statically nested blocks", mBlocks, pythonMaxBlocks, "CPython's 20; 'SPLL.CodeGenPyTorch.comprehensionBlock'")
  , ("elif chain", mElif, elifMargin, "half the parser stack's ~5950 (CPython 3.14); no mechanism")
  , ("AST depth", mAstDepth, astDepthMargin, "under the compiler's ~27000 on an 8 MB stack (CPython 3.14); no mechanism")
  ]

-- | Half the longest @if@/@elif@ chain CPython 3.14's parser accepts (5953).
elifMargin :: Int
elifMargin = 2976

-- | A margin under the deepest AST CPython 3.14's compiler recurses through on
-- an 8 MB C stack (about 27000 for a postfix chain); a thread with a smaller
-- stack gets less, hence the wide margin.
astDepthMargin :: Int
astDepthMargin = 5000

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
    check cfg ms =
      [ cfg ++ ": the module does not compile in python3: " ++ mError ms | mStatus ms /= "ok" ]
      ++ [ cfg ++ ": " ++ name ++ " " ++ show (f ms) ++ " is past " ++ show lim ++ " (" ++ why ++ ")"
         | (name, f, lim, why) <- limits, f ms > lim ]
    brief ms = intercalate ", " [ name ++ " " ++ show (f ms) | (name, f, _, _) <- limits ]
    summary found = intercalate "; "
      [ name ++ " " ++ show best ++ "/" ++ show lim ++ " (" ++ who ++ ")"
      | (name, f, lim, _) <- limits
      , let scored = [ (f ms, k) | (k, ms) <- found ]
            (best, who) = if null scored then (0, "none") else maximum scored ]

-- | Write the modules that generate to a temporary directory, measure them in
-- one python3 run, and key the measures as given. A compile or codegen that
-- fails has no entry (the program's other sweeps report that).
measureAll :: [(String, Either CompilerError CheckedIR)] -> IO (Map.Map String Measures)
measureAll envs = withSystemTempDirectory "nest-python-limits" $ \dir -> do
  written <- fmap concat . mapM (write dir) $ zip [(0 :: Int) ..] envs
  if null written then return Map.empty else do
    (code, out, err) <- readProcessWithExitCode "python3" [pythonLimitsProbe]
                          (unlines [ k ++ "\t" ++ f | (k, f) <- written ])
    case code of
      ExitSuccess -> return (Map.fromList [ r | Just r <- map parse (lines out) ])
      ExitFailure c -> fail ("python3 " ++ pythonLimitsProbe ++ " failed (" ++ show c ++ "): " ++ err)
  where
    write dir (i, (k, Right c)) = do
      r <- try (evaluate (forceStr (unlines (Scalar.generateFunctionsWith False True c))))
      case r of
        Left (_ :: SomeException) -> return []
        Right src -> do
          let f = dir </> ("m" ++ show i ++ ".py")
          writeFile f src
          return [(k, f)]
    write _ (_, (_, Left _)) = return []
    forceStr s = length s `seq` s
    parse l = case splitTabs l of
      (k : st : b : ind : bl : el : ad : rest) ->
        Just (k, Measures st (read b) (read ind) (read bl) (read el) (read ad) (concat rest))
      _ -> Nothing
    splitTabs s = case break (== '\t') s of
      (a, []) -> [a]
      (a, _ : r) -> a : splitTabs r

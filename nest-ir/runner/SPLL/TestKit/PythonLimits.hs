-- | CPython's static limits: an emitted Python module is compiled, not run, by a Python
-- interpreter, and measured against each limit CPython puts on a module's shape. Shared
-- by the corpus guard (@TestPythonLimits@, docs-repo task
-- python-nesting-limits-stress-test) and @sanity-check@.
--
-- Three limits are 'Kept': a mechanism in the backends ("SPLL.PythonNesting") keeps a
-- module inside them, so a module past one is a hole in that mechanism. The other two
-- have none and depend on CPython's version, and nothing the corpus emits comes near
-- them; their bound is a 'Margin', well before a module would stop loading. A module past
-- a margin still loads, which the corpus guard treats as a failure and a user's program
-- as a remark.
module SPLL.TestKit.PythonLimits
  ( Measures(..)
  , Limit(..)
  , LimitKind(..)
  , limits
  , pastLimits
  , doesNotCompile
  , ProbeFailure(..)
  , measureModules
  ) where

import Control.Exception (IOException, try)
import qualified Data.ByteString as B
import qualified Data.Map.Strict as Map
import qualified Data.Text as T
import Data.Maybe (fromMaybe)
import System.Exit (ExitCode(..))
import System.FilePath ((</>))
import System.IO.Temp (withSystemTempDirectory)
import System.Process (readProcessWithExitCode)
import System.Timeout (timeout)
import Text.Read (readMaybe)

import SPLL.PythonNesting (pythonNestingBudget, pythonMaxIndent, pythonMaxBlocks)
import SPLL.TestKit.RuntimeFiles (pythonLimitsScript, writeUtf8)

-- | One module's measures, as the probe prints them.
data Measures = Measures
  { mStatus :: String, mBracket :: Int, mIndent :: Int, mBlocks :: Int
  , mElif :: Int, mAstDepth :: Int, mError :: String }
  deriving (Show, Eq)

data LimitKind = Kept | Margin
  deriving (Show, Eq)

data Limit = Limit
  { limitName :: String
  , limitOf :: Measures -> Int
  , limitMax :: Int
  , limitKind :: LimitKind
  , limitWhy :: String }

limits :: [Limit]
limits =
  [ Limit "bracket nesting" mBracket pythonNestingBudget Kept "the backends' budget, under CPython's 200 and its parser stack; 'SPLL.PythonNesting.spillDeep'"
  , Limit "indentation" mIndent pythonMaxIndent Kept "CPython's 99; the backends' block hoisting"
  , Limit "statically nested blocks" mBlocks pythonMaxBlocks Kept "CPython's 20; 'SPLL.CodeGenPyTorch.comprehensionBlock'"
  , Limit "elif chain" mElif elifMargin Margin "half the parser stack's ~5950 (CPython 3.14); no mechanism"
  , Limit "AST depth" mAstDepth astDepthMargin Margin "under the compiler's ~27000 on an 8 MB stack (CPython 3.14); no mechanism"
  ]

-- | Half the longest @if@/@elif@ chain CPython 3.14's parser accepts (5953).
elifMargin :: Int
elifMargin = 2976

-- | A margin under the deepest AST CPython 3.14's compiler recurses through on
-- an 8 MB C stack (about 27000 for a postfix chain); a thread with a smaller
-- stack gets less, hence the wide margin.
astDepthMargin :: Int
astDepthMargin = 5000

-- | Why Python does not take the module, if so.
doesNotCompile :: Measures -> Maybe String
doesNotCompile ms
  | mStatus ms == "ok" = Nothing
  | otherwise = Just ("the module does not compile in python3: " ++ mError ms)

-- | The limits of these kinds that a module is past.
pastLimits :: [LimitKind] -> Measures -> [String]
pastLimits kinds ms =
  [ limitName l ++ " " ++ show (limitOf l ms) ++ " is past " ++ show (limitMax l) ++ " (" ++ limitWhy l ++ ")"
  | l <- limits, limitKind l `elem` kinds, limitOf l ms > limitMax l ]

-- | Why the probe gave no measures.
data ProbeFailure
  = NoDirectory String -- ^ There is no temporary directory to write the modules to.
  | NoProbe String     -- ^ It could not be started, or could not run the probe.
  | ProbeDied String   -- ^ The interpreter ended on a module.
  | ProbeLate
  deriving (Show, Eq)

-- | Measure modules, given by key and source, in one run of this Python, which may take
-- so many seconds and hold so many bytes.
measureModules :: FilePath -> Double -> Integer -> [(String, T.Text)] -> IO (Either ProbeFailure (Map.Map String Measures))
measureModules _ _ _ [] = return (Right Map.empty)
measureModules python seconds memory modules = fmap (either (\e -> Left (NoDirectory (show (e :: IOException)))) id) . try $ withSystemTempDirectory "nest-python-limits" $ \dir -> do
  let probe = dir </> "python_limits_probe.py"
      files = [ (k, dir </> ("m" ++ show i ++ ".py"), src) | (i, (k, src)) <- zip [0 :: Int ..] modules ]
  B.writeFile probe pythonLimitsScript
  mapM_ (\(_, f, src) -> writeUtf8 f src) files
  r <- try $ timeout (max 1 (ceiling (seconds * 1e6)))
         (readProcessWithExitCode python ["-X", "utf8", probe, show memory] (unlines [ k ++ "\t" ++ f | (k, f, _) <- files ]))
  return $ case r of
    Left e -> Left (NoProbe (show (e :: IOException)))
    Right Nothing -> Left ProbeLate
    Right (Just (ExitSuccess, out, _)) -> Right (Map.fromList [ m | Just m <- map parse (lines out) ])
    -- By a signal, or else for want of something the probe needs.
    Right (Just (ExitFailure c, _, err)) -> Left ((if c < 0 then ProbeDied else NoProbe) ("python exited with " ++ show c ++ ": " ++ reverse (take 400 (reverse err))))
  where
    parse l = case splitTabs l of
      (k : st : b : ind : bl : el : ad : rest) ->
        Just (k, Measures st (int b) (int ind) (int bl) (int el) (int ad) (concat rest))
      _ -> Nothing
    int = fromMaybe (-1) . readMaybe
    splitTabs s = case break (== '\t') s of
      (a, []) -> [a]
      (a, _ : r) -> a : splitTabs r

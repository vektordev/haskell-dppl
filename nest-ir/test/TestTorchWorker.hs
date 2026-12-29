module TestTorchWorker (torchWorkerTests) where

-- 'runOnTorchWorker' under a caller's 'timeout' (task
-- torch-worker-catches-a-callers-timeout). No assertion depends on how fast
-- the machine is: the cancelled script sleeps for an hour, and a bound that
-- fired before the script started is doubled and tried again.

import SPLL.TestKit.Runner (findTorchPython, noTorch, runOnTorchWorker, runtimeDir)

import Control.Concurrent (forkIO, killThread, threadDelay, newEmptyMVar, putMVar, takeMVar)
import Control.Exception (IOException, SomeException, bracket, evaluate, throwIO, try)
import Control.Monad (unless)
import System.Directory (doesFileExist)
import System.FilePath ((</>))
import System.IO.Temp (withSystemTempDirectory)
import System.Timeout (timeout)
import Test.Tasty (TestTree)
import Test.Tasty.HUnit (testCase, assertBool, assertEqual, assertFailure)

torchWorkerTests :: TestTree
torchWorkerTests =
  testCase "a caller's timeout ends a torch worker call, and the worker with it" $
    findTorchPython >>= maybe (noTorch "the torch worker timeout test" >>= mapM_ assertFailure) cancelled

cancelled :: FilePath -> IO ()
cancelled py = withSystemTempDirectory "nest-torchworker" $ \dir -> do
  root <- runtimeDir
  let started = dir </> "started"
      sleeper = dir </> "sleeper.py"
      next = dir </> "next.py"
  -- The sleeping script names its process, in one step so no reader sees half.
  writeFile sleeper $ unlines
    [ "import os, time"
    , "open(" ++ show (started ++ ".tmp") ++ ", 'w').write(str(os.getpid()))"
    , "os.rename(" ++ show (started ++ ".tmp") ++ ", " ++ show started ++ ")"
    , "time.sleep(3600)"
    , "print('stale')"
    ]
  writeFile next "import os\nprint('next', os.getpid())\n"
  let run = runOnTorchWorker py root
      cancel bound = do
        r <- timeout bound (run sleeper)
        assertEqual "the enclosing timeout's answer" Nothing r
        ran <- doesFileExist started
        unless ran (cancel (2 * bound))
  -- A second caller, queued on the worker while the sleeper holds it.
  answer <- newEmptyMVar
  let waiter = do
        let await = doesFileExist started >>= \b -> unless b (threadDelay 50000 >> await)
        r <- try (await >> run next)
        putMVar answer (r :: Either SomeException (String, String))
  bracket (forkIO waiter) killThread $ \_ -> do
    cancel (2 * 1000 * 1000)
    old <- readFile started
    _ <- evaluate (length old)
    got <- timeout generous (takeMVar answer)
    (out, err) <- case got of
      Nothing -> assertFailure "the next call on the worker did not return"
      Just r -> either throwIO return r
    assertEqual ("the next call's error (output " ++ show out ++ ")") "" err
    case words out of
      ["next", pid] -> assertBool "the next call ran on the cancelled worker" (pid /= old)
      _ -> assertFailure ("the next call did not get its own answer: " ++ show out)
    gone <- timeout generous (awaitExit old)
    assertEqual ("the cancelled worker " ++ old ++ " is still running") (Just ()) gone
  where
    generous = 240 * 1000 * 1000
    -- Gone, or a zombie nothing has waited for yet.
    awaitExit pid = do
      r <- try (readFile ("/proc/" ++ pid ++ "/stat") >>= \s -> evaluate (length s) >> return s)
      case r :: Either IOException String of
        Left _ -> return ()
        Right s
          | take 2 (dropWhile (== ' ') (drop 1 (dropWhile (/= ')') s))) == "Z " -> return ()
          | otherwise -> threadDelay 50000 >> awaitExit pid

{-# LANGUAGE ScopedTypeVariables #-}
-- | Running emitted modules on the backends: one Python, one Julia or one
-- batched torch process per batch of cases, each case's module in its own
-- namespace, and every query's answer read back through
-- "SPLL.TestKit.Answer"'s protocol. Also where the toolchains are found
-- ('findJulia', 'findTorchPython') and how a missing one is reported
-- ('noJulia', 'noTorch').
--
-- Part of @nest-ir:runner@, which @nest-ir:testkit@ re-exports (design
-- @ir-self-contained-test-suite@, S2). The
-- drivers themselves (what each case's queries call) stay with their callers:
-- they are written per kind of case, and this module only needs the module
-- sources and a driver.
--
-- The runtimes (@pythonLib.py@, @pythonLibBatched.py@, @juliaLib.jl@) live in
-- the @nest-ir@ package root; 'runtimeDir' finds that directory from the
-- current one (the package root under @stack test@ of @nest-ir@, the
-- repository root under the frontend's suites).
module SPLL.TestKit.Runner
  ( -- * Toolchains
    runtimeDir
  , findJulia
  , noJulia
  , withJulia
  , juliaTestFlags
  , findTorchPython
  , torchPythonCandidates
  , noTorch
  , runBounded
  , runJulia
    -- * Emitting
  , forcedSource
  , stubTorch
  , stubTorchText
  , qualifyConstructors
  , batchedRefusalReason
    -- * Running a batch
  , answerLookup
  , runModuleBatch
  , runOnTorchWorker
  ) where

import Control.Concurrent.MVar (MVar, newMVar, takeMVar, putMVar)
import Control.Exception (IOException, SomeException, try, evaluate, mask, onException)
import Data.Char (isSpace)
import Data.IORef (newIORef, readIORef, modifyIORef')
import Data.List (intercalate, isPrefixOf)
import Data.Maybe (fromMaybe, mapMaybe)
import Data.Text (Text, pack, unpack, replace)
import System.Directory (getCurrentDirectory, findExecutable, doesFileExist)
import System.Environment (lookupEnv)
import System.Exit (ExitCode(..))
import System.FilePath ((</>))
import System.IO (Handle, hPutStrLn, hFlush, hGetLine, hIsEOF, hSetBuffering, BufferMode(..), openFile, IOMode(..), stderr)
import System.IO.Temp (withSystemTempDirectory)
import System.IO.Unsafe (unsafePerformIO)
import System.Process (createProcess, proc, CreateProcess(std_in, std_out, std_err), StdStream(..), ProcessHandle,
                       terminateProcess, readProcessWithExitCode)
import System.Timeout (timeout)

import SPLL.TrySync (trySync)
import SPLL.IR.Value
import SPLL.IntermediateRepresentation (IRValue)
import SPLL.TestKit.Answer (Answer(..), parseAnswerLine, oneLine)

-- ---------------------------------------------------------------------------
-- Toolchains

-- | The directory holding the runtime libraries: the current directory when
-- it holds @pythonLib.py@ (the @nest-ir@ package root), else its @nest-ir@
-- subdirectory (the repository root, where the frontend's suites run).
-- Absolute. Fails when neither holds it.
runtimeDir :: IO FilePath
runtimeDir = do
  cwd <- getCurrentDirectory
  found <- filterM' (\d -> doesFileExist (d </> "pythonLib.py")) [cwd, cwd </> "nest-ir"]
  case found of
    (d : _) -> return d
    [] -> ioError (userError ("runtimeDir: pythonLib.py is in neither " ++ cwd ++ " nor its nest-ir subdirectory"))
  where
    filterM' p = fmap concat . mapM (\x -> (\b -> [x | b]) <$> p x)

-- | 'Nothing' when no @julia@ is on the PATH; the caller then asks 'noJulia'
-- what to do about it.
findJulia :: IO (Maybe FilePath)
findJulia = findExecutable "julia"

-- | What a Julia check does when 'findJulia' found nothing: @Nothing@ means
-- skip (only when @NEST_SKIP_JULIA=1@ asks for it, noted on stderr),
-- @Just msg@ is the failure to report. As 'noTorch': a run that could not run
-- Julia must not look like one that did.
noJulia :: String -> IO (Maybe String)
noJulia what = do
  skip <- lookupEnv "NEST_SKIP_JULIA"
  if skip == Just "1"
    then do
      hPutStrLn stderr (what ++ ": skipped -- NEST_SKIP_JULIA=1.")
      return Nothing
    else return $ Just $ what ++ ": no julia found on the PATH. Install julia, "
      ++ "or set NEST_SKIP_JULIA=1 to skip Julia checks deliberately."

-- | A check's Julia arm: run it with the julia on the PATH. Without one,
-- raise 'noJulia''s message (which fails a test case or a property), or
-- answer @skipped@ under @NEST_SKIP_JULIA=1@.
withJulia :: String -> a -> (FilePath -> IO a) -> IO a
withJulia what skipped k = findJulia >>= \r -> case r of
  Just julia -> k julia
  Nothing -> noJulia what >>= maybe (return skipped) (ioError . userError)

-- | Flags for every julia process the tests start. Each emitted module is run
-- on a handful of points, so JIT-compiling it through LLVM costs far more than
-- it saves: @--compile=min@ interprets most of it instead and halves the
-- Julia groups' wall time. The arithmetic is the same Float64 either way.
juliaTestFlags :: [String]
juliaTestFlags = ["--compile=min"]

-- | Locate a Python interpreter that can import torch: @NEST_TORCH_PYTHON@, then
-- a conventional venv path under @HOME@, then @python3@. Returns the first whose
-- @import torch@ succeeds.
findTorchPython :: IO (Maybe FilePath)
findTorchPython = torchPythonCandidates >>= firstWithTorch
  where
    firstWithTorch [] = return Nothing
    firstWithTorch (c:cs) = do
      ok <- hasTorch c
      if ok then return (Just c) else firstWithTorch cs
    hasTorch c = do
      res <- timeout torchImportMicros (try (readProcessWithExitCode c ["-c", "import torch"] "")) :: IO (Maybe (Either IOException (ExitCode, String, String)))
      return $ case res of
        Just (Right (ExitSuccess, _, _)) -> True
        _ -> False

-- | Where a torch-enabled python may be, in the order they are tried. Not each exists.
torchPythonCandidates :: IO [FilePath]
torchPythonCandidates = do
  envPy <- lookupEnv "NEST_TORCH_PYTHON"
  home  <- lookupEnv "HOME"
  return $ maybe [] (:[]) envPy
        ++ maybe [] (\h -> [h ++ "/.local/share/nest/torchvenv/bin/python"]) home
        ++ ["python3"]

-- | A python whose import takes longer (2 s here, more from a cold disk) counts as one
-- without torch.
torchImportMicros :: Int
torchImportMicros = 120 * 1000 * 1000

-- | What a torch-dependent check does when 'findTorchPython' found nothing:
-- @Nothing@ means skip (only when @NEST_SKIP_TORCH=1@ asks for it, noted on
-- stderr), @Just msg@ is the failure to report. A missing torch used to be a
-- silent pass, and a garbage-collected venv then hid a real BatchedPython
-- failure behind "green" for days; skipping torch is now an explicit choice.
noTorch :: String -> IO (Maybe String)
noTorch what = do
  skip  <- lookupEnv "NEST_SKIP_TORCH"
  envPy <- lookupEnv "NEST_TORCH_PYTHON"
  if skip == Just "1"
    then do
      hPutStrLn stderr (what ++ ": skipped -- NEST_SKIP_TORCH=1.")
      return Nothing
    else return $ Just $ what ++ ": no torch-enabled python found. "
      ++ maybe "NEST_TORCH_PYTHON is unset; set it to a python that can import torch"
               (\p -> "NEST_TORCH_PYTHON=" ++ p ++ " cannot import torch (a nix GC may have removed its base python)")
               envPy
      ++ ", or set NEST_SKIP_TORCH=1 to skip torch-dependent checks deliberately."

-- | A whole-process bound on top of a driver's per-query alarm: a hang in a
-- module's top level, or in Julia (which has no per-query bound), must still
-- end the batch. Generous, because a batch is many programs.
processTimeoutMicros :: Int
processTimeoutMicros = 300 * 1000 * 1000

runBounded :: String -> [String] -> IO (ExitCode, String, String)
runBounded exe args = do
  r <- timeout processTimeoutMicros (readProcessWithExitCode exe args "")
  return (fromMaybe (ExitFailure 124, "", exe ++ " exceeded " ++ show processTimeoutMicros ++ "us") r)

-- | 'runBounded' for a julia script, with 'juliaTestFlags' and a 64 MB stack. Julia parses
-- on the main thread's stack, and the usual 8 MB overflow at an expression nested about 400
-- deep, which a scene program reaches. It falls back to its old parser then, but only after
-- some 100 s of rendering the overflow, so three such modules in one process ran into its
-- time limit (docs-repo task julia-module-with-deep-nesting-takes-minutes-to-load).
runJulia :: FilePath -> FilePath -> IO (ExitCode, String, String)
runJulia julia script =
  runBounded "sh" (["-c", "ulimit -s 65536 2>/dev/null; exec \"$0\" \"$@\"", julia] ++ juliaTestFlags ++ [script])

-- ---------------------------------------------------------------------------
-- Emitting

-- | Force a codegen result, catching a Haskell-side exception as text. A
-- caller's timeout gets through ('trySync').
forcedSource :: IO [String] -> IO (Either String String)
forcedSource act = do
  r <- trySync (act >>= \ls -> evaluate (length (concat ls)) >> return ls)
  return $ case r of
    Left (e :: SomeException) -> Left (oneLine (show e))
    Right ls -> Right (intercalate "\n" ls)

-- | A scalar Python module with torch's @Module@ stubbed out: the scalar
-- backend never uses torch, and the text-backend drivers run on a python
-- that need not have it.
stubTorch :: String -> String
stubTorch = unpack . stubTorchText . pack

stubTorchText :: Text -> Text
stubTorchText = replace (pack "from torch.nn import Module") (pack "\nclass Module:\n  pass\n")

-- | Prefix every ADT constructor name in a value with @modName.@, so an
-- ADT-valued query point names constructors that live inside the generated
-- module (each Julia program is a module of its own).
qualifyConstructors :: String -> IRValue -> IRValue
qualifyConstructors modName = go
  where
    go (VADT cn fs)          = VADT (modName ++ "." ++ cn) (map go fs)
    go (VTuple a b)          = VTuple (go a) (go b)
    go (VEither (Left a))    = VEither (Left (go a))
    go (VEither (Right b))   = VEither (Right (go b))
    go (VList l)             = VList (goList l)
    go (VTensor sh xs)       = VTensor sh (map go xs)
    go v                     = v
    goList EmptyList         = EmptyList
    goList AnyList           = AnyList
    goList (ListCont x xs)   = ListCont (go x) (goList xs)

-- | A batched refusal, stripped of the program-specific names in it (group
-- names, generated identifiers), so the eligibility table groups refusals by
-- kind: the construct named after "fragment:" where there is one, else the
-- message with every word containing an underscore or a digit, and the
-- function name a message starts with, dropped.
batchedRefusalReason :: String -> String
batchedRefusalReason msg0 = take 90 $ case breakOn "outside the tensor fragment: " msg of
  Just rest -> "outside the tensor fragment: " ++ clause rest
  Nothing -> clause (unwords (filter generic (words msg)))
  where
    -- The kind of refusal, not its instance: up to a parenthesised detail
    -- (the offending constant) or the next sentence.
    clause = trim . upTo
    upTo (ch : rest)
      | ch `elem` "(.;" = []
      | ch == ':', take 1 rest == " " = []
      | ch == ' ', "CallStack" `isPrefixOf` rest = []
      | otherwise = ch : upTo rest
    upTo [] = []
    trim = reverse . dropWhile isSpace . reverse . dropWhile isSpace
    msg = dropPrefix "batched PyTorch codegen: " $ dropPrefix "batched mode: " $ (map (\ch -> if ch == '\n' then ' ' else ch) msg0)
    dropPrefix pre s = if pre `isPrefixOf` s then drop (length pre) s else s
    breakOn pat s
      | null s = Nothing
      | pat `isPrefixOf` s = Just (drop (length pat) s)
      | otherwise = breakOn pat (tail s)
    generic w = not (any (`elem` "_0123456789'") w)

-- ---------------------------------------------------------------------------
-- Running a batch

-- | The answer a driver's output gives query @j@ of case @i@. A module that
-- did not load (an @L@ line) answers every one of its queries with that, not
-- with the error each call then meets (a Julia module that failed to
-- @include@ still runs every query line, each raising @UndefVarError@). A
-- query with no line (the process died or timed out before it) is 'Raised'
-- with @why@, the process's own stderr tail.
answerLookup :: String -> String -> [String] -> Int -> Int -> Answer
answerLookup backend why outLines i j =
  case [ a | (i', Nothing, a) <- parsed, i' == i ] of
    (a : _) -> a
    [] -> case [ a | (i', Just j', a) <- parsed, i' == i, j' == j ] of
      (a : _) -> a
      [] -> Raised ("no answer from the " ++ backend ++ " process; stderr: " ++ why)
  where parsed = mapMaybe parseAnswerLine outLines

-- | Run one batch through one text-backend process. Each case's module
-- source (@Left@: codegen threw, with why) is written to a file of its own,
-- named by the case's position in the list; the driver is given the project
-- directory and @(position, path)@ of every case that emitted, loads each in
-- a namespace of its own, and prints 'SPLL.TestKit.Answer.parseAnswerLine'
-- lines indexed by position. The result answers query @j@ of case @i@ (a case
-- whose codegen threw answers @Raised "codegen threw: ..."@).
runModuleBatch :: String                                   -- ^ the backend's name, for messages
               -> String                                   -- ^ module file extension
               -> (FilePath -> [(Int, FilePath)] -> String) -- ^ the driver
               -> (FilePath -> IO (String, String))         -- ^ run the driver file: stdout, stderr
               -> [Either String String]
               -> IO (Int -> Int -> Answer)
runModuleBatch backend ext driver run sources = withSystemTempDirectory ("nest-" ++ backend) $ \dir -> do
  projectDir <- runtimeDir
  let files = [ (i, dir </> ("prog" ++ show i ++ ext), s) | (i, Right s) <- zip [0 :: Int ..] sources ]
  sequence_ [ writeFile f s | (_, f, s) <- files ]
  let driverPath = dir </> ("driver" ++ ext)
  writeFile driverPath (driver projectDir [ (i, f) | (i, f, _) <- files ])
  (out, err) <- run driverPath
  let look = answerLookup backend (oneLine (reverse (take 400 (reverse err)))) (lines out)
  -- Forced here: the files are gone once this returns.
  _ <- evaluate (length out + length err)
  return $ \i j -> case drop i sources of
    (Left e : _) -> Raised ("codegen threw: " ++ e)
    _ -> look i j

-- | One long-lived torch process runs every batched driver of the test
-- process, so torch is imported once rather than once per batch (it takes
-- ~2 s, which twenty batches would add to a property's budget). The worker
-- reads a driver path per line, runs it in a fresh namespace and ends its
-- output with @\@\@DONE@. A worker that dies or overruns
-- 'workerTimeoutMicros' is killed, and the next call starts a fresh one.
data TorchWorker = TorchWorker Handle Handle ProcessHandle

{-# NOINLINE torchWorker #-}
torchWorker :: MVar (Maybe (FilePath, TorchWorker))
torchWorker = unsafePerformIO (newMVar Nothing)

workerTimeoutMicros :: Int
workerTimeoutMicros = 300 * 1000 * 1000

-- | Run a driver file on the shared torch worker of python @py@: the
-- driver's output and, when the worker failed, why. A driver that raises at
-- its top level prints a @W message@ line. A caller's asynchronous exception
-- (an enclosing 'timeout') goes through, after the worker, left mid-batch, is
-- stopped and dropped from the cache.
runOnTorchWorker :: FilePath -> FilePath -> FilePath -> IO (String, String)
runOnTorchWorker py projectDir driverPath = mask $ \restore -> do
  -- Not 'modifyMVar': on an exception it would put the old worker back.
  cur <- takeMVar torchWorker
  let dropCache = putMVar torchWorker Nothing
  w@(TorchWorker hin hout _) <- flip onException dropCache $ case cur of
    Just (py', w) | py' == py -> return w
    _ -> do
      mapM_ (stopWorker . snd) cur
      startWorker
  acc <- newIORef []
  let readUntilDone = do
        eof <- hIsEOF hout
        if eof then return False else do
          l <- hGetLine hout
          if l == "@@DONE" then return True else modifyIORef' acc (l :) >> readUntilDone
  r <- trySync (restore (timeout workerTimeoutMicros (hPutStrLn hin driverPath >> hFlush hin >> readUntilDone)))
         `onException` (stopWorker w >> dropCache)
  out <- unlines . reverse <$> readIORef acc
  let failed why = stopWorker w >> return (Nothing, why)
  (keep, why) <- case r of
    Right (Just True) -> return (Just (py, w), "")
    Right (Just False) -> failed "the torch worker exited"
    Right Nothing -> failed ("the torch worker exceeded " ++ show workerTimeoutMicros ++ "us")
    Left e -> failed ("the torch worker failed: " ++ show e)
  putMVar torchWorker keep
  return (out, why)
  where
    startWorker = do
      devNull <- openFile "/dev/null" WriteMode
      (Just hin, Just hout, _, ph) <- createProcess (proc py ["-u", "-c", workerScript])
        { std_in = CreatePipe, std_out = CreatePipe, std_err = UseHandle devNull }
      hSetBuffering hin LineBuffering
      return (TorchWorker hin hout ph)
    stopWorker (TorchWorker _ _ ph) = terminateProcess ph
    workerScript = unlines
      [ "import sys"
      , "sys.path.insert(0, " ++ show projectDir ++ ")"
      , "import torch, pythonLibBatched"
      , "for _line in sys.stdin:"
      , "    _path = _line.rstrip('\\n')"
      , "    try:"
      , "        exec(compile(open(_path).read(), _path, 'exec'), {'__name__': '__irfuzz_batch__'})"
      , "    except BaseException as _e:"
      , "        sys.stdout.write('W ' + (type(_e).__name__ + ': ' + str(_e)).replace('\\n', ' ')[:400] + '\\n')"
      , "    sys.stdout.write('@@DONE\\n'); sys.stdout.flush()"
      ]

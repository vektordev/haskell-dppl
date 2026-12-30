{-# LANGUAGE BangPatterns #-}
-- | Test impact analysis for the corpus sweeps (docs-repo task
-- emitted-code-test-impact-analysis, method (1) of design test-speedup).
--
-- A corpus check's verdict is a pure function of what it consumes: the
-- artifact the compiler emitted for the program (generated Python or Julia
-- text, or the optimized 'IREnv' an interpreter check walks), the program's
-- @.tst@ rows, the runtime that evaluates the artifact, and the harness code
-- itself. If none of that changed since the check last passed, re-executing
-- it cannot change the verdict. Each check therefore hashes what it consumes
-- into a key, and only executes when that key is not the one recorded for its
-- (check, program) slot in the manifest of passes.
--
-- * The key is computed from the emitted artifact, so the program is
--   compiled unless its digest is in the persistent compile-digest cache
--   ("CompileStore"), and a compile that fails has no key and simply runs
--   (and fails).
-- * A skipped check still appears in the tasty tree and passes, labelled
--   @skipped: unchanged since <commit>@; 'flushManifest' prints a summary line
--   per check ("End2End.Interpreter: 412 unchanged, 9 run") so a skip never reads
--   as a fresh pass.
-- * The manifest is per checkout (@.stack-work/nest-impact-manifest@, so each
--   worktree has its own), never committed. It maps a slot to the keys of its
--   last 'keptKeys' passes, most recent first, so a revert or a branch switch
--   back hits on the key the slot passed with before the detour. A hit makes
--   its key the most recent; a pass under a new key pushes out the oldest. A
--   run filtered with @-p@ leaves every other slot alone.
-- * @NEST_FULL_TESTS=1@ ignores the manifest for lookups, executes every
--   check, and overwrites the slot of every check that passes. A missing or
--   unreadable manifest is an empty one, i.e. a full run.
--
-- What goes into a key is decided per check at its call site (End2EndTesting),
-- from the fingerprints here: 'harnessFingerprint' (the harness sources, the
-- backstop for a change to a check's logic), 'interpreterFingerprint' (M1: the
-- source of every module in the interpreter's import closure),
-- 'pythonFingerprint', 'juliaFingerprint' and 'torchFingerprint' (the runtime
-- library file and the language version), and 'sourcesFingerprint' (the
-- module of a sweep defined outside the harness). A check is a QuickCheck
-- property ('cachedProperty'), a batch sharing one process ('cachedBatch'), or
-- an HUnit action ('cachedAction').
--
-- Since S6 of design ir-self-contained-test-suite the interpreter is the
-- corpus's only oracle: no corpus check runs a backend, except the live
-- agreement sweep ("LiveAgreement"), whose per-item batches are
-- 'cachedItems'. There is no certification gate any more.
module ImpactManifest
  ( Manifest
  , openManifest
  , flushManifest
  , writeManifest
  , manifestFile
  , fullTestsRequested
  , cachedProperty
  , cachedBatch
  , cachedAction
  , hasPass
  , cachedItems
  , manifestStats
  , hashKey
  , harnessFingerprint
  , sourcesFingerprint
  , interpreterFingerprint
  , interpreterClosure
  , pythonFingerprint
  , juliaFingerprint
  , torchFingerprint
  ) where

import qualified Crypto.Hash.SHA256 as SHA256
import qualified Data.ByteString as BS
import qualified Data.Map.Strict as Map
import qualified Data.Text as T
import qualified Data.Text.Encoding as TE
import Control.Concurrent.MVar (MVar, newMVar, modifyMVar, modifyMVar_, readMVar)
import Control.Exception (SomeException, evaluate, try)
import Control.Monad (forM, when, unless)
import Data.Char (isSpace)
import Data.List (intercalate)
import Data.Maybe (isJust)
import System.Directory (createDirectoryIfMissing, doesFileExist, renameFile)
import System.Environment (lookupEnv)
import System.Exit (ExitCode(..))
import System.FilePath ((</>), takeDirectory)
import System.IO (hPutStrLn, stderr)
import System.Info (compilerVersion)
import Data.Version (showVersion)
import System.Process (readProcessWithExitCode)
import SPLL.TestKit.Runner (runtimeDir)
import SourceFingerprints (interpreterClosureFiles, interpreterSourceHashes, harnessSourceHashes)
import Test.QuickCheck (Property, ioProperty, label, property)
import Test.QuickCheck.Property (callback, Callback(PostTest), CallbackKind(NotCounterexample), ok, expect)

-- | The passes recorded by earlier runs, plus what this run adds to them.
data Manifest = Manifest
  { mFile   :: FilePath
  , mFull   :: Bool                                 -- ^ NEST_FULL_TESTS: never skip
  , mCommit :: String                               -- ^ HEAD of the checkout, for the log
  , mOld    :: Map.Map String [(String, String)]    -- ^ slot -> [(key, commit)], most recent first, as loaded
  , mNew    :: MVar (Map.Map String (String, String))   -- ^ slots passed or hit this run
  , mStats  :: MVar (Map.Map String (Int, Int))     -- ^ check -> (executed, skipped)
  , mHarness, mInterpreter, mPython, mJulia :: IO String  -- ^ fingerprints, each computed once
  , mSources :: MVar (Map.Map [FilePath] String)     -- ^ 'sourcesFingerprint', per file list
  }

-- | Where the default manifest lives, relative to the package root (the test
-- binary's working directory under @stack test@).
manifestFile :: FilePath
manifestFile = ".stack-work" </> "nest-impact-manifest"

-- | v2 holds up to 'keptKeys' rows per slot, most recent first. A v1 file
-- (one row per slot, the same row format) is read as one key per slot.
manifestHeader :: String
manifestHeader = "nest-impact-manifest v2"

acceptedHeaders :: [String]
acceptedHeaders = [manifestHeader, "nest-impact-manifest v1"]

-- | How many passing keys a slot keeps.
keptKeys :: Int
keptKeys = 3

fullTestsRequested :: IO Bool
fullTestsRequested = (`elem` [Just "1", Just "true", Just "yes"]) <$> lookupEnv "NEST_FULL_TESTS"

-- | Load a manifest file. Missing or malformed means empty; @full@ disables
-- lookups (every check executes) but passes are still recorded.
openManifest :: FilePath -> Bool -> IO Manifest
openManifest file full = do
  exists <- doesFileExist file
  old <- if not exists then return Map.empty else do
    r <- try (readFile file >>= \s -> evaluate (length s) >> return s) :: IO (Either SomeException String)
    case r of
      Right s | (h : rows) <- lines s, h `elem` acceptedHeaders
              , Just entries <- mapM parseRow rows ->
                -- rows of a slot are in recency order; keep it
                return (Map.map (take keptKeys) (Map.fromListWith (flip (++)) [ (slot, [e]) | (slot, e) <- entries ]))
      _ -> do
        hPutStrLn stderr ("impact analysis: ignoring unreadable manifest " ++ file ++ " (full run)")
        return Map.empty
  commit <- headCommit
  newVar <- newMVar Map.empty
  statsVar <- newMVar Map.empty
  harness <- once' computeHarness
  interp <- once' computeInterpreter
  py <- once' computePython
  jl <- once' computeJulia
  sources <- newMVar Map.empty
  return Manifest { mFile = file, mFull = full, mCommit = commit, mOld = old
                  , mNew = newVar, mStats = statsVar
                  , mHarness = harness, mInterpreter = interp, mPython = py, mJulia = jl
                  , mSources = sources }
  where
    parseRow row = case splitTabs row of
      [slot, key, commit] | not (null slot), length key == 64 -> Just (slot, (key, commit))
      _ -> Nothing
    splitTabs s = case break (== '\t') s of
      (a, [])       -> [a]
      (a, _ : rest) -> a : splitTabs rest

headCommit :: IO String
headCommit = do
  r <- try (readProcessWithExitCode "git" ["rev-parse", "--short", "HEAD"] "") :: IO (Either SomeException (ExitCode, String, String))
  return $ case r of
    Right (ExitSuccess, out, _) | not (null (trim out)) -> trim out
    _ -> "unknown"

-- | Write this run's passes and hits back (each the most recent key of its
-- slot, over the loaded ones), then print one summary line per cached check. A no-op when no
-- cached check ran. Call once, after the test tree has finished.
flushManifest :: Manifest -> IO ()
flushManifest m = do
  stats <- readMVar (mStats m)
  unless (Map.null stats) $ do
    writeManifest m
    let line (check, (ran, skipped)) = check ++ ": " ++ show skipped ++ " unchanged, " ++ show ran ++ " run"
        mode = if mFull m then " (NEST_FULL_TESTS: nothing skipped)" else ""
    putStrLn ("Impact analysis" ++ mode ++ " -- " ++ intercalate "; " (map line (Map.toList stats)))

-- | 'flushManifest' without the summary line.
writeManifest :: Manifest -> IO ()
writeManifest m = do
  new <- readMVar (mNew m)
  let merged = Map.foldrWithKey promote (mOld m) new
      promote slot e@(key, _) = Map.alter (\old -> Just (take keptKeys (e : filter ((/= key) . fst) (concat old)))) slot
      tmp = mFile m ++ ".tmp"
      body = unlines (manifestHeader : [ intercalate "\t" [slot, key, commit] | (slot, es) <- Map.toList merged, (key, commit) <- es ])
  r <- try (do createDirectoryIfMissing True (takeDirectory (mFile m))
               writeFile tmp body
               renameFile tmp (mFile m)) :: IO (Either SomeException ())
  either (\e -> hPutStrLn stderr ("impact analysis: could not write " ++ mFile m ++ ": " ++ show e)) return r

-- | Per check: (executed, skipped).
manifestStats :: Manifest -> IO (Map.Map String (Int, Int))
manifestStats = readMVar . mStats

slotOf :: String -> String -> String
slotOf check prog = check ++ "/" ++ prog

-- | The commit a slot passed at under this key, if it did (under any of the
-- keys the slot keeps).
lookupPass :: Manifest -> String -> String -> String -> Maybe String
lookupPass m check prog key
  | mFull m = Nothing
  | otherwise = lookup key (Map.findWithDefault [] (slotOf check prog) (mOld m))

-- | Whether there is a recorded pass a key of this check could hit. Where there is
-- none, a caller can make the key and run the check in one go.
hasPass :: Manifest -> String -> String -> Bool
hasPass m check prog = not (mFull m) && Map.member (slotOf check prog) (mOld m)

-- | 'lookupPass', and on a hit make the key the slot's most recent, so the
-- keys a slot keeps are the ones it was last checked under.
hitPass :: Manifest -> String -> String -> Maybe String -> IO (Maybe String)
hitPass m check prog mk = case mk >>= \key -> (,) key <$> lookupPass m check prog key of
  Nothing -> return Nothing
  Just (key, commit) -> do
    update (mNew m) (Map.insert (slotOf check prog) (key, commit))
    return (Just commit)

recordPass :: Manifest -> String -> String -> String -> IO ()
recordPass m check prog key = update (mNew m) (Map.insert (slotOf check prog) (key, mCommit m))

bump :: Manifest -> String -> Int -> Int -> IO ()
bump m check ran skipped = update (mStats m) (Map.insertWith add check (ran, skipped))
  where add (a, b) (c, d) = let !x = a + c; !y = b + d in (x, y)

-- | Every test thread updates these tables. The new table is evaluated
-- before the lock is released: an 'atomicModifyIORef'' here would install
-- each update as a thunk over the previous one for several threads to force
-- at once, which is the shape that deadlocked the fuzz tier (docs-repo task
-- fuzz-tier-blackhole-deadlock-at-property-start, docs/testing.md).
update :: MVar (Map.Map String v) -> (Map.Map String v -> Map.Map String v) -> IO ()
update var f = modifyMVar_ var (\mp -> evaluate (f mp))

-- | Evaluate a key, treating an exception (a compile that crashes while
-- rendering) like an absent key: the check then executes and reports it.
forceKey :: IO (Maybe String) -> IO (Maybe String)
forceKey mk = do
  r <- try (mk >>= \k -> evaluate (maybe () (\s -> length s `seq` ()) k) >> return k) :: IO (Either SomeException (Maybe String))
  return (either (const Nothing) id r)

-- | One check on one program. @mkKey@ yields 'Nothing' when there is nothing to
-- key on (the compile failed), in which case the check always executes. On a
-- hit the check passes without executing; on a miss it executes, and its key
-- is recorded once it passes.
cachedProperty :: Manifest -> String -> String -> IO (Maybe String) -> Property -> Property
cachedProperty m check prog mkKey prop = ioProperty $ do
  mk <- forceKey mkKey
  hit <- hitPass m check prog mk
  case hit of
    Just commit -> do
      bump m check 0 1
      return (label ("skipped: unchanged since " ++ commit) (property True))
    Nothing -> do
      bump m check 1 0
      return $ case mk of
        Nothing  -> prop
        Just key -> callback (PostTest NotCounterexample (\_ res ->
                      when (ok res == Just True && expect res) (recordPass m check prog key))) prop

-- | One check over a batch of programs that share a process (the Julia
-- shards). Programs whose key hits are dropped from the batch; the rest run
-- together and are all recorded if the batch passes (a failing batch records
-- none, since the failure cannot be attributed). An all-hit batch never
-- starts the process.
cachedBatch :: Manifest -> String -> [(String, IO (Maybe String), a)] -> ([a] -> Property) -> Property
cachedBatch m check items runBatch = ioProperty $ do
  keyed <- forM items $ \(prog, mkKey, x) -> do
    k <- forceKey mkKey
    h <- hitPass m check prog k
    return (prog, k, x, isJust h)
  let todo = [ (prog, k, x) | (prog, k, x, False) <- keyed ]
      skipped = length keyed - length todo
  bump m check (length todo) skipped
  if null todo
    then return (label ("skipped: all " ++ show skipped ++ " unchanged") (property True))
    else return $ callback (PostTest NotCounterexample (\_ res ->
           when (ok res == Just True && expect res)
             (mapM_ (\(prog, k, _) -> maybe (return ()) (recordPass m check prog) k) todo)))
         (runBatch [ x | (_, _, x) <- todo ])

-- | One check on one program whose test is an action rather than a QuickCheck
-- property (an HUnit assertion, which fails by throwing). On a hit the action
-- is not run and the answer is @Left commit@ (the commit the key passed at);
-- on a miss it runs, and its key is recorded once it returns without throwing.
cachedAction :: Manifest -> String -> String -> IO (Maybe String) -> IO a -> IO (Either String a)
cachedAction m check prog mkKey act = do
  mk <- forceKey mkKey
  hit <- hitPass m check prog mk
  case hit of
    Just commit -> do
      bump m check 0 1
      return (Left commit)
    Nothing -> do
      bump m check 1 0
      r <- act
      maybe (return ()) (recordPass m check prog) mk
      return (Right r)

-- | A batch checked item by item (the live agreement sweep's chunks): the
-- items whose key hits are skipped, the rest are handed to @run@, which
-- answers per item (in order) whether it passed, and each item that passed
-- has its key recorded. Answers the number skipped and @run@'s result; with
-- every item skipped, @run@ is not called (its answer is then @none@).
cachedItems :: Manifest -> String -> [(String, IO (Maybe String), a)] -> r -> ([a] -> IO ([Bool], r)) -> IO (Int, r)
cachedItems m check items none run = do
  keyed <- forM items $ \(prog, mkKey, x) -> do
    k <- forceKey mkKey
    h <- hitPass m check prog k
    return (prog, k, x, isJust h)
  let todo = [ (prog, k, x) | (prog, k, x, False) <- keyed ]
      skipped = length keyed - length todo
  bump m check (length todo) skipped
  if null todo then return (skipped, none) else do
    (passed, r) <- run [ x | (_, _, x) <- todo ]
    sequence_ [ recordPass m check prog k | ((prog, Just k, _), True) <- zip todo passed ]
    return (skipped, r)

-- | SHA-256 (hex) of the parts, NUL-separated so part boundaries are
-- unambiguous.
hashKey :: [String] -> String
hashKey parts = hex (SHA256.hash (TE.encodeUtf8 (T.pack (intercalate "\0" parts))))

hex :: BS.ByteString -> String
hex = concatMap byte . BS.unpack
  where byte w = [digits !! fromIntegral (w `div` 16), digits !! fromIntegral (w `mod` 16)]
        digits = "0123456789abcdef"

fileHash :: FilePath -> IO String
fileHash path = do
  r <- try (BS.readFile path) :: IO (Either SomeException BS.ByteString)
  return $ either (const ("missing:" ++ path)) (\bs -> path ++ ":" ++ hex (SHA256.hash bs)) r

-- | An action that runs @act@ the first time it is asked, however many
-- threads ask at once (they wait on the lock), and answers the fully
-- evaluated result from then on.
once' :: IO String -> IO (IO String)
once' act = do
  cell <- newMVar Nothing
  return $ modifyMVar cell $ \c -> case c of
    Just v  -> return (c, v)
    Nothing -> do
      v <- act
      _ <- evaluate (length v)
      return (Just v, v)

-- | The harness: the test modules a corpus check's logic lives in. Any edit to
-- them invalidates every cached check -- the backstop for a change to a
-- check's logic that its per-check version constant was not bumped for. The
-- sources are hashed when the test binary is compiled ("SourceFingerprints").
harnessFingerprint :: Manifest -> IO String
harnessFingerprint = mHarness

computeHarness :: IO String
computeHarness = return (hashKey ("harness" : map renderHash harnessSourceHashes))

-- | A source file's entry in a fingerprint: its path and hash, or a marker
-- for a file that was missing.
renderHash :: (FilePath, Maybe String) -> String
renderHash (path, Just h) = path ++ ":" ++ h
renderHash (path, Nothing) = "missing:" ++ path

-- | The source of further test modules a check's logic lives in, beyond the
-- harness ('harnessFingerprint'): a sweep defined outside "End2EndTesting"
-- ("TestCorpus", "TestKnownIssues", "TestRewrites") adds its own module, so an
-- edit to it reruns that sweep and nothing else. Hashed once per list.
sourcesFingerprint :: Manifest -> [FilePath] -> IO String
sourcesFingerprint m files = modifyMVar (mSources m) $ \cache -> case Map.lookup files cache of
  Just v -> return (cache, v)
  Nothing -> do
    hs <- mapM fileHash files
    let !v = hashKey ("sources" : hs)
    return (Map.insert files v cache, v)

-- | Every @src/@ and @nest-ir/src/@ module in the import closure of
-- "IRInterpreter", "MockNN" (whose 'MockNN.programMockOracle' is the neural
-- oracle the @run*C@ entry points inject into the interpreter) and
-- "SPLL.RunCompiled" (the @run*C@ entry points the checks call). M1 of the
-- task: any change to them invalidates every interpreter-run check. The
-- compiler is outside it: its output, which the key already contains, is all
-- of it an interpreter check consumes. Read off the import lines when the test
-- binary is compiled ("SourceFingerprints"), so a new import is picked up
-- without a hand-kept list going stale.
interpreterClosure :: [FilePath]
interpreterClosure = interpreterClosureFiles

-- | The interpreter's sources (see 'interpreterClosure'), the snapshot that
-- fixes its library versions, and the GHC version.
interpreterFingerprint :: Manifest -> IO String
interpreterFingerprint = mInterpreter

computeInterpreter :: IO String
computeInterpreter = return (hashKey ("interpreter" : showVersion compilerVersion : map renderHash interpreterSourceHashes))

-- | @pythonLib.py@ and the @python3@ the harness runs.
pythonFingerprint :: Manifest -> IO String
pythonFingerprint = mPython

computePython :: IO String
computePython = do
  rt <- runtimeDir
  lib <- fileHash (rt </> "pythonLib.py")
  ver <- versionOf "python3" ["-c", "import sys; print(sys.executable, sys.version)"]
  return (hashKey ["python", lib, ver])

-- | @juliaLib.jl@ and the @julia@ the harness runs.
juliaFingerprint :: Manifest -> IO String
juliaFingerprint = mJulia

computeJulia :: IO String
computeJulia = do
  rt <- runtimeDir
  lib <- fileHash (rt </> "juliaLib.jl")
  ver <- versionOf "julia" ["--version"]
  return (hashKey ["julia", lib, ver])

-- | @pythonLibBatched.py@ and the torch-enabled python at @py@ (its path, the
-- Python version and torch's), for the batched-backend checks. Computed by the
-- caller once per tree build, since the python is found there.
torchFingerprint :: FilePath -> IO String
torchFingerprint py = do
  rt <- runtimeDir
  lib <- fileHash (rt </> "pythonLibBatched.py")
  ver <- versionOf py ["-c", "import sys, torch; print(sys.executable, sys.version, torch.__version__)"]
  return (hashKey ["torch", lib, ver])

-- | A tool's version output; an absent tool gets a fixed marker (its checks
-- fail anyway, and are not recorded).
versionOf :: FilePath -> [String] -> IO String
versionOf tool args = do
  r <- try (readProcessWithExitCode tool args "") :: IO (Either SomeException (ExitCode, String, String))
  return $ case r of
    Right (ExitSuccess, out, _) -> trim out
    _ -> "unavailable:" ++ tool

trim :: String -> String
trim = reverse . dropWhile isSpace . reverse . dropWhile isSpace

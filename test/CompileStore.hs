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
  , compileDigestOk
  , keyedCompile
  , flushCompileRegistry
  , verifyCompileRegistry
  , okDigest
  , compileDigestCacheFile
  , newCompileRegistryAt
  , writeCompileCache
  , compileCacheStats
  , keptFingerprints
  ) where

import Control.Concurrent.MVar (MVar, modifyMVar, modifyMVar_, newEmptyMVar, newMVar, putMVar, readMVar)
import Control.Exception (SomeException, evaluate, mask, throwIO, try)
import Control.Monad (unless)
import Data.IORef (IORef, newIORef, readIORef, writeIORef)
import Data.List (intercalate)
import qualified Data.Map as Map
import System.Directory (createDirectoryIfMissing, doesFileExist, renameFile)
import System.Environment (lookupEnv)
import System.Exit (ExitCode(..), exitWith)
import System.FilePath ((</>), takeDirectory)
import System.IO (hPutStrLn, stderr)
import System.Mem.Weak (Weak, deRefWeak, mkWeakPtr)
import Test.QuickCheck (Property, ioProperty)

import SPLL.Prelude (compile)
import SPLL.CompilerConfig (CompilerConfig)
import SPLL.IRTypeCheck (CheckedIR)
import SPLL.Lang.Types (Program, CompilerError)
import ImpactManifest (hashKey)
import CompilerFingerprint (compilerSourceFingerprint)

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
  (MVar (Map.Map (String, String) (MVar (Maybe (Bool, String)))))
  DigestCache

-- | The persistent compile-digest cache (prototype, branch
-- proto-compile-digest-cache): per (compiler fingerprint, configuration,
-- program) the digest 'compileDigest' computes, so that a check impact
-- analysis is going to skip need not compile at all when nothing the compile
-- reads has changed since the digest was recorded.
--
-- What a compile reads: the compiler ('compilerSourceFingerprint': every module of
-- @src/@ and @nest-ir/src/@, both @package.yaml@s, @stack.yaml@ and its lock,
-- the GHC version, hashed when this binary was compiled, so it names the
-- compiler the binary links and not the sources on disk), the configuration (its 'Show') and the program (the
-- 'Show' of the parsed 'Program' handed to 'compile', source spans
-- included). The compile is pure (no @unsafePerformIO@, no environment read
-- in either package's source), so nothing else enters it.
--
-- The file holds the entries of the last 'keptFingerprints' compilers, so
-- switching back to a compiler seen recently (a branch, a reverted edit) hits
-- again; the oldest is dropped. Each binary has its own file, since the two may run at
-- once and each writes its file back whole.
data DigestCache = DigestCache
  { dcFile        :: FilePath
  , dcFingerprint :: String
  , dcLookup      :: Bool                                   -- ^ off under NEST_FULL_TESTS
  , dcVerify      :: Bool                                   -- ^ NEST_VERIFY_COMPILE_CACHE: compile on a hit too, and compare
  , dcOld         :: Map.Map String (Bool, String)          -- ^ as loaded, this compiler's
  , dcOthers      :: [(String, Map.Map String (Bool, String))]  -- ^ as loaded, earlier compilers', most recent first
  , dcWasLatest   :: Bool                                   -- ^ this compiler was the file's most recent
  , dcNew         :: MVar (Map.Map String (Bool, String))   -- ^ computed this run
  , dcStats       :: MVar (Int, Int)                        -- ^ hits, misses
  , dcMismatches  :: MVar [String]
  }

-- | Beside the impact manifest, one per binary (the suffix tells them apart).
compileDigestCacheFile :: String -> FilePath
compileDigestCacheFile suffix = ".stack-work" </> ("nest-compile-digest-cache" ++ suffix)

cacheHeader :: String
cacheHeader = "nest-compile-digest-cache v2"

-- | How many compilers' entries the file keeps.
keptFingerprints :: Int
keptFingerprints = 3

-- | A registry whose digests persist in @file@ ('DigestCache'), for the
-- compiler this binary was built from.
newCompileRegistry :: FilePath -> IO CompileRegistry
newCompileRegistry = newCompileRegistryAt compilerSourceFingerprint

-- | 'newCompileRegistry' under a given compiler fingerprint (the cache's own
-- tests stand in several compilers this way).
newCompileRegistryAt :: String -> FilePath -> IO CompileRegistry
newCompileRegistryAt fp file = do
  full <- envFlag "NEST_FULL_TESTS"
  verify <- envFlag "NEST_VERIFY_COMPILE_CACHE"
  exists <- doesFileExist file
  loaded <- if not exists then return [] else do
    r <- try (readFile file >>= \s -> evaluate (length s) >> return s) :: IO (Either SomeException String)
    return $ case r of
      Right s | (h : order : rows) <- lines s, h == cacheHeader
              , ("fingerprints" : fps) <- splitOn order
              , Just es <- mapM parseRow rows ->
                  [ (f, Map.fromList [ (k, v) | (f', k, v) <- es, f' == f ]) | f <- fps ]
      _ -> []
  let old = maybe Map.empty id (lookup fp loaded)
      others = [ e | e@(f, _) <- loaded, f /= fp ]
      wasLatest = map fst (take 1 loaded) == [fp]
  cache <- DigestCache file fp (not full) verify old others wasLatest <$> newMVar Map.empty <*> newMVar (0, 0) <*> newMVar []
  CompileRegistry <$> newMVar Map.empty <*> newMVar Map.empty <*> pure cache
  where
    parseRow row = case splitOn row of
      [f, k, ok, d] | ok `elem` ["R", "L"], length d == 64 -> Just (f, k, (ok == "R", d))
      _ -> Nothing

splitOn :: String -> [String]
splitOn s = case break (== '\t') s of
  (a, []) -> [a]
  (a, _ : rest) -> a : splitOn rest

envFlag :: String -> IO Bool
envFlag v = (`elem` [Just "1", Just "true", Just "yes"]) <$> lookupEnv v

-- | Write the cache back: this compiler's entries (this run's over the loaded
-- ones) first, then those of the most recent earlier compilers, up to
-- 'keptFingerprints' in all. A no-op when this run computed nothing and this
-- compiler is already the file's most recent (a run that only hit still
-- makes its compiler the most recent, so it is the last to be dropped).
writeCompileCache :: CompileRegistry -> IO ()
writeCompileCache (CompileRegistry _ _ dc) = do
  new <- readMVar (dcNew dc)
  unless (Map.null new && dcWasLatest dc) $ do
    let kept = take keptFingerprints ((dcFingerprint dc, Map.union new (dcOld dc)) : dcOthers dc)
        tmp = dcFile dc ++ ".tmp"
        body = unlines (cacheHeader : intercalate "\t" ("fingerprints" : map fst kept)
                        : [ intercalate "\t" [f, k, if ok then "R" else "L", d] | (f, m) <- kept, (k, (ok, d)) <- Map.toList m ])
    r <- try (do createDirectoryIfMissing True (takeDirectory (dcFile dc))
                 writeFile tmp body
                 renameFile tmp (dcFile dc)) :: IO (Either SomeException ())
    either (\e -> hPutStrLn stderr ("compile digest cache: could not write " ++ dcFile dc ++ ": " ++ show e)) return r

-- | This run's (hits, misses).
compileCacheStats :: CompileRegistry -> IO (Int, Int)
compileCacheStats (CompileRegistry _ _ dc) = readMVar (dcStats dc)

-- | Write the cache back (this run's entries over the loaded ones) and print
-- its summary line, with the mismatch count under NEST_VERIFY_COMPILE_CACHE
-- ('verifyCompileRegistry' fails the run on one).
flushCompileRegistry :: CompileRegistry -> IO ()
flushCompileRegistry reg@(CompileRegistry _ _ dc) = do
  writeCompileCache reg
  (hits, misses) <- readMVar (dcStats dc)
  bad <- readMVar (dcMismatches dc)
  unless (hits + misses == 0) $
    putStrLn ("Compile digest cache -- " ++ show hits ++ " hits, " ++ show misses ++ " misses"
              ++ (if dcLookup dc then "" else " (NEST_FULL_TESTS: not read)")
              ++ (if dcVerify dc then " (NEST_VERIFY_COMPILE_CACHE: " ++ show (length bad) ++ " mismatches)" else ""))

-- | Under NEST_VERIFY_COMPILE_CACHE, fail the run (exit code 3) when a cached
-- digest differed from a fresh compile's: the cache key misses an input. Call
-- it last, after every other finaliser.
verifyCompileRegistry :: CompileRegistry -> IO ()
verifyCompileRegistry (CompileRegistry _ _ dc) = do
  bad <- readMVar (dcMismatches dc)
  unless (null bad) $ do
    hPutStrLn stderr (unlines ("COMPILE DIGEST CACHE MISMATCH: a cached digest differs from a fresh compile's (the cache key misses an input):" : map ("  " ++) bad))
    exitWith (ExitFailure 3)

-- | The registry's store for a configuration, made on first request.
-- Configurations are told apart by their 'Show'.
registryStore :: CompileRegistry -> CompilerConfig -> IO CompileStore
registryStore (CompileRegistry stores _ _) conf = modifyMVar stores $ \m ->
  case Map.lookup (show conf) m of
    Just st -> return (m, st)
    Nothing -> do
      st <- newCompileStore conf
      return (Map.insert (show conf) st m, st)

-- | The digest of the program's compile under the configuration: the hash of
-- the compile as shown, a refusal included. Computed once and remembered for
-- the run, and read from the persistent cache ('DigestCache') when the
-- compiler, the configuration and the program are those it was recorded for.
compileDigest :: CompileRegistry -> CompilerConfig -> String -> Program -> IO String
compileDigest reg conf name prog = snd <$> digestOf reg Nothing conf name prog

-- | The digest of a compile that succeeded; 'Nothing' for a refusal. The
-- interpreter checks have no key for a refused compile (they then execute and
-- report it).
compileDigestOk :: CompileRegistry -> CompilerConfig -> String -> Program -> IO (Maybe String)
compileDigestOk reg conf name prog = do
  (ok, d) <- digestOf reg Nothing conf name prog
  return (if ok then Just d else Nothing)

-- | A check's two reads of one compile: its key's digest ('compileDigestOk')
-- and, should it execute, the compile itself. When the digest had to compile,
-- the fetch hands that compile on rather than compiling again; on a cache hit
-- it fetches from the registry's store. Call it inside the test's own action,
-- so the tree keeps neither.
keyedCompile :: CompileRegistry -> CompilerConfig -> String -> Program
             -> IO (IO (Maybe String), IO (Either CompilerError CheckedIR))
keyedCompile reg conf name prog = do
  held <- newIORef Nothing
  let digest = do
        (ok, d) <- digestOf reg (Just held) conf name prog
        return (if ok then Just d else Nothing)
      fetch = readIORef held >>= \h -> case h of
        Just c -> writeIORef held Nothing >> return c
        Nothing -> registryStore reg conf >>= \st -> fetchCompile st name prog
  return (digest, fetch)

-- | The (succeeded, digest) of a compile, from the run's memo, the persistent
-- cache, or a compile. With @held@, a compile made here is left in it.
--
-- The first request claims the (configuration, program) slot with an empty
-- cell and computes; a request that arrives meanwhile waits on the cell
-- rather than compiling the same pair again (the plan-engine sweeps run side
-- by side and want the same budget-0 compile). The wait is on an 'MVar', not
-- on a shared thunk (docs-repo task
-- fuzz-tier-blackhole-deadlock-at-property-start). If the computation fails
-- or its thread is killed (a timeout), the slot is cleared and the cell
-- answers 'Nothing', so the waiters compute it themselves.
digestOf :: CompileRegistry -> Maybe (IORef (Maybe (Either CompilerError CheckedIR))) -> CompilerConfig -> String -> Program -> IO (Bool, String)
digestOf reg@(CompileRegistry _ digests dc) held conf name prog = mask $ \restore -> do
  let k = (show conf, name)
  (cell, mine) <- modifyMVar digests $ \m -> case Map.lookup k m of
    Just c -> return (m, (c, False))
    Nothing -> do
      c <- newEmptyMVar
      return (Map.insert k c m, (c, True))
  if not mine
    then restore (readMVar cell) >>= maybe (restore (digestOf reg held conf name prog)) return
    else do
      r <- try $ restore $ do
        ck <- evaluate (cacheKey conf prog)
        let cached = if dcLookup dc then Map.lookup ck (dcOld dc) else Nothing
        case cached of
          Just d | not (dcVerify dc) -> do
            modifyMVar_ (dcStats dc) (\(h, mi) -> evaluate (h + 1, mi))
            return d
          _ -> do
            st <- registryStore reg conf
            c <- fetchCompile st name prog
            d <- evaluate (digestOfCompile c)
            maybe (return ()) (\ref -> writeIORef ref (Just c)) held
            case cached of
              Just d' -> do
                modifyMVar_ (dcStats dc) (\(h, mi) -> evaluate (h + 1, mi))
                unless (d' == d) $ modifyMVar_ (dcMismatches dc)
                  (\xs -> return ((name ++ " under " ++ show conf) : xs))
              Nothing -> modifyMVar_ (dcStats dc) (\(h, mi) -> evaluate (h, mi + 1))
            modifyMVar_ (dcNew dc) (evaluate . Map.insert ck d)
            return d
      case r of
        Right d -> putMVar cell (Just d) >> return d
        Left ex -> do
          modifyMVar_ digests (return . Map.delete k)
          putMVar cell Nothing
          throwIO (ex :: SomeException)
{-# NOINLINE digestOf #-}

-- | The digest 'compileDigestOk' answers for a compile in hand.
okDigest :: Either CompilerError CheckedIR -> Maybe String
okDigest c = let (ok, d) = digestOfCompile c in if ok then Just d else Nothing

-- | Whether the compile succeeded, and the hash of its 'Show'.
digestOfCompile :: Either CompilerError CheckedIR -> (Bool, String)
digestOfCompile c =
  let d = hashKey [show c]
  in length d `seq` (either (const False) (const True) c, d)

-- | The persistent cache's key: the configuration and the program as
-- 'compile' receives them (the compiler is the file's fingerprint).
cacheKey :: CompilerConfig -> Program -> String
cacheKey conf prog = hashKey [show conf, show prog]

{-# LANGUAGE TemplateHaskell #-}
-- | The source hashes behind the impact manifest's interpreter and harness
-- fingerprints ("ImpactManifest"), taken at compile time like
-- "CompilerFingerprint": they describe the sources this test binary was built
-- from, not whatever is on disk when it runs. A binary run after an edit but
-- before a rebuild therefore cannot record a pass of the old code under the
-- new sources' fingerprint (or skip a check the edit invalidated).
--
-- Each splice registers every file it reads with 'addDependentFile', so GHC
-- recompiles this module when one of them changes. A new import in a closure
-- module is an edit to a listed file, so the closure is walked again.
-- Paths are relative to the package root, GHC's working directory under stack.
module SourceFingerprints
  ( interpreterClosureFiles
  , interpreterSourceHashes
  , harnessSourceHashes
  ) where

import qualified Crypto.Hash.SHA256 as SHA256
import qualified Data.ByteString as BS
import Control.Monad (filterM, forM)
import Data.Char (isSpace, isUpper)
import Data.List (sort)
import Data.Maybe (listToMaybe, mapMaybe)
import Language.Haskell.TH (runIO)
import Language.Haskell.TH.Syntax (addDependentFile, lift)
import System.Directory (doesFileExist)
import System.FilePath ((</>))

-- | Every @src/@ and @nest-ir/src/@ module that the interpreter's side of an
-- interpreter-run check transitively imports: "IRInterpreter", "MockNN" (the
-- neural oracle the interpreter is handed) and "SPLL.RunCompiled" (the
-- @run*C@ entry points the checks call). Read off the import lines, so a new
-- import is picked up without a hand-kept list going stale. Sorted.
interpreterClosureFiles :: [FilePath]
interpreterClosureFiles = filter (/= "stack.yaml") (map fst interpreterSourceHashes)

-- | 'interpreterClosureFiles' with each file's SHA-256 (hex), and
-- @stack.yaml@ (the snapshot that fixes the library versions).
interpreterSourceHashes :: [(FilePath, Maybe String)]
interpreterSourceHashes = $(do
  let hexHash = concatMap (\w -> [digits !! fromIntegral (w `div` 16), digits !! fromIntegral (w `mod` 16)]) . BS.unpack . SHA256.hash
      digits = "0123456789abcdef" :: String
      roots = ["IRInterpreter", "MockNN", "SPLL.RunCompiled"]
      modPaths m = [ dir </> map (\c -> if c == '.' then '/' else c) m ++ ".hs" | dir <- ["src", "nest-ir/src"] ]
      findModule m = listToMaybe <$> filterM doesFileExist (modPaths m)
      modName w = let n = takeWhile (\c -> c /= '(' && not (isSpace c)) w
                  in if not (null n) && isUpper (head n) then Just n else Nothing
      importOf l = case words l of
        ("import" : "qualified" : w : _) -> modName w
        ("import" : w : _)               -> modName w
        _ -> Nothing
      go seen [] = return seen
      go seen (m : rest)
        | m `elem` map snd seen = go seen rest
        | otherwise = do
            found <- findModule m
            case found of
              Nothing -> go seen rest
              Just path -> do
                src <- readFile path
                length src `seq` go ((path, m) : seen) (mapMaybe importOf (lines src) ++ rest)
  closure <- runIO (sort . map fst <$> go [] roots)
  let files = "stack.yaml" : closure
  mapM_ addDependentFile files
  pairs <- runIO $ forM files $ \f -> do
    h <- hexHash <$> BS.readFile f
    return (f, Just h)
  lift (pairs :: [(FilePath, Maybe String)]))

-- | The harness modules' hashes ('ImpactManifest.harnessFingerprint'): the
-- test modules a corpus check's logic lives in, and the judgements they share
-- with the @sanity-check@ command. A missing file has no hash.
harnessSourceHashes :: [(FilePath, Maybe String)]
harnessSourceHashes = $(do
  let hexHash = concatMap (\w -> [digits !! fromIntegral (w `div` 16), digits !! fromIntegral (w `mod` 16)]) . BS.unpack . SHA256.hash
      digits = "0123456789abcdef" :: String
      files = "src/SPLL/SanityCheck/Invariants.hs" : [ "test" </> f | f <- ["End2EndTesting.hs", "CorpusSweep.hs", "CompileStore.hs", "ImpactManifest.hs", "TestCaseParser.hs", "TestTolerances.hs"] ]
  pairs <- runIO $ forM files $ \f -> do
    exists <- doesFileExist f
    if exists then (\bs -> (f, Just (hexHash bs))) <$> BS.readFile f else return (f, Nothing)
  mapM_ (addDependentFile . fst) [ p | p@(_, Just _) <- pairs ]
  lift (pairs :: [(FilePath, Maybe String)]))


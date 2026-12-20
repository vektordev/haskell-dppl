{-# LANGUAGE TemplateHaskell #-}
-- | The fingerprint of the compiler this test binary was built from
-- (CompileStore's persistent compile-digest cache keys on it).
--
-- Computed at compile time, not read off the disk at run time: a test binary
-- run after an edit to @src/@ but before a rebuild still carries the
-- fingerprint of the sources it was built from, so it cannot record the old
-- compiler's digests under the new sources' fingerprint.
--
-- The splice reads every @.hs@ under @src/@ and @nest-ir/src/@, both
-- @package.yaml@s, @stack.yaml@ and @stack.yaml.lock@, and registers each with
-- 'addDependentFile': GHC recompiles this module whenever one of them
-- changes, and a change to any of them rebuilds the library the test binary
-- links, so the test component is rebuilt with it. A new module changes no
-- compile until something imports it, and the importing file is listed. Paths
-- are relative to the package root, GHC's working directory under stack.
module CompilerFingerprint (compilerSourceFingerprint) where

import qualified Crypto.Hash.SHA256 as SHA256
import qualified Data.ByteString as BS
import qualified Data.ByteString.Char8 as BC
import Control.Monad (filterM, forM)
import Data.List (isSuffixOf, sort)
import Data.Version (showVersion)
import Language.Haskell.TH (litE, stringL, runIO)
import Language.Haskell.TH.Syntax (addDependentFile)
import System.Directory (doesDirectoryExist, doesFileExist, listDirectory)
import System.FilePath ((</>))
import System.Info (compilerVersion)

-- | SHA-256 (hex) over the GHC version and each source file's path and
-- content hash, in path order.
compilerSourceFingerprint :: String
compilerSourceFingerprint = $(do
  let hsUnder dir = do
        isDir <- doesDirectoryExist dir
        if not isDir then return [] else do
          names <- sort <$> listDirectory dir
          let paths = map (dir </>) names
          subdirs <- filterM doesDirectoryExist paths
          deeper <- concat <$> mapM hsUnder subdirs
          return (filter (".hs" `isSuffixOf`) paths ++ deeper)
      hex = concatMap (\w -> [digits !! fromIntegral (w `div` 16), digits !! fromIntegral (w `mod` 16)]) . BS.unpack
      digits = "0123456789abcdef" :: String
  hs <- runIO (concat <$> mapM hsUnder ["src", "nest-ir/src"])
  others <- runIO (filterM doesFileExist ["package.yaml", "nest-ir/package.yaml", "stack.yaml", "stack.yaml.lock"])
  let files = sort hs ++ others
  mapM_ addDependentFile files
  parts <- runIO $ forM files $ \f -> do
    bs <- BS.readFile f
    return (BC.pack (f ++ ":" ++ hex (SHA256.hash bs) ++ "\n"))
  litE (stringL (hex (SHA256.hash (BS.concat (BC.pack ("compiler " ++ showVersion compilerVersion ++ "\n") : parts))))))
{-# NOINLINE compilerSourceFingerprint #-}

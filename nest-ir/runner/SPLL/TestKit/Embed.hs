{-# LANGUAGE TemplateHaskellQuotes #-}
-- | Building a file into the binary, for "SPLL.TestKit.RuntimeFiles" (a splice cannot use
-- a function of its own module).
module SPLL.TestKit.Embed (embedFile) where

import qualified Data.ByteString as B
import Data.ByteString.Unsafe (unsafePackAddressLen)
import Language.Haskell.TH (Exp, Q, integerL, litE, runIO, stringPrimL)
import Language.Haskell.TH.Syntax (addDependentFile)
import System.IO.Unsafe (unsafePerformIO)

-- | The file's bytes, as a 'B.ByteString' that occupies no heap. The path is relative to
-- the package root, GHC's working directory under stack; an edit to the file rebuilds the
-- module of the splice.
embedFile :: FilePath -> Q Exp
embedFile path = do
  addDependentFile path
  bytes <- runIO (B.readFile path)
  [| unsafePerformIO (unsafePackAddressLen $(litE (integerL (fromIntegral (B.length bytes)))) $(litE (stringPrimL (B.unpack bytes)))) |]

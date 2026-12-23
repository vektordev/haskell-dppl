{-# LANGUAGE TemplateHaskell #-}
-- | The Python files that running an emitted module needs, built into the binary: an
-- installed @haskell-dppl-exe@ finds them wherever it is called from, and they are the
-- ones its code generators were built with. The test suites, which run in the
-- repository, read the runtimes from there ("SPLL.TestKit.Runner"'s 'runtimeDir').
module SPLL.TestKit.RuntimeFiles
  ( pythonRuntime
  , pythonSessionScript
  , pythonLimitsScript
  , writeUtf8
  ) where

import qualified Data.ByteString as B
import qualified Data.Text as T
import qualified Data.Text.Encoding as T

import SPLL.TestKit.Embed (embedFile)

-- | The runtime libraries by file name: the scalar one and the batched one.
pythonRuntime :: [(FilePath, B.ByteString)]
pythonRuntime =
  [ ("pythonLib.py", $(embedFile "pythonLib.py"))
  , ("pythonLibBatched.py", $(embedFile "pythonLibBatched.py")) ]

pythonSessionScript, pythonLimitsScript :: B.ByteString
pythonSessionScript = $(embedFile "python_session.py")
pythonLimitsScript = $(embedFile "python_limits_probe.py")

-- | Write a source file, whatever the locale.
writeUtf8 :: FilePath -> T.Text -> IO ()
writeUtf8 path = B.writeFile path . T.encodeUtf8

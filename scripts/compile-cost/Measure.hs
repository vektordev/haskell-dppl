-- | The compile-cost ledger's two figures for one or more programs, measured
-- the way test/TestCompileCost.hs measures them: the bytes this thread
-- allocates compiling the program and forcing 'irEnvNodeCount' of the result
-- (the IR handed to the backends), under a 2 GB allocation cap.
--
--   measure [--py] <O2|b0> FILE.ppl...
--
-- prints one line per file: @name ir alloc@, or @name capped@ /
-- @name refused@. With @--py@ a fourth column gives the bytes of the scalar
-- Python module (outside the measured allocation). Built and run by
-- bisect.sh; usable by hand after `stack build`:
--   stack exec -- ghc -O1 -package haskell-dppl -package nest-ir \
--     -outputdir .stack-work/compile-cost -o .stack-work/compile-cost/measure scripts/compile-cost/Measure.hs
module Main (main) where

import Control.Exception (AllocationLimitExceeded(..), evaluate, fromException, try)
import Control.Monad (forM_)
import System.Environment (getArgs)
import System.Exit (die)
import System.FilePath (takeBaseName)
import System.IO (hFlush, stdout)
import System.Mem (disableAllocationLimit, enableAllocationLimit, getAllocationCounter, setAllocationCounter)

import SPLL.CompilerConfig (CompilerConfig(..), defaultCompilerConfig)
import SPLL.Parser (tryParseProgram)
import SPLL.Prelude (compile)
import SPLL.IRUtil (irEnvNodeCount)
import SPLL.CodeGenPyTorch (generateFunctions)

capBytes :: Integer
capBytes = 2000000000

main :: IO ()
main = do
  args <- getArgs
  let (wantPy, rest) = case args of
        ("--py" : xs) -> (True, xs)
        xs -> (False, xs)
  (conf, files) <- case rest of
    ("O2" : fs) -> return (defaultCompilerConfig, fs)
    ("b0" : fs) -> return (defaultCompilerConfig { materializationCardinality = 0 }, fs)
    _ -> die "usage: measure [--py] <O2|b0> FILE.ppl..."
  forM_ files $ \f -> do
    src <- readFile f
    prog <- case tryParseProgram f src of
      Left _ -> die (f ++ ": parse error")
      Right p -> return p
    _ <- evaluate (length (show prog))
    r <- try $ do
      setAllocationCounter (fromInteger capBytes)
      enableAllocationLimit
      out <- case compile conf prog of
        Left _ -> return Nothing
        Right env -> Just <$> evaluate (irEnvNodeCount env)
      left <- getAllocationCounter
      disableAllocationLimit
      return (out, capBytes - toInteger left, compile conf prog)
    disableAllocationLimit
    line <- case r of
      Left ex -> case fromException ex of
        Just AllocationLimitExceeded -> return "capped"
        Nothing -> return ("crashed " ++ takeWhile (/= '\n') (show ex))
      Right (Nothing, _, _) -> return "refused"
      Right (Just n, a, c) -> do
        py <- if not wantPy then return "" else case c of
          Right env -> (' ' :) . show . length . concat <$> evaluate (generateFunctions True env)
          Left _ -> return ""
        return (show n ++ " " ++ show a ++ py)
    putStrLn (takeBaseName f ++ " " ++ line)
    hFlush stdout

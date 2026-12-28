{-# LANGUAGE ScopedTypeVariables #-}
-- | The compile-cost ledger (docs-repo design @compile-cost-ledger@, task
-- @compile-cost-ledger-corpus-sweep@; docs/testing.md, "Compile-cost
-- ledger").
--
-- 'costLedgerFile' holds one line per corpus program: the size of the IR the
-- compiler hands to the backends ('irEnvNodeCount') and the bytes the compile
-- allocated up to that handover, at the default configuration (@O2@) and at
-- materialization budget 0 (@b0@). Both figures are deterministic: allocation
-- is counted per Haskell thread and does not move with machine load, so a red
-- is never load and needs no retry. A figure more than 2x away from its line,
-- and further than the floor, fails in either direction: a rise must be
-- explained, a fall recorded (the duplication census's ratchet, applied to
-- cost).
--
-- The sweep compiles every program itself: it measures the allocation of its
-- own compile, so it cannot read one another sweep made. It offers its @O2@
-- compile to the corpus binary's store ('offerCompile') so a test that wants
-- the same program meanwhile does not compile it again.
--
-- A line may also carry @eval-O2@ and @eval-O0@: the bytes the interpreter
-- allocates answering the program's rows (docs-repo task
-- eval-alloc-ledger-interpreter-sweeps). The main binary's interpreter sweeps
-- measure and compare them ('EvalRun', 'checkEvalFigure'); this sweep keeps
-- them as the file holds them when it rewrites a line.
module TestCompileCost
  ( CostRun
  , newCostRun
  , compileCostSweep
  , finishCostRun
  , costLedgerFile
  , sig2
  , checkPinLedger
  , EvalConfig(..)
  , EvalRun
  , newEvalRun
  , evalKeyPart
  , checkEvalFigure
  , evalStaleTest
  , finishEvalRun
  , evalMeasuredFigures
  ) where

import Control.Exception (SomeException, evaluate)
import Control.Monad (forM_, unless, when)
import Data.Char (isDigit)
import Data.IORef
import Data.List (intercalate, sortOn)
import qualified Data.Map.Strict as Map
import Data.Maybe (isJust)
import Data.Ord (Down(..))
import Data.Version (showVersion)
import System.Directory (doesFileExist)
import System.Environment (lookupEnv)
import System.Info (arch, fullCompilerVersion, os)
import Test.Tasty (TestTree, testGroup, after, DependencyType(AllFinish))
import Test.Tasty.HUnit (testCase, testCaseInfo, assertEqual, assertFailure)
import Text.Printf (printf)

import SPLL.CompilerConfig (CompilerConfig(..))
import SPLL.IRUtil (irEnvNodeCount)
import SPLL.Prelude (compile)
import SPLL.CompileCap (CapOutcome(..), underCap)
import CompileStore (CompileStore, offerCompile, storeConfig)
import CorpusSweep
import TestCaseParser (pointCapFor)

-- ---------------------------------------------------------------------------
-- Figures and the ledger file.

costLedgerFile :: FilePath
costLedgerFile = "test/compile-cost-ledger.txt"

-- | The allocation cap of one compile. Its wall-clock backstop derives from
-- it at 100 MB/s ('pointCapFor'): 20 s.
capBytes :: Integer
capBytes = 2000000000

-- | The band: a figure may move up to this factor either way.
band :: Integer
band = 2

-- | Below these absolute differences a move is never out of band: tiny
-- programs stay out of the ratchet. The IR floor is set from the measured
-- ratio of emitted Python bytes to IR nodes (docs-repo task
-- compile-cost-ledger-corpus-sweep, outcome) to stand where the design's
-- 10 KB of Python would.
irFloor, allocFloor :: Integer
irFloor = 400
allocFloor = 50000000

-- | The totals fail only on a rise over this factor.
totalRise :: Double
totalRise = 1.25

data Config = O2 | B0 deriving (Eq, Ord, Show)

configLabel :: Config -> String
configLabel O2 = "O2"
configLabel B0 = "b0"

-- | One configuration's figures: IR nodes and bytes allocated, or the
-- compile ran into the cap, or it was refused (a 'Left').
data Cell = Figures Integer Integer | Capped Integer | Refused
  deriving (Eq, Show)

-- | A program's line: the two compile cells, and the interpreter's query
-- allocation at -O2 and -O0 (@eval-O2@, @eval-O0@), present for the programs
-- the interpreter sweeps measure ('checkEvalFigure').
data Line = Line { lnO2 :: Cell, lnB0 :: Cell, lnEvalO2 :: Maybe Integer, lnEvalO0 :: Maybe Integer }
  deriving (Eq, Show)

-- | A line with compile cells only.
compileLine :: Cell -> Cell -> Line
compileLine o b = Line o b Nothing Nothing

cellOf :: Config -> Line -> Cell
cellOf O2 = lnO2
cellOf B0 = lnB0

data Ledger = Ledger
  { lgToolchain :: String
  , lgTotal :: Maybe Line
  , lgLines :: Map.Map String Line
  , lgPins :: Map.Map String Cell   -- ^ known-issues performance pins ('checkPinLedger'), kept verbatim by the sweep
  }

-- | @ghc <version> <arch>-<os>@: allocation figures depend on it, sizes do
-- not.
toolchain :: String
toolchain = "ghc " ++ showVersion fullCompilerVersion ++ " " ++ arch ++ "-" ++ os

-- | Two significant digits with a decimal suffix: 3456 -> 3.5K, 999 -> 1.0K.
sig2 :: Integer -> String
sig2 n
  | n < 100 = show n
  | otherwise = go (["", "K", "M", "G", "T"] :: [String]) (fromInteger n :: Double)
  where
    go (u : us) x
      | r < 10 = printf "%.1f" r ++ u
      | r < 1000 = show (round r :: Integer) ++ u
      | otherwise = go us (x / 1000)
      where r = roundSig x
    go [] x = show (round x :: Integer)
    roundSig x = let e = floor (logBase 10 x) :: Int; p = 10 ^^ (e - 1) in fromInteger (round (x / p)) * p

parseQty :: String -> Maybe Integer
parseQty s = case span (\c -> isDigit c || c == '.') s of
  ("", _) -> Nothing
  (num, unit) -> do
    m <- case unit of
      "" -> Just 1
      "K" -> Just 1e3
      "M" -> Just 1e6
      "G" -> Just 1e9
      "T" -> Just 1e12
      _ -> Nothing
    case reads num :: [(Double, String)] of
      [(x, "")] -> Just (round (x * m))
      _ -> Nothing

showCell :: Cell -> String
showCell (Figures i a) = sig2 i ++ "/" ++ sig2 a
showCell (Capped c) = "capped@" ++ sig2 c
showCell Refused = "refused"

parseCell :: String -> Maybe Cell
parseCell "refused" = Just Refused
parseCell s = case break (== '@') s of
  ("capped", '@' : c) -> Capped <$> parseQty c
  _ -> case break (== '/') s of
    (i, '/' : a) -> Figures <$> parseQty i <*> parseQty a
    _ -> Nothing

showLine :: String -> Line -> String
showLine name (Line o b eo eu) = name ++ " O2=" ++ showCell o ++ " b0=" ++ showCell b
  ++ maybe "" ((" eval-O2=" ++) . sig2) eo ++ maybe "" ((" eval-O0=" ++) . sig2) eu

parseLine :: [String] -> Either String (String, Line)
parseLine (name : ('O' : '2' : '=' : o) : ('b' : '0' : '=' : b) : evals)
  | Just co <- parseCell o, Just cb <- parseCell b, Just (eo, eu) <- parseEvals evals = Right (name, Line co cb eo eu)
parseLine ws = Left ("expected `<program> O2=<ir>/<alloc> b0=<ir>/<alloc> [eval-O2=<alloc>] [eval-O0=<alloc>]`, got " ++ show (unwords ws))

-- | The optional eval figures, in that order.
parseEvals :: [String] -> Maybe (Maybe Integer, Maybe Integer)
parseEvals ws = case ws of
  [] -> Just (Nothing, Nothing)
  [x] | Just q <- field "eval-O2=" x -> Just (Just q, Nothing)
      | Just q <- field "eval-O0=" x -> Just (Nothing, Just q)
  [x, y] | Just q <- field "eval-O2=" x, Just r <- field "eval-O0=" y -> Just (Just q, Just r)
  _ -> Nothing
  where field pre w = case splitAt (length pre) w of
          (p, rest) | p == pre -> parseQty rest
          _ -> Nothing

parseLedger :: String -> Either String Ledger
parseLedger txt = do
  let comments = [ drop 1 l | l <- lines txt, take 1 l == "#" ]
      tc = case [ unwords ws | c <- comments, let ws = words c, take 1 ws == ["ghc"] ] of
             (t : _) -> t
             [] -> ""
      body = [ (i, ws) | (i, l) <- zip [1 :: Int ..] (lines txt), let ws = words (takeWhile (/= '#') l), not (null ws) ]
      totalWs = [ ws | c <- comments, let ws = words c, take 1 ws == ["total"] ]
  total <- case totalWs of
    [] -> Right Nothing
    (ws : _) -> either (Left . ("total: " ++)) (Right . Just . snd) (parseLine ws)
  let isPin ws = case ws of { [_, 'p' : 'i' : 'n' : '=' : _] -> True; _ -> False }
      parsePin ws = case ws of
        [name, _ : _ : _ : _ : c] | Just cell@(Figures _ _) <- parseCell c -> Right (name, cell)
        _ -> Left ("expected `<pin>[@<knob>=<n>] pin=<ir>/<alloc>`, got " ++ show (unwords ws))
      located i = either (\e -> Left ("line " ++ show i ++ ": " ++ e)) Right
  rows <- mapM (\(i, ws) -> located i (parseLine ws)) [ r | r@(_, ws) <- body, not (isPin ws) ]
  pins <- mapM (\(i, ws) -> located i (parsePin ws)) [ r | r@(_, ws) <- body, isPin ws ]
  let dups = Map.keys (Map.filter (> (1 :: Int)) (Map.fromListWith (+) [ (n, 1) | (n, _) <- rows ]))
  unless (null dups) (Left ("programs listed twice: " ++ unwords dups))
  return (Ledger tc total (Map.fromList rows) (Map.fromList pins))

renderLedger :: Ledger -> String
renderLedger lg = unlines $
  [ "# Compile-cost ledger (design compile-cost-ledger; test/TestCompileCost.hs, docs/testing.md)."
  , "# One line per corpus program: IR nodes handed to the backends / bytes the compile"
  , "# allocated up to that handover, at the default config (O2) and at"
  , "# --materializationBudget 0 (b0), two significant digits. A figure more than"
  , "# " ++ show band ++ "x away from its line, and further than the floor (" ++ sig2 irFloor ++ " nodes, "
      ++ sig2 allocFloor ++ " bytes), fails in"
  , "# either direction. capped@" ++ sig2 capBytes ++ ": the compile runs into the allocation cap. Regenerate with"
  , "#   NEST_UPDATE_COST_LEDGER=1 stack test haskell-dppl:test:haskell-dppl-test-corpus --ta '-p /CompileCost/'"
  , "# which rewrites only the lines that left their band. A raised line is"
  , "# explained in the commit message. eval-O2/eval-O0: bytes the interpreter allocates"
  , "# answering the program's rows at -O2/-O0 (End2End.Interpreter, the main binary;"
  , "# floor " ++ sig2 evalFloor ++ "), updated with"
  , "#   NEST_UPDATE_COST_LEDGER=1 stack test haskell-dppl:test:haskell-dppl-test --ta '-p /Interpreter/'"
  , "# " ++ lgToolchain lg
  ] ++ maybe [] (\t -> ["# " ++ showLine "total" t]) (lgTotal lg)
    ++ [ showLine n l | (n, l) <- Map.toList (lgLines lg) ]
    ++ [ "# Known-issues performance pins (docs/testing.md, \"Performance pins\"): the first knob point of a"
       | not (Map.null (lgPins lg)) ]
    ++ [ "# growth pin, or the whole of a code-size pin, under the pin's own flags. Only a rise fails."
       | not (Map.null (lgPins lg)) ]
    ++ [ n ++ " pin=" ++ showCell c | (n, c) <- Map.toList (lgPins lg) ]

-- | The totals of a set of lines: each figure summed over the lines whose
-- cell has figures.
totalsOf :: [Line] -> Line
totalsOf ls = compileLine (sumCells (map lnO2 ls)) (sumCells (map lnB0 ls))
  where
    sumCells cs = Figures (sum [ i | Figures i _ <- cs ]) (sum [ a | Figures _ a <- cs ])

-- ---------------------------------------------------------------------------
-- The run.

data CostRun = CostRun
  { crLedger :: Ledger
  , crUpdate :: Bool
  , crSwept :: IORef [String]
  , crMeasured :: IORef (Map.Map String (Maybe Cell, Maybe Cell))
  }

newCostRun :: IO CostRun
newCostRun = do
  exists <- doesFileExist costLedgerFile
  txt <- if exists then readFile costLedgerFile else return ""
  _ <- evaluate (length txt)
  ledger <- case parseLedger txt of
    Left e -> error (costLedgerFile ++ ": " ++ e)
    Right lg -> return (if exists then lg else lg { lgToolchain = toolchain })
  upd <- isJust <$> lookupEnv "NEST_UPDATE_COST_LEDGER"
  CostRun ledger upd <$> newIORef [] <*> newIORef Map.empty

-- | The ledger file as it is now, or the fallback when it is missing or does
-- not parse.
readLedgerOr :: Ledger -> IO Ledger
readLedgerOr fallback = do
  exists <- doesFileExist costLedgerFile
  if not exists then return fallback else do
    txt <- readFile costLedgerFile
    _ <- evaluate (length txt)
    return (either (const fallback) id (parseLedger txt))

-- | Do the ledger's allocation figures apply to this build?
allocComparable :: CostRun -> Bool
allocComparable run = lgToolchain (crLedger run) == toolchain

configFor :: CompileStore -> Config -> CompilerConfig
configFor store O2 = storeConfig store
configFor store B0 = (storeConfig store) { materializationCardinality = 0 }

-- | One configuration's compile, measured: its cell, or why it fails outright
-- (a crash, or the backstop without the cap).
measureCell :: CompileStore -> Config -> CorpusEntry -> IO (Either String Cell)
measureCell store cfg e = do
  r <- underCap (pointCapFor capBytes) $ do
    let c = compile (configFor store cfg) (ceProgram e)
    n <- case c of
      Left _ -> return Nothing
      Right env -> Just <$> evaluate (irEnvNodeCount env)
    return (c, n)
  case r of
    CapDone a (c, n) -> do
      when (cfg == O2) (offerCompile store (ceName e) c)
      return (Right (maybe Refused (\k -> Figures (toInteger k) a) n))
    CapHit -> return (Right (Capped capBytes))
    CapBackstop -> return (Left ("[" ++ configLabel cfg ++ "] the compile hit the "
      ++ show (round (fromInteger capBytes / 1e8 :: Double) :: Int) ++ " s wall-clock backstop without reaching the "
      ++ sig2 capBytes ++ " allocation cap: it stopped allocating (a hang), or the machine is starved beyond 100 MB/s"))
    CapCrashed (ex :: SomeException) -> return (Left ("[" ++ configLabel cfg ++ "] the compile threw: " ++ show ex))

-- | The default-tier sweep @Corpus.CompileCost@: one test per program (the
-- @slow@ ones included, bar 'slowForCompileCost'), the ledger's stale-line
-- check, and the totals, which run after every program.
compileCostSweep :: CostRun -> Corpus -> CompileStore -> IO TestTree
compileCostSweep run corpus store =
  corpusSweepAll corpus SweepSpec
    { sweepName = "Corpus.CompileCost", sweepTier = Default, sweepSlow = IgnoreSlow
    , sweepSelect = notSlowForCompileCost
    , sweepNote = "IR size and compile allocation at O2 and budget 0 stay within 2x of the ledger" } $ \es -> do
      writeIORef (crSwept run) (map ceName es)
      let names = map ceName es
          stale = Map.keys (lgLines (crLedger run)) `minus` names
      return $ testGroup "CompileCost"
        [ testGroup "programs" [ testCaseInfo (ceName e) (checkProgram run store e) | e <- es ]
        , testCase "the ledger names only swept corpus programs" $
            unless (crUpdate run) $
              assertEqual ("lines in " ++ costLedgerFile ++ " naming no swept program (remove them, or regenerate)") [] stale
        , after AllFinish "/CompileCost.programs./" $
            testCaseInfo "totals" (checkTotals run (length es))
        ]
  where
    minus xs ys = filter (`notElem` ys) xs

checkProgram :: CostRun -> CompileStore -> CorpusEntry -> IO String
checkProgram run store e = do
  _ <- evaluate (length (show (ceProgram e)))
  o <- measureCell store O2 e
  b <- measureCell store B0 e
  let name = ceName e
  atomicModifyIORef' (crMeasured run) (\m -> (Map.insert name (either (const Nothing) Just o, either (const Nothing) Just b) m, ()))
  case (o, b) of
    (Left why, _) -> assertFailure why >> return ""
    (_, Left why) -> assertFailure why >> return ""
    (Right co, Right cb) -> do
      let measured = compileLine co cb
          ledger = Map.lookup name (lgLines (crLedger run))
      case ledger of
        Nothing
          | crUpdate run -> return ("new line written: " ++ showLine name measured)
          | otherwise -> assertFailure (unlines
              [ "new program: add its line to " ++ costLedgerFile ++ ":"
              , "  " ++ showLine name measured
              , "(or regenerate: NEST_UPDATE_COST_LEDGER=1, see the file's header)" ]) >> return ""
        Just old -> do
          let moves = [ (cfg, mv) | cfg <- [O2, B0], mv <- cellMoves (allocComparable run) (cellOf cfg old) (cellOf cfg measured) ]
              label = showLine name measured
                ++ (if allocComparable run then "" else " (alloc not compared: the ledger is for "
                      ++ lgToolchain (crLedger run) ++ ", this build is " ++ toolchain ++ ")")
          if null moves then return label
          else if crUpdate run then return ("line rewritten: " ++ label ++ " (was " ++ showLine name old ++ ")")
          else assertFailure (failureMessage e measured moves) >> return ""

-- | How one figure moved out of its band.
data Move
  = IrMoved Integer Integer
  | AllocMoved Integer Integer
  | NowFinishes Cell          -- ^ the ledger says capped
  | NowCapped Cell            -- ^ the ledger has figures or a refusal
  | NowRefused Cell
  | NowCompiles Cell          -- ^ the ledger says refused

outOfBand :: Integer -> Integer -> Integer -> Bool
outOfBand floorAbs old new =
  abs (new - old) > floorAbs && max old new > band * min old new

cellMoves :: Bool -> Cell -> Cell -> [Move]
cellMoves allocOk old new = case (old, new) of
  (Figures i a, Figures i' a') ->
    [ IrMoved i i' | outOfBand irFloor i i' ] ++ [ AllocMoved a a' | allocOk, outOfBand allocFloor a a' ]
  (Capped _, Capped _) -> []
  (Refused, Refused) -> []
  (Capped _, _) -> [NowFinishes new]
  (_, Capped _) -> [NowCapped old]
  (_, Refused) -> [NowRefused old]
  (Refused, _) -> [NowCompiles new]

failureMessage :: CorpusEntry -> Line -> [(Config, Move)] -> String
failureMessage e new moves = unlines $
  concatMap moveLines moves ++
  [ "  Both figures are deterministic: rerunning, or a quieter machine, gives the"
  , "  same numbers. This is not load."
  , "  " ++ whichConfig ++ " " ++ whichFigure ++ " Next:"
  ] ++ [ "    " ++ c | c <- nextCommands ] ++
  [ "  If the change is intended, the line in " ++ costLedgerFile ++ " becomes:"
  , "    " ++ showLine (ceName e) new
  , "  and the commit message names program, config, factor and cause (design compile-cost-ledger)."
  , "  Under an automatic approval, a rise the ticket's own change does not explain is a regression." ]
  where
    moveLines (cfg, mv) = map (("[" ++ configLabel cfg ++ "] ") ++) $ case mv of
      IrMoved a b -> [figure "IR nodes handed to the backends" a b irFloor]
      AllocMoved a b -> [figure "compile allocation" a b allocFloor]
      NowFinishes c -> ["the ledger says the compile runs into the cap, and it now finishes (" ++ showCell c
                        ++ "): now under the cap, record its cost"]
      NowCapped c -> ["the compile now runs into the " ++ sig2 capBytes ++ " allocation cap (ledger " ++ showCell c ++ ")"]
      NowRefused c -> ["the compile is now refused (ledger " ++ showCell c ++ ")"]
      NowCompiles c -> ["the ledger says refused, and the compile now finishes (" ++ showCell c ++ ")"]
    figure what a b fl = printf "%s %s, ledger %s (%.1fx %s; band %dx, floor %s)" what (sig2 b) (sig2 a)
      (ratio a b) (if b > a then "rise" else "fall" :: String) band (sig2 fl)
    ratio a b = let hi = max a b; lo = max 1 (min a b) in fromInteger hi / fromInteger lo :: Double
    cfgs = [ c | (c, _) <- moves ]
    whichConfig
      | all (== B0) cfgs = "Only b0 moved: the change is on the budget-0 path (plan engine, set witnesses, point inversion)."
      | all (== O2) cfgs = "Only O2 moved: the default path (dense materialization, the optimizer) changed, budget 0 did not."
      | otherwise = "Both configs moved: something shared (frontend, the IR compiler's common path, the optimizer)."
    irs = [ () | (_, IrMoved _ _) <- moves ]
    allocs = [ () | (_, AllocMoved _ _) <- moves ]
    whichFigure
      | not (null irs) && not (null allocs) = "IR and allocation moved together: the output grew or shrank."
      | not (null allocs) = "Allocation moved without the IR: compile work changed with no change in output \
                            \(optimizer time, engines tried and discarded, a re-run traversal)."
      | not (null irs) = "The IR moved without its allocation: the output changed shape at about the same cost."
      | otherwise = ""
    b0Flag cfg = if cfg == B0 then " --materializationBudget 0" else ""
    firstCfg = case cfgs of { (c : _) -> c; [] -> O2 }
    (fig, thr) = case [ (f, t) | (_, mv) <- moves, Just (f, t) <- [bisectTarget mv] ] of
      (x : _) -> x
      [] -> ("alloc", band * allocFloor)
    nextCommands =
      [ "stack run -- -i " ++ cePpl e ++ b0Flag firstCfg ++ " --duplicationCensus compile -o /tmp/" ++ ceName e ++ ".py -l python"
      , "stack run -- -i " ++ cePpl e ++ b0Flag firstCfg ++ " -v compile -o /tmp/" ++ ceName e ++ ".py -l python   # the dispatched engines"
      , "scripts/compile-cost/bisect.sh " ++ cePpl e ++ " " ++ configLabel firstCfg ++ " " ++ fig ++ " " ++ sig2 thr ]
    bisectTarget mv = case mv of
      IrMoved a b | b > a -> Just ("ir", band * a)
      AllocMoved a b | b > a -> Just ("alloc", band * a)
      _ -> Nothing

-- | The totals: each figure summed over the programs with figures, against
-- the ledger's @total@ line; only a rise over 'totalRise' fails.
checkTotals :: CostRun -> Int -> IO String
checkTotals run expected = do
  measured <- readIORef (crMeasured run)
  let complete = [ compileLine o b | (Just o, Just b) <- Map.elems measured ]
  if length complete < expected
    then return ("partial run (" ++ show (length complete) ++ " of " ++ show expected ++ " programs measured): totals not checked")
    else do
      let now = totalsOf complete
      case lgTotal (crLedger run) of
        Nothing | crUpdate run -> return ("total line written: " ++ showLine "total" now)
                | otherwise -> assertFailure ("the ledger has no total line; it becomes\n  # " ++ showLine "total" now) >> return ""
        Just old -> do
          let rises = [ printf "[%s] total %s %s, ledger %s (%.2fx; fails above %.2fx)" (configLabel cfg) what (sig2 b) (sig2 a)
                          (fromInteger b / fromInteger (max 1 a) :: Double) totalRise
                      | cfg <- [O2, B0]
                      , (Figures ia aa, Figures ib ab) <- [(cellOf cfg old, cellOf cfg now)]
                      , (what, a, b) <- ("IR" :: String, ia, ib) : [ ("allocation", aa, ab) | allocComparable run ]
                      , fromInteger b > totalRise * fromInteger (max 1 a) ]
          if null rises || crUpdate run
            then return (showLine "total" now ++ " (ledger " ++ showLine "total" old ++ ")")
            else assertFailure (unlines (rises ++
                   [ "  No single line left its band, but the corpus as a whole got more expensive."
                   , "  Find the lines that rose most (the report after the run), or regenerate if intended:"
                   , "    # " ++ showLine "total" now ])) >> return ""

-- | After the run: print the ten most expensive programs per config, and in
-- update mode write the ledger back (only the out-of-band, new and removed
-- lines change, plus the totals; on a toolchain change every line). With
-- @NEST_COST_LEDGER_RAW=<file>@ the unrounded figures go to that file.
finishCostRun :: CostRun -> IO ()
finishCostRun run = do
  measured <- readIORef (crMeasured run)
  swept <- readIORef (crSwept run)
  unless (Map.null measured) $ do
    putStrLn "\nCompile-cost ledger: the ten most expensive programs per config (alloc, IR nodes)"
    forM_ [O2, B0] $ \cfg -> do
      let cells = [ (n, c) | (n, cs) <- Map.toList measured, Just c <- [pick cfg cs] ]
          cost c = case c of { Capped k -> k * 10; Figures _ a -> a; Refused -> 0 }
          top = take 10 (sortOn (Down . cost . snd) cells)
      putStrLn ("  " ++ configLabel cfg ++ ": " ++ intercalate ", " [ n ++ " " ++ showCell c | (n, c) <- top ])
  -- The unrounded figures, for a determinism check or a correlation study.
  rawPath <- lookupEnv "NEST_COST_LEDGER_RAW"
  forM_ rawPath $ \path -> writeFile path $ unlines
    [ unwords [n, configLabel cfg, raw c] | (n, cs) <- Map.toList measured, cfg <- [O2, B0], Just c <- [pick cfg cs] ]
  when (crUpdate run && not (null swept)) $ do
    -- The eval figures and the pin lines belong to other writers (the main
    -- binary's interpreter sweeps, hand edits), which may have rewritten the
    -- file during this run: they are taken from the file as it is now. On a
    -- toolchain change the eval figures go (they are the old toolchain's), and
    -- the interpreter sweeps' update mode writes them again.
    let lg = crLedger run
    fresh <- readLedgerOr lg
    let rewriteAll = not (allocComparable run)
        evalsOf n
          | rewriteAll = (Nothing, Nothing)
          | otherwise = maybe (Nothing, Nothing) (\l -> (lnEvalO2 l, lnEvalO0 l)) (Map.lookup n (lgLines fresh))
        withEvals n l = let (x, y) = evalsOf n in l { lnEvalO2 = x, lnEvalO0 = y }
        keep n l = case Map.lookup n measured of
          Just (Just o, Just b) ->
            let m = compileLine o b
                moved = not (null (cellMoves True (lnO2 l) o ++ cellMoves True (lnB0 l) b))
            in if rewriteAll || moved then m else l
          _ -> l
        kept = Map.mapWithKey keep (Map.filterWithKey (\n _ -> n `elem` swept) (lgLines lg))
        new = Map.fromList [ (n, compileLine o b) | (n, (Just o, Just b)) <- Map.toList measured, not (Map.member n kept) ]
        lines' = Map.mapWithKey withEvals (Map.union kept new)
        lg' = Ledger toolchain (Just (totalsOf (Map.elems lines'))) lines' (lgPins fresh)
        changed = Map.size (Map.differenceWith (\a b -> if a == b then Nothing else Just a) lines' (lgLines lg))
                  + Map.size (Map.difference (lgLines lg) lines')
    _ <- evaluate (length (renderLedger lg'))
    writeFile costLedgerFile (renderLedger lg')
    putStrLn ("Compile-cost ledger: wrote " ++ costLedgerFile ++ " (" ++ show changed ++ " lines changed or removed)")
  where
    pick O2 (o, _) = o
    pick B0 (_, b) = b
    raw c = case c of
      Figures i a -> show i ++ " " ++ show a
      Capped k -> "capped " ++ show k
      Refused -> "refused"

-- ---------------------------------------------------------------------------
-- Known-issues performance pins.

-- | A known-issues performance pin's cost against its ledger line. The pin
-- passes its own metric first; this only guards a known wall from getting
-- worse: the IR node count or compile allocation of the pin's first point
-- (a code-size pin's whole compile) rising over the band fails, naming the
-- pin. A fall is not checked here (the pin's own "may be fixed" covers a wall
-- that went away). Allocation is compared only on the ledger's toolchain.
checkPinLedger :: String -> Integer -> Integer -> IO String
checkPinLedger name nodes alloc = do
  exists <- doesFileExist costLedgerFile
  txt <- if exists then readFile costLedgerFile else return ""
  _ <- evaluate (length txt)
  lg <- either (\e -> assertFailure (costLedgerFile ++ ": " ++ e) >> return (Ledger "" Nothing Map.empty Map.empty)) return (parseLedger txt)
  let comparable = lgToolchain lg == toolchain
      newLine = name ++ " pin=" ++ showCell (Figures nodes alloc)
      rises old new floorAbs = new > old && outOfBand floorAbs old new
  case Map.lookup name (lgPins lg) of
    Nothing -> assertFailure (unlines
      [ name ++ ": no ledger line for this known-issues pin; add it to " ++ costLedgerFile ++ ":"
      , "  " ++ newLine ]) >> return ""
    Just (Figures oi oa) -> do
      let irUp = rises oi nodes irFloor
          allocUp = comparable && rises oa alloc allocFloor
      if irUp || allocUp
        then assertFailure (unlines $
          [ name ++ ": this known wall got more expensive (the pin itself still holds; its cost is held in " ++ costLedgerFile ++ ")" ]
          ++ [ "  IR nodes " ++ sig2 nodes ++ ", ledger " ++ sig2 oi ++ " (band " ++ show band ++ "x, floor " ++ sig2 irFloor ++ ")" | irUp ]
          ++ [ "  compile allocation " ++ sig2 alloc ++ ", ledger " ++ sig2 oa ++ " (band " ++ show band ++ "x, floor " ++ sig2 allocFloor ++ ")" | allocUp ]
          ++ [ "  Both figures are deterministic: this is not load. If the rise is intended, the line becomes:"
             , "    " ++ newLine
             , "  and the commit message names the pin, factor and cause." ]) >> return ""
        else return ("ledger " ++ showCell (Figures oi oa) ++ ", now " ++ showCell (Figures nodes alloc)
                     ++ (if comparable then "" else " (alloc not compared: other toolchain)"))
    Just c -> assertFailure (name ++ ": ledger line is " ++ showCell c) >> return ""

-- ---------------------------------------------------------------------------
-- Query allocation: the interpreter sweeps' eval figures.

-- | Which interpreter sweep: @End2End.Interpreter@ (-O2) or
-- @End2End.Interpreter Unoptimized@ (-O0).
data EvalConfig = EvalO2 | EvalO0 deriving (Eq, Ord, Show)

evalLabel :: EvalConfig -> String
evalLabel EvalO2 = "eval-O2"
evalLabel EvalO0 = "eval-O0"

evalOf :: EvalConfig -> Line -> Maybe Integer
evalOf EvalO2 = lnEvalO2
evalOf EvalO0 = lnEvalO0

setEval :: EvalConfig -> Maybe Integer -> Line -> Line
setEval EvalO2 v l = l { lnEvalO2 = v }
setEval EvalO0 v l = l { lnEvalO0 = v }

-- | Below this absolute difference a query allocation never leaves its band.
-- Set from the measured distribution (docs-repo task
-- eval-alloc-ledger-interpreter-sweeps, outcome).
evalFloor :: Integer
evalFloor = 5000000

-- | Bumped when what the eval figure measures changes: part of the impact key.
evalVersion :: String
evalVersion = "eval-v1"

-- | The main binary's eval-figure state: the ledger as read at start, the
-- programs and configs the interpreter sweeps of every tier measure (for the
-- stale-figure check), and what this run measured.
data EvalRun = EvalRun
  { erLedger :: Ledger
  , erUpdate :: Bool
  , erCoverage :: Map.Map String [EvalConfig]
  , erMeasured :: IORef (Map.Map (String, EvalConfig) Integer)
  }

-- | @coverage@: every program the interpreter sweeps measure (in any tier),
-- with the configs they measure it at.
newEvalRun :: Map.Map String [EvalConfig] -> IO EvalRun
newEvalRun coverage = do
  exists <- doesFileExist costLedgerFile
  txt <- if exists then readFile costLedgerFile else return ""
  _ <- evaluate (length txt)
  ledger <- case parseLedger txt of
    Left e -> error (costLedgerFile ++ ": " ++ e)
    Right lg -> return lg
  upd <- isJust <$> lookupEnv "NEST_UPDATE_COST_LEDGER"
  EvalRun ledger upd coverage <$> newIORef Map.empty

-- | The query allocations this run has recorded so far.
evalMeasuredFigures :: EvalRun -> IO (Map.Map (String, EvalConfig) Integer)
evalMeasuredFigures = readIORef . erMeasured

evalComparable :: EvalRun -> Bool
evalComparable run = lgToolchain (erLedger run) == toolchain

-- | What a measured interpreter check's impact key adds: the ledger's figure
-- for it and both toolchains, so editing the figure (or regenerating the
-- ledger on another GHC) re-runs the check, and a skipped check's figure is
-- the one the ledger holds.
evalKeyPart :: EvalRun -> EvalConfig -> String -> String
evalKeyPart run cfg name =
  show (evalVersion, lgToolchain (erLedger run), toolchain, Map.lookup name (lgLines (erLedger run)) >>= evalOf cfg)

-- | Compare one program's measured query allocation with its ledger figure:
-- 'Nothing' passes, 'Just' is the failure message. In update mode nothing
-- fails; 'finishEvalRun' writes the figures that moved.
checkEvalFigure :: EvalRun -> EvalConfig -> String -> FilePath -> Integer -> IO (Maybe String)
checkEvalFigure run cfg name ppl alloc = do
  atomicModifyIORef' (erMeasured run) (\m -> (Map.insert (name, cfg) alloc m, ()))
  let lbl = evalLabel cfg
      newFig = lbl ++ "=" ++ sig2 alloc
  return $ if erUpdate run || not (evalComparable run) then Nothing else
    case Map.lookup name (lgLines (erLedger run)) of
      Nothing -> Just (unlines
        [ "[" ++ lbl ++ "] " ++ name ++ " has no line in " ++ costLedgerFile ++ "."
        , "  Its line comes from Corpus.CompileCost (\"new program: add its line\"); add " ++ newFig ++ " to it." ])
      Just l -> case evalOf cfg l of
        Nothing -> Just (unlines
          [ "[" ++ lbl ++ "] no query-allocation figure for " ++ name ++ " in " ++ costLedgerFile ++ "; its line gains"
          , "  " ++ newFig
          , "  (or regenerate: " ++ updateCommand ++ ")" ])
        Just old
          | outOfBand evalFloor old alloc -> Just (unlines
              [ printf "[%s] query allocation %s, ledger %s (%.1fx %s; band %dx, floor %s)" lbl (sig2 alloc) (sig2 old)
                  (fromInteger (max old alloc) / fromInteger (max 1 (min old alloc)) :: Double)
                  (if alloc > old then "rise" else "fall" :: String) band (sig2 evalFloor)
              , "  The bytes the interpreter allocated answering this program's p()/cdf()/writeLogits rows"
              , "  (argmax rows aside), its compile forced beforehand. Deterministic: this is not load."
              , "  " ++ (if cfg == EvalO0
                  then "Only -O0 is measured here: if eval-O2 held, the optimizer was doing the sharing the IR lost."
                  else "If the compile figures (Corpus.CompileCost) held, the IR got cheaper to build than to run: an \
                       \enumeration done jointly that was nested, a value re-evaluated per use.")
              , "  Next:"
              , "    stack run -- -i " ++ ppl ++ (if cfg == EvalO0 then " -O 0" else "") ++ " -d compile -o /tmp/" ++ name ++ ".py -l python   # the IR"
              , "  If the change is intended, the line's " ++ lbl ++ " becomes " ++ newFig ++ " (or " ++ updateCommand ++ "),"
              , "  and the commit message names program, config, factor and cause (design compile-cost-ledger)." ])
          | otherwise -> Nothing
  where
    updateCommand = "NEST_UPDATE_COST_LEDGER=1 stack test haskell-dppl:test:haskell-dppl-test --ta '-p /Interpreter/'"

-- | The eval figures name only programs and configs the interpreter sweeps
-- measure.
evalStaleTest :: EvalRun -> TestTree
evalStaleTest run = testCase "the ledger's eval figures name only programs the interpreter sweeps measure" $
  unless (erUpdate run) $
    assertEqual ("eval figures in " ++ costLedgerFile ++ " no interpreter sweep measures (remove them, or regenerate)")
      [] (staleEvals run (erLedger run))

staleEvals :: EvalRun -> Ledger -> [String]
staleEvals run lg =
  [ n ++ " " ++ evalLabel cfg
  | (n, l) <- Map.toList (lgLines lg), cfg <- [EvalO2, EvalO0], isJust (evalOf cfg l)
  , cfg `notElem` Map.findWithDefault [] n (erCoverage run) ]

-- | After the run: the ten largest query allocations per config, the raw
-- figures (@NEST_EVAL_LEDGER_RAW=<file>@), and in update mode the ledger
-- rewritten: the eval figures that moved out of their band or were missing,
-- and the stale ones removed. The file is re-read first, so a concurrent
-- @Corpus.CompileCost@ rewrite is kept.
finishEvalRun :: EvalRun -> IO ()
finishEvalRun run = do
  measured <- readIORef (erMeasured run)
  unless (Map.null measured) $ do
    putStrLn "\nCompile-cost ledger: the ten largest interpreter query allocations per config"
    forM_ [EvalO2, EvalO0] $ \cfg -> do
      let top = take 10 (sortOn (Down . snd) [ (n, a) | ((n, c), a) <- Map.toList measured, c == cfg ])
      unless (null top) $
        putStrLn ("  " ++ evalLabel cfg ++ ": " ++ intercalate ", " [ n ++ " " ++ sig2 a | (n, a) <- top ])
  rawPath <- lookupEnv "NEST_EVAL_LEDGER_RAW"
  forM_ rawPath $ \path -> writeFile path $ unlines
    [ unwords [n, evalLabel cfg, show a] | ((n, cfg), a) <- Map.toList measured ]
  when (erUpdate run) $
    if not (evalComparable run)
      then putStrLn ("Compile-cost ledger: eval figures not written: the ledger is for " ++ lgToolchain (erLedger run)
                     ++ ", this build is " ++ toolchain ++ "; regenerate Corpus.CompileCost first")
      else do
        fresh <- readLedgerOr (erLedger run)
        let setMeasured ls ((n, cfg), a) = case Map.lookup n ls of
              Just l | maybe True (\old -> outOfBand evalFloor old a) (evalOf cfg l) -> Map.insert n (setEval cfg (Just a) l) ls
              _ -> ls
            withMeasured = foldl setMeasured (lgLines fresh) (Map.toList measured)
            unmeasurable = [ n | ((n, _), _) <- Map.toList measured, not (Map.member n (lgLines fresh)) ]
            dropStale n l = foldr (\cfg acc -> if cfg `elem` Map.findWithDefault [] n (erCoverage run) then acc else setEval cfg Nothing acc) l [EvalO2, EvalO0]
            lines' = Map.mapWithKey dropStale withMeasured
            changed = Map.size (Map.differenceWith (\a b -> if a == b then Nothing else Just a) lines' (lgLines fresh))
        when (lines' /= lgLines fresh) $ do
          let out = renderLedger fresh { lgLines = lines' }
          _ <- evaluate (length out)
          writeFile costLedgerFile out
        putStrLn ("Compile-cost ledger: " ++ show changed ++ " lines' eval figures written to " ++ costLedgerFile
                  ++ (if null unmeasurable then "" else "; no line yet (run the Corpus.CompileCost update first): " ++ unwords unmeasurable))

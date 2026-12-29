{-# LANGUAGE ScopedTypeVariables #-}
-- | The fixture sweep (design @ir-self-contained-test-suite@, S5): every
-- checked-in fixture ("SPLL.IR.Serialize"'s 'IRFixture', the compiler's IR
-- for one corpus program at the handover, with the interpreter's answers to
-- its queries) run on every backend, each answer compared against the
-- recorded one.
--
-- A fixture is the compiler's real output, so it carries the construct
-- combinations that real programs use and the IR fuzz generator may not
-- draw. It is data: this module sees no frontend. The backend's input is
-- what the compiler hands its backends: the handover IR, checked again here
-- ('checkIR' with the fixture's tabulated networks as externals), through
-- "SPLL.IRBackendPasses" at the default optimizer configuration.
--
-- * A network is its fixture's table ('TabulatedNeural'): each backend
--   defines it as a lookup of the inputs the interpreter's queries reached,
--   matched structurally with 'probTolerance' on floats. The harness writes a
--   tensor of rank 2 or more in a query argument or table entry as nested
--   lists ('nestTensors'); the backends have no literal of their own for it.
-- * A generate or writeLogits query replays its recorded draw streams
--   through the backend's @rand@/@randn@, as the IR fuzz generator's generate
--   bodies do, and is compared with the draw count.
-- * The batched backend answers the probability and integrate queries of
--   @main@, through the runtime's @bucketed@. A fixture it refuses is
--   tabulated by reason, not failed, and so is one with networks (the tables
--   have no batched form).
-- * A fixture with an 'ExpectedFailure' for a backend passes while that
--   backend disagrees and fails once it agrees.
-- * Impact analysis: a (backend, fixture) pair runs only when its key, a
--   hash of the fixture's text, the emitted module, the runtime, the
--   toolchain's version and this harness, differs from the keys of its last
--   three passes (@.stack-work/nest-ir-fixture-manifest@ under the @nest-ir@
--   root; @NEST_FULL_TESTS=1@ runs everything), so a revert or a branch
--   switch back hits.
module SPLL.TestKit.Fixtures
  ( Fixture(..)
  , loadFixture
  , loadFixtureDir
  , fixtureFiles
  , fixtureNetworks
  , fixtureChecked
  , scalarIR
  , batchedIR
  , fixtureSweepTests
  , fixtureValueAgrees
    -- * Fixtures built elsewhere (the compiler suite's live sweep)
  , FixtureRun
  , openFixtureRun
  , closeFixtureRun
  , fixtureRunFingerprint
  , fixtureRunPresence
  , fixtureFromIR
  , runFixtures
  , backends
  ) where

import Control.Concurrent.MVar (MVar, newMVar, modifyMVar, modifyMVar_, readMVar, newEmptyMVar, putMVar, takeMVar)
import Control.Exception (SomeException, evaluate, try, throwIO)
import Control.Monad (forM, when)
import qualified Crypto.Hash.SHA256 as SHA256
import qualified Data.ByteString.Char8 as BC
import qualified Data.ByteString.Lazy.Char8 as BLC
import qualified Data.ByteString as BS
import Data.Char (intToDigit)
import Data.Bits (shiftR, (.&.))
import Data.Foldable (toList)
import Data.List (intercalate, isSuffixOf, sort)
import Control.Concurrent (forkIO, getNumCapabilities)
import SPLL.TrySync (trySync)
import SPLL.IRUtil (irEnvNodeCount)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import System.Directory (doesDirectoryExist, doesFileExist, listDirectory, createDirectoryIfMissing, renameFile)
import System.Environment (lookupEnv)
import System.Exit (ExitCode(..))
import System.FilePath ((</>), makeRelative, takeDirectory)
import System.IO (hPutStrLn, stderr)
import System.IO.Temp (withSystemTempDirectory)
import Test.Tasty (TestTree, testGroup, withResource)
import Test.Tasty.HUnit (testCaseInfo, assertFailure)
import Text.Read (readMaybe)

import SPLL.IR.Value
import SPLL.IntermediateRepresentation
import SPLL.IR.Neural (oracleSignatures)
import SPLL.IR.Serialize
import SPLL.IRTypeCheck (CheckedIR, checkIR, checkedEnv, showIRTypeError)
import IRInterpreter (generateReplay)
import SPLL.IROptimizer (OptimizerConfig, defaultOptimizerConfig)
import SPLL.IRBackendPasses (scalarPasses, batchedPasses)
import qualified SPLL.CodeGenPyTorch as Py
import qualified SPLL.CodeGenJulia as Jl
import SPLL.CodeGenPyTorchBatched (generateFunctionsBatched)
import SPLL.TestKit.Answer (Answer(..), pythonSerializer, juliaSerializer, readNum, probAgrees, probTolerance)
import SPLL.TestKit.Runner (runtimeDir, findJulia, juliaTestFlags, noJulia, noTorch, runBounded, forcedSource,
                           stubTorch, qualifyConstructors, batchedRefusalReason, runModuleBatch, runOnTorchWorker)

-- ---------------------------------------------------------------------------
-- Loading

-- | A fixture file: its path relative to the fixture root, the digest of
-- its text, and what it parses to (lazily: an unchanged fixture is not
-- parsed, see "Impact analysis").
data Fixture = Fixture
  { fxPath :: FilePath
  , fxDigest :: String
  , fxParsed :: Either String IRFixture
  }

-- | Every @.fixture@ file under a directory, recursively, sorted.
fixtureFiles :: FilePath -> IO [FilePath]
fixtureFiles dir = do
  isDir <- doesDirectoryExist dir
  if not isDir then return [] else do
    entries <- sort <$> listDirectory dir
    fmap concat $ forM entries $ \e -> do
      let p = dir </> e
      sub <- doesDirectoryExist p
      if sub then fixtureFiles p
      else return [ p | ".fixture" `isSuffixOf` e ]

loadFixture :: FilePath -> FilePath -> IO Fixture
loadFixture root path = do
  bytes <- BS.readFile path
  let digest = hexDigest (SHA256.hash bytes)
  _ <- evaluate (length digest)
  return (Fixture (makeRelative root path) digest (parseFixture (BC.unpack bytes)))

loadFixtureDir :: FilePath -> IO [Fixture]
loadFixtureDir root = fixtureFiles root >>= mapM (loadFixture root)

fixtureNetworks :: IRFixture -> Set.Set String
fixtureNetworks fx = Set.fromList (map tnName (fxNeurals fx))

-- | The fixture's IR, checked with its networks as externals.
fixtureChecked :: IRFixture -> Either String CheckedIR
fixtureChecked fx = either (Left . showIRTypeError) Right
  (checkIR (oracleSignatures (fixtureOracle fx)) (fxEnv fx))

-- | What the scalar backends get: the handover IR through the default passes.
scalarIR :: IRFixture -> CheckedIR -> CheckedIR
scalarIR fx = scalarPasses defaultOptimizerConfig (fixtureNetworks fx)

-- | What the batched backend gets.
batchedIR :: IRFixture -> CheckedIR -> CheckedIR
batchedIR fx = batchedPasses defaultOptimizerConfig (fixtureNetworks fx)

-- ---------------------------------------------------------------------------
-- Comparing

-- | The interpreter's recorded answer against a backend's: a 'VError' answer
-- wants a raise, a value wants @_ser@ tokens that match it ('valueTokens'),
-- floats within 'probAgrees' and with the sign of a zero.
judgeAnswer :: IRValue -> Answer -> Either String ()
judgeAnswer expected a = case (expected, a) of
  (VError _, Raised _) -> Right ()
  (VError m, _) -> Left ("the interpreter raises (" ++ m ++ "), the backend answers " ++ showAnswer a)
  (_, Raised m) -> Left ("the backend raises: " ++ m)
  (_, Sampled toks) -> either (Left . ("values differ: " ++)) Right (fixtureValueAgrees expected toks)
  _ -> Left ("unexpected answer " ++ show a)
  where showAnswer (Sampled toks) = unwords (take 12 toks)
        showAnswer x = show x

-- | An 'IRValue' against @_ser@ tokens. An int token at a float slot
-- matches numerically (Python's @sign@ answers ints), a float token at an int
-- slot does not. A list is an inference list (@c@/@n@ tokens) or, as
-- a network's logit vector, a plain one (@v@).
fixtureValueAgrees :: IRValue -> [String] -> Either String ()
fixtureValueAgrees v0 toks0 = case go v0 toks0 of
  Right [] -> Right ()
  Right rest -> Left ("tokens left over: " ++ unwords (take 8 rest))
  Left why -> Left why
  where
    go v toks = case (v, toks) of
      (VFloat x, ('f' : s) : rest) | Just y <- readNum s, floatAgrees x y -> Right rest
      (VFloat x, ('i' : s) : rest) | Just y <- readMaybe s :: Maybe Integer, probAgrees x (fromIntegral y) -> Right rest
      (VInt x, ('i' : s) : rest) | readMaybe s == Just (toInteger x) -> Right rest
      (VBool True, "b1" : rest) -> Right rest
      (VBool False, "b0" : rest) -> Right rest
      (VUnit, "u" : rest) -> Right rest
      (VTuple a b, "t" : rest) -> go a rest >>= go b
      (VEither (Left a), "l" : rest) -> go a rest
      (VEither (Right b), "r" : rest) -> go b rest
      (VList EmptyList, "n" : rest) -> Right rest
      (VList (ListCont x xs), "c" : rest) -> go x rest >>= go (VList xs)
      (VList l, ('v' : k) : rest) | readMaybe k == Just (length (toList l)) -> many (toList l) rest
      (VTensor _ xs, ('v' : k) : rest) | readMaybe k == Just (length xs) -> many xs rest
      (VADT ctor fs, ('a' : name) : k : rest)
        | name == ctor || name == Py.pyMangle ctor || name == Jl.juliaMangle ctor
        , readMaybe k == Just (length fs) -> many fs rest
      _ -> Left (take 200 (show v) ++ " against " ++ unwords (take 8 toks))
    many [] toks = Right toks
    many (x : xs) toks = go x toks >>= many xs
    floatAgrees a b
      | a == 0 && b == 0 = isNegativeZero a == isNegativeZero b
      | otherwise = probAgrees a b

-- ---------------------------------------------------------------------------
-- Backends

-- | A fixture ready for the backends: its index in the sweep, the fixture,
-- and the IR each backend family gets ('Left' when the fixture does not
-- parse or check, which fails it on every backend).
data Prepared = Prepared
  { pIndex :: Int
  , pFixture :: Fixture
  , pIR :: Maybe (Either String (IRFixture, CheckedIR, CheckedIR))
    -- ^ fixture, scalar IR, batched IR; 'Nothing' when no backend needs it
    -- (unchanged on every one, see "Impact analysis")
  }

prepare :: OptimizerConfig -> Fixture -> Either String (IRFixture, CheckedIR, CheckedIR)
prepare conf f = do
  fx <- either (Left . ("stale or malformed: " ++)) Right (fxParsed f)
  checked <- either (Left . ("the fixture's IR fails the checker: " ++)) Right (fixtureChecked fx)
  let nets = fixtureNetworks fx
  return (fx, scalarPasses conf nets checked, batchedPasses conf nets checked)

-- | A value as the harness writes it in a literal: each tensor of rank 2 or
-- more as a rank-1 tensor of its rows, which the backends' renderers spell as
-- nested lists. Harness data only: how a backend itself represents such a
-- tensor is undecided (docs-repo task
-- tensor-values-beyond-rank1-in-text-backends), and an emitted module only
-- hands a network input on to its table. A tensor whose element count does not
-- match its shape is left as it is, for the renderer to refuse.
nestTensors :: IRValue -> IRValue
nestTensors v = case v of
  VTensor sh@(outer : inner@(_ : _)) xs | length xs == shapeNumel sh ->
    let n = shapeNumel inner
    in VTensor [outer] [ nestTensors (VTensor inner (take n (drop (i * n) xs))) | i <- [0 .. extentSize outer - 1] ]
  VTensor sh xs -> VTensor sh (map nestTensors xs)
  VTuple a b -> VTuple (nestTensors a) (nestTensors b)
  VEither (Left a) -> VEither (Left (nestTensors a))
  VEither (Right b) -> VEither (Right (nestTensors b))
  VADT c fs -> VADT c (map nestTensors fs)
  VList l -> VList (nestList l)
  _ -> v
  where
    nestList (ListCont x r) = ListCont (nestTensors x) (nestList r)
    nestList l = l

pyLiteral, juliaLiteral :: IRValue -> String
pyLiteral = Py.pyVal . nestTensors
juliaLiteral = Jl.juliaVal . nestTensors

-- | The query's call on a scalar backend.
pyCall :: FixtureQuery -> String
pyCall q = Py.pyMangle (fqGroup q) ++ "." ++ method (fqKind q) ++ "(" ++ intercalate ", " (map pyLiteral (fqArgs q)) ++ ")"
  where method k = case k of
          QProbability -> "forward"
          QIntegrate -> "integrate"
          QGenerate -> "generate"
          QWriteLogits -> "writeLogits"

jlFunction :: FixtureQuery -> String
jlFunction q = Jl.juliaMangle (fqGroup q) ++ case fqKind q of
  QProbability -> "_prob"
  QIntegrate -> "_integ"
  QGenerate -> "_gen"
  QWriteLogits -> "_writeLogits"

replayed :: FixtureQuery -> Bool
replayed q = fqKind q `elem` [QGenerate, QWriteLogits]

streamLiteral :: [Double] -> String
streamLiteral xs = "[" ++ intercalate ", " (map Py.pyDouble xs) ++ "]"

-- | The structural match of a network input against a table key, shared by
-- the Python driver's tables.
pythonTables :: [String]
pythonTables =
  [ "def _nest_match(a, b):"
  , "    if isinstance(b, bool) or isinstance(a, bool): return a == b"
  , "    if isinstance(b, (int, float)) and isinstance(a, (int, float)):"
  , "        if a == b: return True"
  , "        return abs(a - b) <= " ++ show probTolerance ++ " * max(1.0, abs(a), abs(b))"
  , "    if isinstance(b, _pl.T) and isinstance(a, _pl.T): return _nest_match(a.t1, b.t1) and _nest_match(a.t2, b.t2)"
  , "    if isinstance(b, (_pl.Left, _pl.Right)) and type(a) is type(b): return _nest_match(a.val, b.val)"
  , "    if isinstance(b, list) and isinstance(a, (list, tuple)):"
  , "        return len(a) == len(b) and all(_nest_match(x, y) for x, y in zip(a, b))"
  , "    if isinstance(b, _pl.ConsInferenceList) and isinstance(a, _pl.ConsInferenceList):"
  , "        return _nest_match(a.value, b.value) and _nest_match(a.next, b.next)"
  , "    return a == b"
  , "def _nest_table(name, rows):"
  , "    def net(x):"
  , "        for k, v in rows:"
  , "            if _nest_match(x, k): return v"
  , "        raise Exception('fixture network ' + name + ' has no table entry for ' + repr(x))"
  , "    return net"
  ]

pythonDriver :: [(Int, IRFixture)] -> FilePath -> [(Int, FilePath)] -> String
pythonDriver fixtures projectDir entries = unlines $
  [ "import sys, signal"
  , "sys.path.insert(0, " ++ show projectDir ++ ")"
  , "import pythonLib as _pl"
  , "from pythonLib import *"
  , "sys.setrecursionlimit(20000)"
  , "class _Timeout(Exception): pass"
  , "def _alarm(signum, frame): raise _Timeout('query exceeded its time limit')"
  , "signal.signal(signal.SIGALRM, _alarm)"
  , "def _out(s):"
  , "    sys.stdout.write(s + '\\n'); sys.stdout.flush()"
  , "def _msg(e):"
  , "    return (type(e).__name__ + ': ' + str(e)).replace('\\n', ' ')[:400]"
  , "_D = {'u': [], 'n': [], 'iu': 0, 'in': 0, 'k': 0}"
  , "def _draw(which):"
  , "    i = 'i' + which"
  , "    if _D[i] >= len(_D[which]): raise Exception('draw stream exhausted')"
  , "    x = _D[which][_D[i]]; _D[i] += 1; _D['k'] += 1"
  , "    return x"
  , "def _rand(): return _draw('u')"
  , "def _randn(): return _draw('n')"
  ] ++ pythonSerializer ++ pythonTables ++ concatMap entry entries
  where
    entry (i, path) = case lookup i fixtures of
      Nothing -> []
      Just fx ->
        [ "_ns = {}"
        , "try:"
        ] ++ [ "    _ns[" ++ show (Py.pyMangle (tnName tn)) ++ "] = _nest_table(" ++ show (tnName tn) ++ ", ["
               ++ intercalate ", " [ "(" ++ pyLiteral k ++ ", " ++ pyLiteral v ++ ")" | (k, v) <- tnTable tn ] ++ "])"
             | tn <- fxNeurals fx ] ++
        [ "    exec(compile(open(" ++ show path ++ ").read(), " ++ show path ++ ", 'exec'), _ns)"
        , "    _ns['rand'] = _rand; _ns['randn'] = _randn"
        , "    _loaded = True"
        , "except BaseException as _e:"
        , "    _out('L " ++ show i ++ " ' + _msg(_e))"
        , "    _loaded = False"
        , "if _loaded:"
        ] ++ concat (zipWith (query i) [0 :: Int ..] (fxQueries fx)) ++ ["    pass"]
    query i j q =
      [ "    try:"
      , "        _D['u'] = " ++ streamLiteral (fst (fqDraws q)) ++ "; _D['n'] = " ++ streamLiteral (snd (fqDraws q))
      , "        _D['iu'] = 0; _D['in'] = 0; _D['k'] = 0"
      , "        signal.setitimer(signal.ITIMER_REAL, 20.0)"
      , "        _r = eval(" ++ show (pyCall q) ++ ", _ns)"
      , "        signal.setitimer(signal.ITIMER_REAL, 0)"
      , "        _out('S " ++ show i ++ " " ++ show j ++ " ' + " ++ (if replayed q then "'t i' + str(_D['k']) + ' ' + " else "") ++ "_ser(_r, _ns))"
      , "    except BaseException as _e:"
      , "        signal.setitimer(signal.ITIMER_REAL, 0)"
      , "        _out('E " ++ show i ++ " " ++ show j ++ " ' + _msg(_e))"
      ]

-- | The Julia twin of 'pythonTables'.
juliaTables :: [String]
juliaTables =
  [ "_nest_match(a::Bool, b::Bool) = a == b"
  , "_nest_match(a::Number, b::Number) = a == b || abs(a - b) <= " ++ show probTolerance ++ " * max(1.0, abs(a), abs(b))"
  , "_nest_match(a::JuliaSPPLLib.T, b::JuliaSPPLLib.T) = _nest_match(a.t1, b.t1) && _nest_match(a.t2, b.t2)"
  , "_nest_match(a::JuliaSPPLLib.Left, b::JuliaSPPLLib.Left) = _nest_match(a.val, b.val)"
  , "_nest_match(a::JuliaSPPLLib.Right, b::JuliaSPPLLib.Right) = _nest_match(a.val, b.val)"
  , "_nest_match(a::AbstractVector, b::AbstractVector) = length(a) == length(b) && all(_nest_match(x, y) for (x, y) in zip(a, b))"
  , "_nest_match(a::JuliaSPPLLib.ConsInferenceList, b::JuliaSPPLLib.ConsInferenceList) = _nest_match(a.value, b.value) && _nest_match(a.next, b.next)"
  , "_nest_match(a, b) = isequal(a, b)"
  , "function _nest_lookup(name, rows, x)"
  , "  for (k, v) in rows"
  , "    _nest_match(x, k) && return v"
  , "  end"
  , "  error(\"fixture network \" * name * \" has no table entry for \" * repr(x))"
  , "end"
  ]

juliaDriver :: [(Int, IRFixture)] -> FilePath -> [(Int, FilePath)] -> String
juliaDriver fixtures projectDir entries = unlines $
  [ "include(" ++ show (projectDir </> "juliaLib.jl") ++ ")"
  , "using .JuliaSPPLLib"
  , "_msg(e) = first(replace(sprint(showerror, e), '\\n' => ' '), 400)"
  , "const _DU = Float64[]"
  , "const _DN = Float64[]"
  , "const _DI = [0, 0, 0]"
  , "function _jdraw(xs, k)"
  , "  _DI[k] >= length(xs) && error(\"draw stream exhausted\")"
  , "  _DI[k] += 1; _DI[3] += 1"
  , "  return xs[_DI[k]]"
  , "end"
  , "_jrand() = _jdraw(_DU, 1)"
  , "_jrandn() = _jdraw(_DN, 2)"
  ] ++ juliaSerializer ++ juliaTables ++ concatMap entry entries
  where
    entry (i, path) = case lookup i fixtures of
      Nothing -> []
      Just fx ->
        [ "try"
        , "  include(" ++ show path ++ ")"
        , "catch e"
        , "  println(\"L " ++ show i ++ " \", _msg(e)); flush(stdout)"
        , "end"
        ] ++ concat (zipWith (query i) [0 :: Int ..] (fxQueries fx))
    query i j q =
      let modName = "Prog" ++ show i
      in [ "try"
         , "  empty!(_DU); append!(_DU, Float64" ++ streamLiteral (fst (fqDraws q)) ++ ")"
         , "  empty!(_DN); append!(_DN, Float64" ++ streamLiteral (snd (fqDraws q)) ++ ")"
         , "  _DI .= 0"
         , "  r = Base.invokelatest(" ++ intercalate ", " ((modName ++ "." ++ jlFunction q) : map (juliaLiteral . qualifyConstructors modName) (fqArgs q)) ++ ")"
         , "  println(\"S " ++ show i ++ " " ++ show j ++ " \", " ++ (if replayed q then "\"t i\", _DI[3], \" \", " else "") ++ "join(_ser(r, String[]), \" \")); flush(stdout)"
         , "catch e"
         , "  println(\"E " ++ show i ++ " " ++ show j ++ " \", _msg(e)); flush(stdout)"
         , "end" ]

-- | A Julia program module: the runtime's draws replaced by the replay, and
-- the fixture's networks as tables (after the source, which defines the ADT
-- structs a key may name).
juliaModule :: Int -> IRFixture -> String -> String
juliaModule i fx src = unlines $
  [ "module Prog" ++ show i
  , "using ..JuliaSPPLLib"
  , "rand() = Main._jrand()"
  , "randn() = Main._jrandn()"
  , src
  ] ++ [ Jl.juliaMangle (tnName tn) ++ "(x) = Main._nest_lookup(" ++ show (tnName tn) ++ ", ["
         ++ intercalate ", " [ "(" ++ juliaLiteral k ++ ", " ++ juliaLiteral v ++ ")" | (k, v) <- tnTable tn ] ++ "], x)"
       | tn <- fxNeurals fx ] ++
  [ "end" ]

-- ---------------------------------------------------------------------------
-- The batched backend

-- | The batched calls of a fixture: per (kind, parameters) of @main@'s
-- probability and integrate queries, the points and their query indices.
batchedCalls :: IRFixture -> [(QueryKind, [IRValue], [(Int, IRValue, IRValue)])]
batchedCalls fx = Map.elems (Map.fromListWith (\new old -> let (k, ps, xs) = old; (_, _, ys) = new in (k, ps, xs ++ ys))
  [ ((show (fqKind q), show params), (fqKind q, params, [(j, sample, fqAnswer q)]))
  | (j, q) <- zip [0 :: Int ..] (fxQueries fx)
  , fqGroup q == "main", fqKind q `elem` [QProbability, QIntegrate]
  , (sample : params) <- [fqArgs q] ])

batchedDriver :: [(Int, IRFixture, String)] -> FilePath -> String
batchedDriver cases projectDir = unlines $
  [ "import sys, signal"
  , "sys.path.insert(0, " ++ show projectDir ++ ")"
  , "import torch"
  , "import pythonLibBatched as _plb"
  , "sys.setrecursionlimit(20000)"
  , "class _Timeout(Exception): pass"
  , "def _alarm(signum, frame): raise _Timeout('batch exceeded its time limit')"
  , "signal.signal(signal.SIGALRM, _alarm)"
  , "def _out(s):"
  , "    sys.stdout.write(s + '\\n'); sys.stdout.flush()"
  , "def _msg(e):"
  , "    return (type(e).__name__ + ': ' + str(e)).replace('\\n', ' ')[:400]"
  , "def _bser(v, k):"
  , "    out = []"
  , "    def go(v):"
  , "        if isinstance(v, _plb.T): out.append('t'); go(v.t1); go(v.t2)"
  , "        elif torch.is_tensor(v): go((v[k] if v.dim() > 0 else v).item())"
  , "        elif isinstance(v, bool): out.append('b1' if v else 'b0')"
  , "        elif isinstance(v, int): out.append('i' + repr(v))"
  , "        elif isinstance(v, float): out.append('f' + repr(v))"
  , "        else: out.append('?' + type(v).__name__)"
  , "    go(v)"
  , "    return ' '.join(out)"
  ] ++ concatMap entry cases
  where
    entry (i, fx, src) =
      [ "_ns = {}"
      , "try:"
      , "    exec(compile(" ++ show src ++ ", " ++ show ("fixture" ++ show i) ++ ", 'exec'), _ns)"
      , "    _loaded = True"
      , "except BaseException as _e:"
      , "    _loaded = False"
      , "    _out('L " ++ show i ++ " module did not load: ' + _msg(_e))"
      , "if _loaded:"
      ] ++ concatMap (call i) (batchedCalls fx) ++ ["    pass"]
    call i (kind, params, points) =
      let method = if kind == QProbability then "forward" else "integrate"
          invoke ps = "bucketed(main." ++ method ++ ", [" ++ intercalate ", " (map Py.pyVal ps) ++ "]"
                      ++ concatMap ((", " ++) . Py.pyVal) params ++ ")"
          n = length points
      -- The whole batch in one call; if that raises (one point's NaN fails
      -- the whole return), each point alone, so the raise is the point's.
      in [ "    try:"
         , "        signal.setitimer(signal.ITIMER_REAL, 30.0)"
         , "        _r = eval(" ++ show (invoke [ s | (_, s, _) <- points ]) ++ ", _ns)"
         , "        signal.setitimer(signal.ITIMER_REAL, 0)"
         , "        for _k, _j in enumerate(" ++ show [ j | (j, _, _) <- points ] ++ "):"
         , "            try:"
         , "                _out('S " ++ show i ++ " ' + str(_j) + ' ' + _bser(_r, _k))"
         , "            except BaseException as _e:"
         , "                _out('E " ++ show i ++ " ' + str(_j) + ' ' + _msg(_e))"
         , "    except BaseException as _e:"
         , "        signal.setitimer(signal.ITIMER_REAL, 0)"
         ] ++ concat
         [ [ "        try:"
           , "            signal.setitimer(signal.ITIMER_REAL, 30.0)"
           , "            _r = eval(" ++ show (invoke [s]) ++ ", _ns)"
           , "            signal.setitimer(signal.ITIMER_REAL, 0)"
           , "            _out('S " ++ show i ++ " " ++ show j ++ " ' + _bser(_r, 0))"
           , "        except BaseException as _e:"
           , "            signal.setitimer(signal.ITIMER_REAL, 0)"
           , "            _out('E " ++ show i ++ " " ++ show j ++ " ' + _msg(_e))" ]
         | n > 0, (j, s, _) <- points ]

-- ---------------------------------------------------------------------------
-- Impact analysis

-- | The manifest of passes, and what every key holds besides the fixture.
data Manifest = Manifest
  { mLabel :: String     -- ^ the sweep's name, for the summary line
  , mHarness :: String   -- ^ 'harnessFingerprint'
  , mSource :: String    -- ^ 'sourceFingerprint'
  , mFile :: FilePath
  , mFull :: Bool
  , mOld :: Map.Map String [String]   -- ^ slot -> its kept keys, most recent first
  , mNew :: MVar (Map.Map String String)
  , mStats :: MVar (Map.Map String (Int, Int))   -- ^ backend -> (run, unchanged)
  }

-- | v2 holds up to 'keptKeys' rows per slot, most recent first. A v1 file
-- (one row per slot, the same row format) is read as one key per slot.
manifestHeader :: String
manifestHeader = "nest-ir-fixture-manifest v2"

acceptedHeaders :: [String]
acceptedHeaders = [manifestHeader, "nest-ir-fixture-manifest v1"]

-- | How many passing keys a slot keeps.
keptKeys :: Int
keptKeys = 3

-- | The manifest of the checked-in fixtures' sweep.
fixtureManifestFile :: IO FilePath
fixtureManifestFile = do
  root <- runtimeDir
  return (root </> ".stack-work" </> "nest-ir-fixture-manifest")

openFixtureManifest :: String -> FilePath -> IO Manifest
openFixtureManifest label file = do
  full <- (`elem` [Just "1", Just "true", Just "yes"]) <$> lookupEnv "NEST_FULL_TESTS"
  old <- readManifestFile file
  newVar <- newMVar Map.empty
  statsVar <- newMVar Map.empty
  harness <- harnessFingerprint
  source <- sourceFingerprint
  return (Manifest label harness source file full old newVar statsVar)

readManifestFile :: FilePath -> IO (Map.Map String [String])
readManifestFile file = do
  exists <- doesFileExist file
  if not exists then return Map.empty else do
    r <- trySync (readFile file >>= \s -> evaluate (length s) >> return s)
    return $ case r of
      Right s | (h : rows) <- lines s, h `elem` acceptedHeaders ->
        -- rows of a slot are in recency order; keep it
        Map.map (take keptKeys) (Map.fromListWith (flip (++))
          [ (slot, [key]) | row <- rows, (slot, '\t' : key) <- [break (== '\t') row] ])
      Right _ -> Map.empty
      Left (_ :: SomeException) -> Map.empty

-- | Record the passes of this run on top of what the file holds now (another
-- sweep sharing the file may have written since this one opened it), each
-- the most recent key of its slot, and print the per-backend summary.
flushFixtureManifest :: Manifest -> IO ()
flushFixtureManifest m = do
  new <- readMVar (mNew m)
  stats <- readMVar (mStats m)
  when (not (Map.null new)) $ do
    current <- readManifestFile (mFile m)
    let merged = Map.foldrWithKey (\slot key -> Map.alter (Just . promote key . concat) slot) current new
        promote key old = take keptKeys (key : filter (/= key) old)
        tmp = mFile m ++ ".tmp"
    createDirectoryIfMissing True (takeDirectory (mFile m))
    writeFile tmp (unlines (manifestHeader : [ slot ++ "\t" ++ key | (slot, keys) <- Map.toList merged, key <- keys ]))
    renameFile tmp (mFile m)
  when (not (Map.null stats)) $
    hPutStrLn stderr ("Impact analysis -- " ++ mLabel m ++ ": " ++ intercalate "; "
      [ b ++ ": " ++ show u ++ " unchanged, " ++ show r ++ " run" | (b, (r, u)) <- Map.toList stats ])

-- | Has this slot this key from one of its kept passes (and is the run not a
-- full one)? A hit is recorded again ('record'; an unchanged pair passes), so
-- its key becomes the slot's most recent.
unchanged :: Manifest -> String -> String -> Bool
unchanged m slot key = not (mFull m) && key `elem` Map.findWithDefault [] slot (mOld m)

record :: Manifest -> [(String, String)] -> IO ()
record m kvs = do
  -- Forced here: an unforced key holds its fixture and the emitted module, and
  -- the flush would then render and hash those of the whole run together.
  mapM_ (\(slot, key) -> evaluate (length slot + length key)) kvs
  modifyMVar_ (mNew m) (\new -> return (foldr (uncurry Map.insert) new kvs))

hashKey :: [String] -> String
hashKey parts = hexDigest (SHA256.hash (BC.pack (intercalate "\0" parts)))

hexDigest :: BS.ByteString -> String
hexDigest = concatMap hex . BS.unpack
  where hex w = [intToDigit (fromIntegral (w `shiftR` 4)), intToDigit (fromIntegral (w .&. 15))]

-- | Fingerprint of this harness: the testkit modules it runs on, read from
-- the @nest-ir@ root. Computed once, where the sweep's resource is acquired
-- (not as a shared lazy value several tests force: docs/testing.md, "Test
-- suite time").
harnessFingerprint :: IO String
harnessFingerprint = do
  root <- runtimeDir
  srcs <- forM [("testkit", "Fixtures.hs"), ("runner", "Answer.hs"), ("runner", "Runner.hs")] $ \(dir, f) -> do
    let p = root </> dir </> "SPLL" </> "TestKit" </> f
    ok <- doesFileExist p
    if ok then readFile p >>= \s -> evaluate (length s) >> return s else return ("missing " ++ f)
  return (hashKey ("fixture-sweep v1" : srcs))

-- | Fingerprint of the IR package's source (the checker, the passes, the
-- interpreter that judges a replayed query, the codegens): a fixture whose
-- text, toolchain and harness are unchanged and whose backend saw this
-- source when it passed is not even parsed again.
sourceFingerprint :: IO String
sourceFingerprint = do
  root <- runtimeDir
  files <- fmap concat (mapM (\d -> hsFiles (root </> d)) ["src"])
  srcs <- forM files $ \f -> readFile f >>= \s -> evaluate (length s) >> return (makeRelative root f ++ s)
  return (hashKey srcs)
  where
    hsFiles d = do
      isDir <- doesDirectoryExist d
      if not isDir then return [] else do
        es <- sort <$> listDirectory d
        fmap concat $ forM es $ \e -> do
          sub <- doesDirectoryExist (d </> e)
          if sub then hsFiles (d </> e) else return [ d </> e | ".hs" `isSuffixOf` e ]

toolFingerprint :: FilePath -> [String] -> [FilePath] -> IO String
toolFingerprint exe args runtimes = do
  (_, out, err) <- runBounded exe args
  root <- runtimeDir
  rts <- mapM (\f -> readFile (root </> f) >>= \s -> evaluate (length s) >> return s) runtimes
  return (hashKey (exe : out : err : rts))

-- ---------------------------------------------------------------------------
-- The sweep

-- | One backend's verdict on one fixture: the queries it disagreed on (by
-- index, with why), or why it was not run.
data Verdict = Judged [(Int, String)] | Unchanged | Refused String | Broken String

-- | A verdict against the fixture's expected failures for the backend:
-- 'Left' is the failure to report, 'Right' whether a known failure held.
-- An expectation without queries covers the whole fixture; with queries,
-- a disagreement elsewhere is a failure, and so is agreement on all of
-- them ("may be fixed").
assess :: String -> Prepared -> Verdict -> Either String Bool
assess backend p v = case v of
  Broken why -> Left why
  Judged ds ->
    let unexpected = [ d | d@(j, _) <- ds, not (any (covers j) expected) ]
        fixed = [ e | e <- expected, not (any (\(j, _) -> coversQ e j) ds) ]
    in case (unexpected, fixed) of
         ([], []) -> Right (not (null expected))
         ([], e : _) -> Left ("agrees on " ++ backend ++ " now where it was expected to fail ("
                              ++ efTicket e ++ (if null (efQueries e) then "" else ", queries " ++ show (efQueries e))
                              ++ "); may be fixed")
         (us, _) -> Left (intercalate "\n    " [ "query " ++ show j ++ " " ++ why | (j, why) <- take 3 us ])
  _ -> Right False
  where
    expected = case pIR p of
      Just (Right (fx, _, _)) -> [ e | e <- fxExpectedFailures fx, efBackend e == backend ]
      _ -> []
    covers j e = coversQ e j
    coversQ e j = null (efQueries e) || j `elem` efQueries e

-- | A backend's toolchain: the executable and its fingerprint, or why
-- there is none.
type Toolchain = Either (Maybe String) (FilePath, String)

-- | What the shards share, built once when the sweep's resource is acquired.
data Sweep = Sweep
  { swManifest :: Manifest
  , swTools :: [(String, Toolchain)]
  , swFixtures :: [Prepared]
  }

backends :: [String]
backends = ["python", "julia", "batched"]

-- | The first-level key of a (backend, fixture) pair: what is known before
-- the fixture is parsed.
quickSlot :: String -> Prepared -> String
quickSlot backend p = "quick:" ++ backend ++ ":" ++ fxPath (pFixture p)

quickKey :: Manifest -> OptimizerConfig -> String -> String -> Prepared -> String
quickKey m conf backend tool p = hashKey [mHarness m, mSource m, show conf, backend, tool, fxDigest (pFixture p)]

-- | The fixture sweep over a directory (relative to the @nest-ir@ root), as
-- tasty groups per backend, each fixture list split into shards so the
-- backends' processes run in parallel.
fixtureSweepTests :: String -> FilePath -> TestTree
fixtureSweepTests label dir =
  withResource acquire (flushFixtureManifest . swManifest) $ \getEnv ->
    testGroup label [ testGroup b [ shard getEnv b k | k <- [0 .. shards - 1] ] | b <- backends ]
  where
    shards = 4 :: Int
    conf = defaultOptimizerConfig
    acquire = do
      root <- runtimeDir
      fs <- loadFixtureDir (root </> dir)
      m <- fixtureManifestFile >>= openFixtureManifest label
      tools <- forM backends $ \b -> (,) b <$> toolchain b
      let unprepared = zipWith (\i f -> Prepared i f Nothing) [0 ..] fs
          needed p = or [ not (unchanged m (quickSlot b p) (quickKey m conf b tool p)) | (b, Right (_, tool)) <- tools ]
          withIR = [ if needed p then p { pIR = Just (prepare conf (pFixture p)) } else p | p <- unprepared ]
      -- Parsed, checked and put through the passes here, in parallel and to
      -- the end, so no test forces a value another test shares.
      ps <- parallelForced (\p -> maybe 0 (either length (\(_, a, b) -> checkedEnvSize a + checkedEnvSize b)) (pIR p)) withIR
      return (Sweep m tools ps)
    shard getEnv backend k = testCaseInfo ("shard " ++ show k) $ do
      sw <- getEnv
      let mine = [ p | p <- swFixtures sw, pIndex p `mod` shards == k ]
      case lookup backend (swTools sw) of
        Just (Right tool) -> runBackend (swManifest sw) conf backend tool mine >>= report backend
        Just (Left (Just msg)) -> assertFailure msg >> return ""
        _ -> return ("skipped: no toolchain for " ++ backend)

-- ---------------------------------------------------------------------------
-- Fixtures built elsewhere

-- | A run over fixtures a caller builds (the compiler suite's live sweep
-- builds them from the current compiler's output): a manifest of its own and
-- the toolchains, found once, on first use.
data FixtureRun = FixtureRun
  { frManifest :: Manifest
  , frTools :: MVar (Maybe [(String, Toolchain)])
  }

-- | Open a run: its name (for the summary line) and its manifest file.
openFixtureRun :: String -> FilePath -> IO FixtureRun
openFixtureRun label file = FixtureRun <$> openFixtureManifest label file <*> newMVar Nothing

-- | Record the run's passes and print its summary.
closeFixtureRun :: FixtureRun -> IO ()
closeFixtureRun = flushFixtureManifest . frManifest

runTools :: FixtureRun -> IO [(String, Toolchain)]
runTools fr = modifyMVar (frTools fr) $ \held -> case held of
  Just tools -> return (held, tools)
  Nothing -> do
    tools <- forM backends $ \b -> (,) b <$> toolchain b
    return (Just tools, tools)

-- | What a backend's answer on a fixture depends on besides the fixture:
-- this harness, the IR package's source and every toolchain (with its
-- runtime). A caller that skips a fixture whose IR is unchanged keys it
-- with this too.
fixtureRunFingerprint :: FixtureRun -> IO String
fixtureRunFingerprint fr = do
  tools <- runTools fr
  let m = frManifest fr
  return (hashKey (mHarness m : mSource m : [ b ++ "=" ++ either (maybe "absent" ("broken " ++)) snd t | (b, t) <- tools ]))

-- | Which backends this run can run (a toolchain found, whatever its
-- version), for a key that should not change with a toolchain's version but
-- must not record a pass made without one of the backends.
fixtureRunPresence :: FixtureRun -> IO String
fixtureRunPresence fr = do
  tools <- runTools fr
  return (unwords [ b ++ "=" ++ either (maybe "absent" (const "broken")) (const "present") t | (b, t) <- tools ])

-- | A fixture held in memory: its slot name and its IR. The digest is that of
-- its 'show', hashed as it is made. Not of its serialized text: laying that
-- out ('serializeFixture') holds the whole term's tokens, gigabytes for a
-- fixture of 5 MB (@wideTupleTypeCheck@).
fixtureFromIR :: String -> IRFixture -> Fixture
fixtureFromIR name fx = Fixture name (hexDigest (SHA256.hashlazy (BLC.pack (show fx)))) (Right fx)

-- | Run each fixture on the backends listed with it (of 'backends'), one
-- process per backend, with the handover IR put through the backend passes
-- at the given optimizer configuration. Answers the failures, each with the
-- path of its fixture (a disagreement, a fixture that does not check; a
-- missing toolchain fails every fixture of the backend), and a summary line per
-- backend.
runFixtures :: FixtureRun -> OptimizerConfig -> [(Fixture, [String])] -> IO ([(FilePath, String)], String)
runFixtures fr conf items = do
  tools <- runTools fr
  let prepared = [ (Prepared i f (Just (prepare conf f)), bs) | (i, (f, bs)) <- zip [0 ..] items ]
  results <- forM backends $ \b -> do
    let mine = [ p | (p, bs) <- prepared, b `elem` bs ]
    if null mine then return Nothing else Just <$> case lookup b tools of
      Just (Right tool) -> do
        vs <- runBackend (frManifest fr) conf b tool mine
        return $ case summarize b vs of
          Left (failures, summary) -> ([ (path, b ++ ": " ++ why) | (path, why) <- failures ], b ++ ": " ++ summary)
          Right summary -> ([], b ++ ": " ++ summary)
      Just (Left (Just msg)) -> return ([ (fxPath (pFixture p), msg) | p <- mine ], b ++ ": no toolchain")
      _ -> return ([], b ++ ": skipped, no toolchain")
  let rs = [ r | Just r <- results ]
  return (concatMap fst rs, intercalate "; " (map snd rs))

-- | Find a backend's toolchain. A missing julia or torch fails unless
-- @NEST_SKIP_JULIA=1@ ('noJulia') or @NEST_SKIP_TORCH=1@ ('noTorch') skips it.
toolchain :: String -> IO Toolchain
toolchain backend = case backend of
  "python" -> fp "python3" ["--version"] ["pythonLib.py"]
  "julia" -> findJulia >>= \r -> case r of
    Nothing -> Left <$> noJulia "Fixtures.julia"
    Just exe -> fp exe ["--version"] ["juliaLib.jl"]
  -- Torch is found by its installed version, not by importing it (1.5 s,
  -- twice, on a run where every fixture is unchanged); a python that has
  -- the metadata but cannot import torch fails the run that needs it.
  _ -> torchCandidate >>= \r -> case r of
    Nothing -> Left <$> noTorch "Fixtures.batched"
    Just exe -> fp exe torchVersion ["pythonLibBatched.py", "pythonLib.py"]
  where
    fp exe args rts = (\t -> Right (exe, t)) <$> toolFingerprint exe args rts
    torchVersion = ["-c", "import sys, importlib.metadata as m; print(sys.version, m.version('torch'))"]
    -- 'findTorchPython''s candidates, in its order.
    torchCandidate = do
      envPy <- lookupEnv "NEST_TORCH_PYTHON"
      home <- lookupEnv "HOME"
      let cands = maybe [] (: []) envPy ++ maybe [] (\h -> [h ++ "/.local/share/nest/torchvenv/bin/python"]) home ++ ["python3"]
      firstOk cands
    firstOk [] = return Nothing
    firstOk (c : cs) = do
      r <- trySync (runBounded c torchVersion)
      case r of
        Right (ExitSuccess, _, _) -> return (Just c)
        Right _ -> firstOk cs
        Left (_ :: SomeException) -> firstOk cs

report :: String -> [(Prepared, Verdict)] -> IO String
report backend verdicts = case summarize backend verdicts of
  Left (failures, summary) -> assertFailure (unlines [ "  " ++ path ++ ": " ++ why | (path, why) <- failures ] ++ summary) >> return summary
  Right summary -> return summary

-- | A backend's verdicts on its fixtures: the failures with the summary
-- line, or the summary line.
summarize :: String -> [(Prepared, Verdict)] -> Either ([(FilePath, String)], String) String
summarize backend verdicts =
  let assessed = [ (p, v, assess backend p v) | (p, v) <- verdicts ]
      failures = [ (fxPath (pFixture p), why) | (p, _, Left why) <- assessed ]
      count f = length [ () | (_, v, _) <- assessed, f v ]
      refusals = Map.toList (Map.fromListWith (+) [ (r, 1 :: Int) | (_, Refused r, _) <- assessed ])
      known = length [ () | (_, _, Right True) <- assessed ]
      summary = show (count isJudged) ++ " run, " ++ show (count isUnchanged) ++ " unchanged"
                ++ (if known > 0 then ", " ++ show known ++ " with known failures" else "")
                ++ concat [ "; refused " ++ show n ++ ": " ++ r | (r, n) <- refusals ]
  in if null failures then Right summary else Left (failures, summary)
  where
    isJudged (Judged _) = True
    isJudged _ = False
    isUnchanged Unchanged = True
    isUnchanged _ = False

-- | Run one backend over a shard: skip what is unchanged by the quick key,
-- emit the rest, skip what is unchanged by the emitted module, run what is
-- left in one process, judge, and record the passes.
runBackend :: Manifest -> OptimizerConfig -> String -> (FilePath, String) -> [Prepared] -> IO [(Prepared, Verdict)]
runBackend m conf backend (exe, tool) prepared = do
  emitted <- forM prepared $ \p -> case pIR p of
    _ | unchanged m (quickSlot backend p) (quickKey m conf backend tool p) -> return (p, Left Unchanged)
    Nothing -> return (p, Left (Broken "not prepared (harness bug)"))
    Just (Left why) -> return (p, Left (Broken why))
    Just (Right (fx, scalar, batchedEnv)) -> do
      src <- emit backend fx scalar batchedEnv
      return $ case src of
        Left v -> (p, Left v)
        Right s ->
          let key = hashKey [mHarness m, show conf, backend, tool, fxDigest (pFixture p), s]
              slot = backend ++ ":" ++ fxPath (pFixture p)
          in (p, Right (fx, s, slot, key))
  let fresh (Right (_, _, slot, key)) = not (unchanged m slot key)
      fresh _ = False
      toRun = [ (p, x) | (p, e@(Right x)) <- emitted, fresh e ]
  answers <- if null toRun then return (\_ _ -> Raised "not run") else runProcess backend exe toRun
  -- Judged here, each under its own handler: the interpreter's replay of a
  -- generate query raises if it asks a network for an input its table lacks,
  -- which must fail that fixture, not the shard.
  verdicts <- forM emitted $ \(p, e) -> do
    let v = case e of
          Left v' -> v'
          Right (fx, _, _, _)
            | fresh e -> judgeFixture backend fx (scalarOf p) (answers (pIndex p))
            | otherwise -> Unchanged
    r <- trySync (evaluate (forceVerdict v))
    return (p, either (\ex -> Broken ("judging raised (a replay asked a network for an input its table lacks?): "
                                      ++ take 300 (show (ex :: SomeException)))) id r)
  -- A pass records both keys; so does a refusal (the batched backend's
  -- verdict is a function of the same inputs).
  record m (concat [ [ (quickSlot backend p, quickKey m conf backend tool p) ] ++ [ (slot, key) | Right (_, _, slot, key) <- [e] ]
                   | ((p, e), (_, v)) <- zip emitted verdicts, passed p v ])
  modifyMVar_ (mStats m) $ \st -> return (Map.insertWith (\(a, b) (c, d) -> (a + c, b + d)) backend
    (length [ () | (_, Judged _) <- verdicts ], length [ () | (_, Unchanged) <- verdicts ]) st)
  return verdicts
  where
    passed p v = case v of
      Judged _ -> either (const False) (const True) (assess backend p v)
      Unchanged -> True
      Refused _ -> True
      Broken _ -> False
    scalarOf p = case pIR p of
      Just (Right (_, scalar, _)) -> Just scalar
      _ -> Nothing

forceVerdict :: Verdict -> Verdict
forceVerdict v = case v of
  Judged ds -> length (concatMap snd ds) `seq` v
  Broken why -> length why `seq` v
  _ -> v

-- | The backend's module for a fixture, or the verdict without running it.
emit :: String -> IRFixture -> CheckedIR -> CheckedIR -> IO (Either Verdict String)
emit backend fx scalar batchedEnv = case backend of
  "python" -> literalsOr pyLiteral $ fmap (either (Left . Broken . ("python codegen threw: " ++)) (Right . stubTorch))
                (forcedSource (return (Py.generateFunctions True scalar)))
  "julia" -> literalsOr juliaLiteral $ fmap (either (Left . Broken . ("julia codegen threw: " ++)) Right)
               (forcedSource (return (Jl.generateFunctions scalar)))
  _ | not (null (fxNeurals fx)) -> return (Left (Refused "fixture networks have no batched table"))
    | null (batchedCalls fx) -> return (Left (Refused "no probability or integrate query of main"))
    | otherwise -> do
        r <- trySync (evaluate (forceEither (generateFunctionsBatched True batchedEnv)))
        return $ case r of
          Left (e :: SomeException) -> Left (Broken ("batched codegen crashed: " ++ take 300 (show e)))
          Right (Left err) -> Left (Refused (batchedRefusalReason (show err)))
          Right (Right src) -> Right (intercalate "\n" src)
  where
    forceEither x = length (show x) `seq` x
    -- The harness writes every query argument and network table entry as a
    -- literal; a value there is no literal for refuses the fixture rather than
    -- failing the whole shard.
    literalsOr :: (IRValue -> String) -> IO (Either Verdict String) -> IO (Either Verdict String)
    literalsOr lit k = do
      r <- trySync (evaluate (length (concatMap lit (fixtureLiterals fx))))
      case r of
        Left (e :: SomeException) -> return (Left (Refused ("a query or table value has no " ++ backend ++ " literal: "
                                                            ++ takeWhile (/= '\n') (show e))))
        Right _ -> k

-- | Every value the harness writes as a literal: the queries' arguments and
-- the network tables' entries.
fixtureLiterals :: IRFixture -> [IRValue]
fixtureLiterals fx = concatMap fqArgs (fxQueries fx) ++ concat [ [k, v] | tn <- fxNeurals fx, (k, v) <- tnTable tn ]

-- | Run the fixtures of a shard in one process; the answer of query @j@ of
-- the fixture with index @i@.
runProcess :: String -> FilePath -> [(Prepared, (IRFixture, String, String, String))] -> IO (Int -> Int -> Answer)
runProcess backend exe toRun = case backend of
  "batched" -> do
    root <- runtimeDir
    let cases = [ (pIndex p, fx, src) | (p, (fx, src, _, _)) <- toRun ]
    (out, err) <- withDriverFile ".py" (batchedDriver cases root) (runOnTorchWorker exe root)
    return (lookupAnswers "batched" out err)
  _ -> do
    let julia = backend == "julia"
        ext = if julia then ".jl" else ".py"
        -- 'runModuleBatch' names a case by its position in the list.
        cases = [ (pIndex p, fx, src) | (p, (fx, src, _, _)) <- toRun ]
        byPos = [ (pos, fx) | (pos, (_, fx, _)) <- zip [0 ..] cases ]
        sources = [ Right (if julia then juliaModule pos fx src else src) | (pos, (_, fx, src)) <- zip [0 ..] cases ]
        driver = (if julia then juliaDriver else pythonDriver) byPos
        run f = (\(_, o, e) -> (o, e)) <$> runBounded exe ((if julia then juliaTestFlags else []) ++ [f])
    look <- runModuleBatch ("fixtures-" ++ backend) ext driver run sources
    let byIndex = Map.fromList [ (i, pos) | (pos, (i, _, _)) <- zip [0 :: Int ..] cases ]
    return (\i j -> maybe (Raised "not run") (\pos -> look pos j) (Map.lookup i byIndex))

withDriverFile :: String -> String -> (FilePath -> IO a) -> IO a
withDriverFile ext text k = withSystemTempDirectory "nest-fixtures-batched" $ \dir -> do
  let path = dir </> ("driver" ++ ext)
  writeFile path text
  k path

lookupAnswers :: String -> String -> String -> Int -> Int -> Answer
lookupAnswers backend out err i j =
  case [ a | l <- lines out, Just (i', mj, a) <- [parseLine l], i' == i, mj == Nothing || mj == Just j ] of
    (a : _) -> a
    [] -> Raised ("no answer from the " ++ backend ++ " process; stderr: " ++ take 400 err)
  where
    parseLine l = case words l of
      ("S" : i' : j' : toks) -> (\a b -> (a, Just b, Sampled toks)) <$> readMaybe i' <*> readMaybe j'
      ("E" : i' : j' : rest) -> (\a b -> (a, Just b, Raised (unwords rest))) <$> readMaybe i' <*> readMaybe j'
      ("L" : i' : rest) -> (\a -> (a, Nothing, Raised ("module did not load: " ++ unwords rest))) <$> readMaybe i'
      _ -> Nothing

-- | Judge every query of a fixture that the backend was asked.
--
-- A replayed (generate or writeLogits) query is judged against the
-- interpreter on the IR the backend got, not the recorded answer: the
-- optimizer may drop a draw whose value nothing reads, which changes the
-- replay (the draw count, and every later draw) but not the distribution.
judgeFixture :: String -> IRFixture -> Maybe CheckedIR -> (Int -> Answer) -> Verdict
judgeFixture backend fx scalar answerOf =
  Judged [ (j, describe q why) | (j, q) <- asked, Left why <- [judgeAnswer (expectedFor q) (answerOf j)] ]
  where
    asked = [ (j, q) | (j, q) <- zip [0 ..] (fxQueries fx)
                     , backend /= "batched" || (fqGroup q == "main" && fqKind q `elem` [QProbability, QIntegrate]) ]
    expectedFor q
      | replayed q, Just env <- scalar = replayOn env q
      | otherwise = fqAnswer q
    replayOn env q =
      let groups = [ g | let IREnv gs _ _ = checkedEnv env, g <- gs, groupName g == fqGroup q ]
          body g = if fqKind q == QGenerate then genFun g else writeLogitsFun g
      in case [ b | g <- groups, Just (b, _) <- [body g] ] of
           (b : _) -> case generateReplay (fixtureOracle fx) env (fqDraws q) (map IRConst (fqArgs q)) b of
             Right (v, n) -> VTuple (VInt n) v
             Left e -> VError e
           [] -> VError ("no " ++ show (fqKind q) ++ " function in group " ++ fqGroup q)
    describe q why = "(" ++ show (fqKind q) ++ " " ++ fqGroup q ++ " "
                     ++ take 120 (unwords (map show (fqArgs q))) ++ "): " ++ why

checkedEnvSize :: CheckedIR -> Int
checkedEnvSize = irEnvNodeCount . checkedEnv

-- | The values, each forced (by the given measure) on one of the
-- capabilities.
parallelForced :: (a -> Int) -> [a] -> IO [a]
parallelForced measure xs = do
  n <- getNumCapabilities
  let chunks = [ [ x | (i, x) <- zip [0 :: Int ..] xs, i `mod` n == k ] | k <- [0 .. n - 1] ]
  vars <- forM chunks $ \chunk -> do
    v <- newEmptyMVar
    _ <- forkIO (try (evaluate (sum (map measure chunk))) >>= putMVar v)
    return v
  rs <- mapM takeMVar vars
  case [ e | Left e <- rs ] of
    (e : _) -> throwIO (e :: SomeException)
    [] -> return xs

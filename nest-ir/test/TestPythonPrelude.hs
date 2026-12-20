{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE LambdaCase #-}
-- | The Python runtime libraries under torch (task
-- python-codegen-silent-precision-traps).
--
-- @pythonLib.py@ and @pythonLibBatched.py@ are hand-written Python the emitted
-- code calls into, so the rest of the suite -- which checks values at query
-- points, in plain floats -- says nothing about how they behave when a model is
-- trained through them. Three defects of one signature were each found by an
-- experiment, months apart: emitted source that looks exact, runs without a
-- warning, and answers a number that is silently wrong (a severed gradient, or
-- a constant truncated to float32). This group is the runtime-side check that
-- makes that class visible; the probes themselves live in
-- @nest-ir/test/prelude_numerics_probe.py@.
--
-- Everything but the classification check needs a torch-enabled python
-- ('findTorchPython', same lookup as the @BatchedPython@ group) and is skipped
-- with a visible note without one.
--
-- The programs come as fixtures (@test/fixtures/prelude/@, written by the
-- frontend's @scripts/export-ir-fixtures.sh@; design
-- ir-self-contained-test-suite, S5): the IR at the handover, put through the
-- backend passes here, so this suite needs nothing of the compiler.
module TestPythonPrelude (pythonPreludeTests) where

import Data.List (intercalate)
import System.Directory (findExecutable)
import System.FilePath ((</>))
import System.Exit (ExitCode(..))
import System.IO (hPutStr, hClose)
import System.IO.Temp (withSystemTempFile)
import System.Process (readProcessWithExitCode)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, testCaseInfo, assertFailure)

import SPLL.CodeGenPyTorchBatched (generateFunctionsBatched)
import SPLL.CodeGenPyTorch (generateFunctions)
import qualified SPLL.CodeGenJulia as Julia
import SPLL.TestKit.Runner (findTorchPython, noTorch, runtimeDir)
import SPLL.TestKit.Fixtures (Fixture(..), loadFixture, fixtureChecked, scalarIR, batchedIR)
import SPLL.IRTypeCheck (CheckedIR)

pythonPreludeTests :: TestTree
pythonPreludeTests = testGroup "PythonPrelude (python-codegen-silent-precision-traps)"
  [ testCase "every public pythonLib function is classified" $
      probe "python3" "scalar-coverage"
  , testCase "scalar prelude keeps the autograd graph (value and gradient)" $
      withTorch "scalar autograd" $ \py -> probe py "scalar-autograd"
  , testCase "batched prelude materialises python floats in float64" $
      withTorch "batched dtype" $ \py -> probe py "batched-dtype"
  , testCase "a folded batched tail constant keeps all its digits" $
      withTorch "batched tail constant" batchedTailConstant
  , testCase "a batched ANY list tail matches a longer constant list" $
      withTorch "batched ANY list tail" batchedAnyTailList
  , testCase "a batched select over list-valued arms selects element by element" $
      withTorch "batched list select" batchedListSelect
  , testCase "the scalar query guard admits a 0-d float tensor sample, and its gradient" $
      withTorch "scalar tensor sample" scalarTensorSample
  , testCase "the scalar agreement product runs on network tensors, and its gradient" $
      withTorch "scalar agreement on tensors" scalarAgreementTensors
  , testCase "a batched module exports under torch.export and keeps its poison check, returning a genuine NaN" $
      withTorch "batched torch.export" batchedTorchExport
  , testCaseInfo "juliaLib and the Julia query guard pass a dual number through" juliaDualProbe
  ]

-- | Which backend family a fixture's IR is put through.
data Family = Scalar | Batched

-- | A prelude fixture's IR, through the given family's passes, emitted,
-- failing the test on a fixture that does not parse or check or a codegen
-- error.
emitted :: Family -> (CheckedIR -> Either String [String]) -> String -> IO [String]
emitted family gen name = do
  root <- runtimeDir
  f <- loadFixture (root </> "test" </> "fixtures") (root </> "test" </> "fixtures" </> "prelude" </> (name ++ ".fixture"))
  fx <- either (assertFailure . (("fixture " ++ name ++ ": ") ++)) return (fxParsed f)
  checked <- either (assertFailure . (("fixture " ++ name ++ " fails the checker: ") ++)) return (fixtureChecked fx)
  let env = case family of
        Scalar -> scalarIR fx checked
        Batched -> batchedIR fx checked
  either (assertFailure . ("codegen: " ++)) return (gen env)

-- | Run a python script (the emitted module's lines followed by checks) and
-- fail with its output on a non-zero exit.
runPyScript :: FilePath -> String -> [String] -> [String] -> IO ()
runPyScript py name srcLines checks = do
  cwd <- runtimeDir
  let script = unlines ([ "import sys", "sys.path.insert(0, " ++ show cwd ++ ")" ] ++ srcLines ++ checks)
  (code, out, err) <- withSystemTempFile name $ \path h -> do
    hPutStr h script
    hClose h
    readProcessWithExitCode py [path] ""
  case code of
    ExitSuccess -> return ()
    ExitFailure _ -> assertFailure (out ++ err)

-- | Task emitted-runtime-differentiability-gaps, item 1: the scalar query-type
-- guard tested @isinstance(sample, float)@, so the gradient of a density with
-- respect to its sample (a score function) needed @--noTypeCheck@. A 0-d
-- floating tensor is now one TFloat value; its value matches the float query
-- and its gradient the central difference. A batch-shaped or integer tensor is
-- still refused.
scalarTensorSample :: FilePath -> IO ()
scalarTensorSample py = do
  srcLines <- emitted Scalar (Right . generateFunctions True) "thetaMixtureExpNormal"
  runPyScript py "scalar_tensor_sample.py" srcLines
    [ "import torch"
    , "th = ([0.3], [])"
    , "x = torch.tensor(0.7, dtype=torch.float64, requires_grad=True)"
    , "r = main.forward(x, th).t1"
    , "want = main.forward(0.7, th).t1"
    , "if abs(float(r) - want) > 1e-14:"
    , "    raise SystemExit('tensor sample answered %r, float sample %r' % (float(r), want))"
    , "(g,) = torch.autograd.grad(r, x)"
    , "h = 1e-6"
    , "fd = (main.forward(0.7 + h, th).t1 - main.forward(0.7 - h, th).t1) / (2 * h)"
    , "if abs(float(g) - fd) > 1e-6 * max(1.0, abs(fd)):"
    , "    raise SystemExit('d p / d sample = %r, central difference %r' % (float(g), fd))"
    , "for bad in [torch.tensor([0.7], dtype=torch.float64), torch.tensor(1)]:"
    , "    try:"
    , "        main.forward(bad, th)"
    , "    except Exception as e:"
    , "        if 'does not conform' not in str(e): raise"
    , "    else:"
    , "        raise SystemExit('the guard admitted ' + repr(bad))"
    ]

-- | Task scalar-backend-tensor-ops-lower-to-torch: the fused agreement body
-- reads each network's output vector as one slice and combines the two with
-- runtime vector ops, which run as torch ops when the networks return
-- tensors. Every query answers what the same networks returning lists answer,
-- and the gradient of @p(Right k)@ with respect to a network output is the
-- central difference -- the lowered path keeps the graph that per-element
-- indexing into a list of 0-d tensors used to carry.
scalarAgreementTensors :: FilePath -> IO ()
scalarAgreementTensors py = do
  srcLines <- emitted Scalar (Right . generateFunctions True) "agreementOfTwoNetworks"
  runPyScript py "scalar_agreement_tensors.py" srcLines
    [ "import torch"
    , "camNN = lambda x: x"
    , "depthNN = lambda x: x"
    , "pa, pb = [0.4, 0.3, 0.2, 0.1], [0.1, 0.2, 0.3, 0.4]"
    , "qs = [Right(0), Right(2), Right(3), Right('ANY'), Left(None), Left('ANY'), 'ANY', Right(7)]"
    , "for q in qs:"
    , "    want = main.forward(q, pa, pb)[0]"
    , "    ta = torch.tensor(pa, dtype=torch.float64, requires_grad=True)"
    , "    tb = torch.tensor(pb, dtype=torch.float64)"
    , "    got = main.forward(q, ta, tb)[0]"
    , "    if abs(float(got) - float(want)) > 1e-12:"
    , "        raise SystemExit('p(%r): tensors answer %r, lists %r' % (q, float(got), float(want)))"
    , "ta = torch.tensor(pa, dtype=torch.float64, requires_grad=True)"
    , "r = main.forward(Right(2), ta, torch.tensor(pb, dtype=torch.float64))[0]"
    , "if not (torch.is_tensor(r) and r.requires_grad):"
    , "    raise SystemExit('p(Right 2) is detached from the network output: %r' % (r,))"
    , "(g,) = torch.autograd.grad(r, ta)"
    , "h = 1e-6"
    , "for i in range(4):"
    , "    up = list(pa); up[i] += h"
    , "    dn = list(pa); dn[i] -= h"
    , "    fd = (main.forward(Right(2), up, pb)[0] - main.forward(Right(2), dn, pb)[0]) / (2 * h)"
    , "    if abs(float(g[i]) - fd) > 1e-6:"
    , "        raise SystemExit('d p(Right 2) / d pa[%d] = %r, central difference %r' % (i, float(g[i]), fd))"
    , "ta = torch.tensor(pa, dtype=torch.float64, requires_grad=True)"
    , "r = main.forward(Left(None), ta, torch.tensor(pb, dtype=torch.float64))[0]"
    , "(g,) = torch.autograd.grad(r, ta)"
    , "want = [1.0 - pb[i] for i in range(4)]"
    , "if any(abs(float(g[i]) - want[i]) > 1e-12 for i in range(4)):"
    , "    raise SystemExit('d p(Left ()) / d pa = %r, want %r' % (g.tolist(), want))"
    ]

-- | Task emitted-runtime-differentiability-gaps, item 2: @check_result@'s eager
-- NaN test is a data-dependent branch, which torch.export refuses
-- (GuardOnDataDependentSymNode). While tracing it is recorded as a graph
-- assertion instead, so the module exports, the export agrees with eager
-- exactly, and an unmasked poison reaching the export's return still raises
-- the same diagnostic. A genuine NaN is returned by both, as the interpreter
-- answers it (task batched-normal-params-nan-guard-raises-where-interpreter-answers).
batchedTorchExport :: FilePath -> IO ()
batchedTorchExport py = do
  srcLines <- emitted Batched (either (Left . show) Right . generateFunctionsBatched True) "thetaMixtureExpNormalBatched"
  runPyScript py "batched_torch_export.py" srcLines
    [ "class Wrap(torch.nn.Module):"
    , "    def forward(self, sample, th):"
    , "        return main.forward(sample, [th]).t1"
    , "s = torch.tensor([0.5, 1.5, -0.3], dtype=torch.float64)"
    , "th = torch.tensor([0.3], dtype=torch.float64)"
    , "eager = Wrap()(s, th)"
    , "ep = torch.export.export(Wrap(), (s, th))"
    , "if not torch.equal(ep.module()(s, th), eager):"
    , "    raise SystemExit('export %r != eager %r' % (ep.module()(s, th), eager))"
    , "nan = torch.tensor([0.5, float('nan'), -0.3], dtype=torch.float64)"
    , "bad = torch.stack([torch.tensor(0.5, dtype=torch.float64), poison(), torch.tensor(-0.3, dtype=torch.float64)])"
    , "for name, f in [('eager', Wrap()), ('exported', ep.module())]:"
    , "    r = f(nan, th)"
    , "    if not (torch.isnan(r[1]) and torch.equal(r[0::2], eager[0::2])):"
    , "        raise SystemExit(name + ' module at a genuine NaN: %r, want NaN at [1] and %r elsewhere' % (r, eager))"
    , "    try:"
    , "        f(bad, th)"
    , "    except Exception as e:"
    , "        if 'main.forward: result is an unmasked poison()' not in str(e): raise"
    , "    else:"
    , "        raise SystemExit(name + ' module returned a poison without raising')"
    ]

-- | Task emitted-runtime-differentiability-gaps, item 3 (and the Julia twin of
-- item 1): @cumulative_IRNormal@ cast its argument with @Float64(x)@,
-- @isclose@ took only @Float64@, and the query guard tested
-- @isa AbstractFloat@, so no AD number (ForwardDiff's @Dual@ is a @Real@, not
-- an @AbstractFloat@) passed. @nest-ir/test/julia_ad_probe.jl@ carries a minimal dual
-- number, since no Julia AD package is a dependency. Skipped with a note when
-- @julia@ is not on the PATH, as the SamplingPrimitives group is.
juliaDualProbe :: IO String
juliaDualProbe = findExecutable "julia" >>= \case
  Nothing -> return "skipped: no julia on the PATH"
  Just jl -> do
    srcLines <- emitted Scalar (Right . Julia.generateFunctions) "affineNormal"
    cwd <- runtimeDir
    (code, out, err) <- withSystemTempFile "julia_ad_probe_main.jl" $ \path h -> do
      hPutStr h (unlines srcLines)
      hClose h
      readProcessWithExitCode jl [(cwd </> "test/julia_ad_probe.jl"), cwd, path] ""
    case code of
      ExitSuccess -> return ""
      ExitFailure _ -> assertFailure (out ++ err) >> return ""

withTorch :: String -> (FilePath -> IO ()) -> IO ()
withTorch what k = findTorchPython >>= \case
  Nothing -> noTorch ("PythonPrelude: " ++ what) >>= mapM_ assertFailure
  Just py -> k py

probe :: FilePath -> String -> IO ()
probe py mode = do
  cwd <- runtimeDir
  (code, out, err) <- readProcessWithExitCode py [cwd </> "test/prelude_numerics_probe.py", mode, cwd] ""
  case code of
    ExitSuccess -> return ()
    ExitFailure _ -> assertFailure (mode ++ ":\n" ++ out ++ err)

-- | The shape experiment exp-exact-rare-event-verification hit: an answer the
-- compiler folds to one constant, @P(Normal > 3.7) ~ 1.08e-4@, selected by a
-- @torch.where@ between two python floats. With no dtype anchor torch built
-- that select in its global default dtype (float32), truncating the constant
-- that carries the whole answer to ~7 digits while the emitted source showed
-- all 16. Checked against the scalar formula in float64, far inside the ~2.5e-8
-- a float32 round-trip costs.
batchedTailConstant :: FilePath -> IO ()
batchedTailConstant py = do
  srcLines <- emitted Batched (either (Left . show) Right . generateFunctionsBatched True) "normalTailBatched"
  cwd <- runtimeDir
  let script = unlines $
        [ "import sys", "sys.path.insert(0, " ++ show cwd ++ ")" ] ++ srcLines ++
        [ "import math, torch"
        , "r = main.integrate(torch.tensor([True, False]))[0]"
        , "want = [1.0, (1.0 + math.erf(3.7 / math.sqrt(2.0))) / 2.0]"
        , "if r.dtype != torch.float64:"
        , "    raise SystemExit('integrate answered ' + str(r.dtype))"
        , "for got, w in zip(r.tolist(), want):"
        , "    if abs(got - w) > 1e-15:"
        , "        raise SystemExit('integrate answered %r, want %r' % (got, w))"
        ]
  (code, out, err) <- withSystemTempFile "batched_tail_constant.py" $ \path h -> do
    hPutStr h script
    hClose h
    readProcessWithExitCode py [path] ""
  case code of
    ExitSuccess -> return ()
    ExitFailure _ -> assertFailure (out ++ err)

-- | head's inverse compares @Cons(sample, ANY)@ against each arm's list, and
-- the batched runtime's list equality used to require equal lengths, so the
-- arm whose constant list was longer than one element lost all its mass
-- (docs-repo tasks batched-head-of-arm-dependent-list-drops-arm and
-- batched-refuses-list-constants-with-data). Exercised here directly rather
-- than through the corpus: @batched-vs-expected@ skips a program the batched
-- fuzz arms certify, and this bug lived in a construct those arms did reach.
-- One ADT-element and one Either-element repro (the two shrunk seeds), each
-- checked against the interpreter's value.
batchedAnyTailList :: FilePath -> IO ()
batchedAnyTailList py = mapM_ check
  [ ( "headOfAdtListBatched"
    , [("MkPt(0.05, True)", 0.12), ("MkPt('ANY', True)", 0.8768), ("MkPt(1.0, True)", 0.7568)] )
  , ( "headOfEitherListBatched"
    , [("Left(True)", 0.75), ("Left(False)", 0.25)] ) ]
  where
    check :: (String, [(String, Double)]) -> IO ()
    check (src, pts) = do
      srcLines <- emitted Batched (either (Left . show) Right . generateFunctionsBatched True) src
      cwd <- runtimeDir
      let script = unlines $
            [ "import sys", "sys.path.insert(0, " ++ show cwd ++ ")" ] ++ srcLines ++
            [ "r = bucketed(main.forward, [" ++ intercalate ", " (map fst pts) ++ "])[0].tolist()"
            , "want = " ++ show (map snd pts)
            , "if any(abs(g - w) > 1e-9 for g, w in zip(r, want)):"
            , "    raise SystemExit('forward answered %r, want %r' % (r, want))"
            ]
      (code, out, err) <- withSystemTempFile "batched_any_tail_list.py" $ \path h -> do
        hPutStr h script
        hClose h
        readProcessWithExitCode py [path] ""
      case code of
        ExitSuccess -> return ()
        ExitFailure _ -> assertFailure (src ++ ":\n" ++ out ++ err)

-- | Task batched-select-over-list-arms-raises: a select whose arms are python
-- lists (a Tensor[n] value) used to reach torch.where and raise; it now
-- selects per element, as the interpreter does.
batchedListSelect :: FilePath -> IO ()
batchedListSelect py = do
  cwd <- runtimeDir
  let script = unlines
        [ "import sys", "sys.path.insert(0, " ++ show cwd ++ ")"
        , "import torch"
        , "from pythonLibBatched import *"
        , "r = where_anchored(True, [-0.8388], [-0.8388])"
        , "if not (isinstance(r, list) and len(r) == 1 and abs(float(r[0]) + 0.8388) < 1e-15):"
        , "    raise SystemExit('static select answered %r' % (r,))"
        , "r = where_anchored(torch.tensor([True, False]), [1.0, 2.0], [3.0, 4.0])"
        , "if [x.tolist() for x in r] != [[1.0, 3.0], [2.0, 4.0]]:"
        , "    raise SystemExit('batched select answered %r' % (r,))"
        ]
  (code, out, err) <- withSystemTempFile "batched_list_select.py" $ \path h -> do
    hPutStr h script
    hClose h
    readProcessWithExitCode py [path] ""
  case code of
    ExitSuccess -> return ()
    ExitFailure _ -> assertFailure (out ++ err)

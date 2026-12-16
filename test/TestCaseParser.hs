{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE ConstraintKinds #-}

module TestCaseParser (
  TestCase(..),
  Expectation(..),
  expectationProb,
  expectationDim,
  expectationImposs,
  Backend(..),
  allBackends,
  defaultBackends,
  ExpectFailure(..),
  CodeVariant(..),
  codeVariantName,
  GrowthSpec(..),
  GrowthMetric(..),
  isEvalMetric,
  PointCap(..),
  CompileFlag(..),
  defaultPointCap,
  backstopSeconds,
  pointCapFor,
  applyCompileFlags,
  isProbTestCase,
  isCumulTestCase,
  isArgmaxPTestCase,
  isWriteLogitsLengthTestCase,
  isWriteLogitsSlotTestCase,
  testCaseName,
  parseTestCases,
  parseTestCasesFromString,
  TstFile(..),
  parseTstFile,
  parseTstFileFromString,
  FreezeCase(..),
  FreezeMode(..),
  parseFreezeCasesFromString,
  parseProgram,
  corpusRoot,
  listCorpusPplFiles,
  corpusPplPath,
  corpusTstPath
) where

import Data.List (isPrefixOf)
import Control.Monad (forM)

import SPLL.Parser (tryParseProgram, pValue)
import SPLL.IntermediateRepresentation
import SPLL.CompilerConfig
import SPLL.Lang.Types

import qualified Text.Megaparsec.Char.Lexer as L
import Text.Megaparsec hiding (State)
import Text.Megaparsec.Char
import Data.Void
import Control.Monad.State
import Control.Monad (MonadPlus, void)
import System.Directory (listDirectory, doesDirectoryExist)
import System.FilePath ((</>), isExtensionOf, takeBaseName, stripExtension)


-- Which execution backends a .tst file's cases run against.
--
-- In the ordinary corpus the interpreter is the implicit and only oracle
-- (docs-repo task impact-analysis-m2-drop-runtime-from-key): every row is
-- checked there, and a file names no backends. Whether the scalar Python and
-- Julia backends agree with the interpreter is the backend-agreement fuzzers'
-- question; End2EndTesting runs a program's rows on them only when its IR
-- census leaves what the fuzzers certify ('SPLL.TestKit.Census'). An explicit
-- `backends: python` (any non-empty subset) is kept for two cases: a corpus
-- program the interpreter cannot serve (End2EndTesting.interpreterServesExempt,
-- empty today), and the known-issues pins, which say where a bug lives. A file
-- without the line parses as 'defaultBackends', which the known-issues pins
-- read as "interpreter and python".
--
-- `dense` is a standalone header line (like `slow`), and may also appear
-- inside a `backends:` list. It declares that the program's *query domain* is
-- finite, so batched mode emits dense-enumeration entry points for it (design
-- heterogeneous-batch-inference, M3), asserted rather than filtered.
--
-- `batched` is no header any more: batched admission is universal (docs-repo
-- task batched-admission-universal), so every corpus program is asserted
-- batched eligible (End2EndTesting.batchedPythonTests) and nothing declares
-- it. 'Batched' survives as a backend a known-issues pin's `backends:` list
-- names, saying a bug lives in the batched backend (TestKnownIssues).
data Backend = Interpreter | Julia | Python | Batched | Dense
  deriving (Eq, Show, Enum, Bounded)

-- Every Backend constructor. Note this now includes 'Batched' and 'Dense', so it
-- is NOT the right default for a header-less file -- use 'defaultBackends'.
allBackends :: [Backend]
allBackends = [minBound .. maxBound]

-- What a .tst file without a `backends:` header routes to: the three scalar
-- backends, but not batched mode.
defaultBackends :: [Backend]
defaultBackends = [Interpreter, Julia, Python]

-- | The expected result of a prob/cumulative query. Two shapes, spelled
-- distinctly in a .tst file rather than folded into one tuple (see
-- docs/testing.md, "`.tst` expectations", task
-- tst-dim-unasserted-at-zero-probability):
--
-- * @Possible prob dim mImp@ -- an ordinary point: @(prob, dim)@ or
--   @(prob, dim, imposs)@ in the .tst source. Both @prob@ and @dim@ are
--   always checked (unconditionally -- there is no "probability happened to
--   compute to zero so skip the dim check" special case any more); @mImp@ is
--   @Just b@ when the .tst line spelled a third component, @Nothing@ when it
--   did not (impossibility flag not checked).
--
-- * @Impossible@ -- the dedicated shape for a genuinely impossible query
--   point (wrong Either arm, off-support sample, unmatched indicator, ...),
--   spelled @is impossible@ in the .tst source instead of a numeric tuple.
--   At such a point the dim has no fact of the matter (a hard zero is
--   neither a density nor a mass), so none is stated or checked; the
--   probability is asserted zero and the impossibility flag is asserted
--   @True@, both unconditionally. This is the *only* way to spell a
--   zero-probability, impossible point -- 'pTupleExpectation' refuses a
--   @(0.0, dim, True)@ tuple, so a .tst author can never write a dim number
--   that silently goes unchecked.
--
-- The dim is an 'Int', as the compiler's result carries it (task
-- presult-dim-as-int). A .tst row may spell it @0@ or @0.0@;
-- 'pTupleExpectation' refuses a non-integral or negative one.
data Expectation = Possible IRValue Int (Maybe Bool)
                  | Impossible
  deriving (Show, Eq)

-- | The expected probability, always meaningful regardless of shape.
expectationProb :: Expectation -> Double
expectationProb (Possible (VFloat p) _ _) = p
expectationProb (Possible other _ _) = error ("expected probability must be a float, got: " ++ show other)
expectationProb Impossible = 0.0

-- | The expected dim, when the shape states one. 'Impossible' states none --
-- callers that need a dim to compare against should skip such rows, not
-- invent a placeholder.
expectationDim :: Expectation -> Maybe Int
expectationDim (Possible _ d _) = Just d
expectationDim Impossible = Nothing

-- | The expected impossibility flag. 'Impossible' always declares 'True';
-- 'Possible' declares whatever its optional third component said, or
-- 'Nothing' (not checked) if it stated none.
expectationImposs :: Expectation -> Maybe Bool
expectationImposs (Possible _ _ mImp) = mImp
expectationImposs Impossible = Just True

-- | A density row. The trailing 'Bool' is the @no-sample@ marker (see
-- 'pNoSampleMarker'): @True@ exempts the row from the two empirical sampler
-- checks only (@Corpus.SamplingMatchesPDF@ and the batched-generate
-- differential); every other sweep treats it as an ordinary row.
data TestCase = ProbTestCase String IRValue [IRValue] Expectation Bool
              | CumulTestCase String IRValue [IRValue] Expectation
              | ArgmaxPTestCase String [IRValue] IRValue
              | WriteLogitsLengthTestCase String String [IRValue] Int             -- target fn, explicit args, expected output list length
              | WriteLogitsSlotTestCase String String [IRValue] IRValue Double  -- target fn, explicit args, indexOf-value, expected float
              deriving (Show)

isProbTestCase :: TestCase -> Bool
isProbTestCase (ProbTestCase _ _ _ _ _) = True
isProbTestCase _ = False

isArgmaxPTestCase :: TestCase -> Bool
isArgmaxPTestCase (ArgmaxPTestCase _ _ _) = True
isArgmaxPTestCase _ = False

isCumulTestCase :: TestCase -> Bool
isCumulTestCase (CumulTestCase _ _ _ _) = True
isCumulTestCase _ = False

isWriteLogitsLengthTestCase :: TestCase -> Bool
isWriteLogitsLengthTestCase (WriteLogitsLengthTestCase {}) = True
isWriteLogitsLengthTestCase _ = False

isWriteLogitsSlotTestCase :: TestCase -> Bool
isWriteLogitsSlotTestCase (WriteLogitsSlotTestCase {}) = True
isWriteLogitsSlotTestCase _ = False

testCaseName :: TestCase -> String
testCaseName (ProbTestCase name _ _ _ _) = name
testCaseName (CumulTestCase name _ _ _) = name
testCaseName (ArgmaxPTestCase name _ _) = name
testCaseName (WriteLogitsLengthTestCase name _ _ _) = name
testCaseName (WriteLogitsSlotTestCase name _ _ _ _) = name

type MonadParser m = (MonadParsec Void String m, MonadPlus m, MonadFail m, MonadState Int m)

sc :: MonadParser m => m ()
sc = L.space hspace1 (L.skipLineComment "--") (L.skipBlockComment "{-" "-}")

-- L.symbol yields the matched text, which no caller in this module wants:
-- every use is a delimiter in `>>`, `between`, `sepBy` or `<*`. Returning ()
-- keeps a bare `symbol "..."` in a do block from discarding a result.
symbol :: MonadParser m => String -> m ()
symbol = void . L.symbol sc

-- Either a windows or a linux newline
pNewline :: MonadParser m => m ()
pNewline = choice [symbol "\n", symbol "\r\n"]

-- Full-file whitespace: blank lines and whole-line `--`/`{- -}` comments.
-- Only consumed at the very start of the file (before any headers) and at the
-- very end (after the last test case, before 'eof') -- comments interleaved
-- between test-case lines are not supported.
scn :: MonadParser m => m ()
scn = L.space space1 (L.skipLineComment "--") (L.skipBlockComment "{-" "-}")

pIRValue :: MonadParser m => m IRValue
pIRValue = pValue >>= return . valueToIR

-- | The expected result of a prob/cumulative line. Two shapes -- see
-- 'Expectation':
--
-- * @is impossible@ -- 'Impossible'.
-- * @(prob, dim)@ or @(prob, dim, imposs)@ -- 'Possible', via
--   'pTupleExpectation'.
--
-- Spelled out here rather than delegating to 'pValue' because SPLL's own tuple
-- syntax is strictly binary: a three-component expectation is a .tst-level
-- expectation triple, not an SPLL value.
pExpectation :: MonadParser m => m Expectation
pExpectation = choice
  [ Impossible <$ symbol "is impossible"
  , pTupleExpectation
  ]

-- | The @(prob, dim)@ / @(prob, dim, imposs)@ tuple shape. The third
-- component is spelled with the same @True@/@False@ literals 'pValue' uses
-- for booleans everywhere else; omitting it (the shape most pre-existing
-- corpus lines have) means "do not check the flag".
--
-- A row whose probability is @0@ and whose impossibility flag would be
-- @True@ is refused here: that combination is a genuinely impossible point
-- with nothing to say about @dim@, and must be spelled @is impossible@
-- instead, so there is exactly one way to state it and it can never carry an
-- unchecked, misleading dim number (task
-- tst-dim-unasserted-at-zero-probability).
pTupleExpectation :: MonadParser m => m Expectation
pTupleExpectation = do
  symbol "="
  symbol "("
  resP <- pIRValue
  symbol ","
  resD <- pIRValue
  mImp <- optional (symbol "," >> pIRValue)
  symbol ")"
  -- A dim counts dimensions. The corpus predates the Int dim and spells it as
  -- a float (@0.0@), which stays readable; anything that is not a whole,
  -- non-negative number is a typo, not a value to round.
  dim <- case resD of
    VInt d | d >= 0 -> return d
    VFloat d | d >= 0, d == fromIntegral (round d :: Int) -> return (round d)
    other -> fail ("the second component of an expected result is the dimension, "
                   ++ "a non-negative integer (0 for a mass, n for an n-variate density), got: " ++ show other)
  mImp' <- case mImp of
    Nothing        -> return Nothing
    Just (VBool b) -> return (Just b)
    Just other     -> fail ("the third component of an expected result is the impossibility flag "
                            ++ "and must be True or False, got: " ++ show other)
  case (resP, mImp') of
    (VFloat 0.0, Just True) -> fail
      ("a row whose probability is 0 and impossibility flag is True is a genuinely "
       ++ "impossible point and must be spelled `is impossible`, not a (prob, dim, True) "
       ++ "tuple -- the tuple's dim would go unchecked and misleading")
    _ -> return (Possible resP dim mImp')

pProbTestCase :: MonadParser m => String -> m TestCase
pProbTestCase name = do
  symbol "p("
  params <- pIRValue `sepBy` symbol ","
  symbol ")"
  expct <- pExpectation
  noSample <- pNoSampleMarker
  case params of
    [] -> fail "ProbTestCase must have at least one parameter (the sample)"
    _  -> return $ ProbTestCase name (head params) (tail params) expct noSample

-- | The optional @no-sample@ row suffix: the row's density is checked exactly
-- on every backend, but the three empirical sampler checks (Corpus.SamplingMatchesPDF,
-- the batched-generate differential, Slow.RewriteIntegration) skip it. A window
-- estimate straddles a support edge or a jump and reports the average of the
-- two one-sided densities, so a row at such a point opts out. Only density
-- (@p(...)@) rows take it.
pNoSampleMarker :: MonadParser m => m Bool
pNoSampleMarker = option False (True <$ try (symbol "no-sample"))

pArgmaxPTestCase :: MonadParser m => String -> m TestCase
pArgmaxPTestCase name = do
  symbol "argmax_p("
  params <- pIRValue `sepBy` symbol ","
  symbol ")="
  res <- pIRValue
  return $ ArgmaxPTestCase name params res

pCumulParser :: MonadParser m => String -> m TestCase
pCumulParser name = do
  symbol "cdf("
  params <- pIRValue `sepBy` symbol ","
  symbol ")"
  expct <- pExpectation
  case params of
    [] -> fail "ProbTestCase must have at least one parameter (the sample)"
    _  -> return $ CumulTestCase name (head params) (tail params) expct

-- Optional endpoint addressing: `[fn]` selects which top-level function's writeLogits to query.
-- Defaults to "main" (the f == main case of the one per-function-writeLogits rule).
pWriteLogitsTarget :: MonadParser m => m String
pWriteLogitsTarget = option "main" (between (symbol "[") (symbol "]") pTargetName)
  where pTargetName = L.lexeme sc (some (alphaNumChar <|> char '_'))

-- Optional explicit argument list passed verbatim to the endpoint's writeLogits (e.g. `(0.3)`
-- for `isRed s` with s = 0.3). Empty when omitted; the harness then falls back to mock-NN
-- argument fabrication for read-logits programs.
pWriteLogitsArgs :: MonadParser m => m [IRValue]
pWriteLogitsArgs = option [] (between (symbol "(") (symbol ")") (pIRValue `sepBy` symbol ","))

pWriteLogitsLengthTestCase :: MonadParser m => String -> m TestCase
pWriteLogitsLengthTestCase name = do
  symbol "writeLogits_len"
  target <- pWriteLogitsTarget
  args <- pWriteLogitsArgs
  symbol "="
  n <- L.decimal
  return $ WriteLogitsLengthTestCase name target args n

-- writeLogits_at[fn](arg1, ..., indexOf(v)) ~= e
-- The values before the trailing `indexOf(...)` are the endpoint's explicit arguments
-- (possibly none); `indexOf(v)` selects the logit slot for value v within the endpoint's plan.
pWriteLogitsSlotTestCase :: MonadParser m => String -> m TestCase
pWriteLogitsSlotTestCase name = do
  symbol "writeLogits_at"
  target <- pWriteLogitsTarget
  symbol "("
  args <- many (try (pIRValue <* symbol ","))
  symbol "indexOf("
  idxOf <- pIRValue
  symbol ")"
  symbol ")"
  symbol "~="
  expected <- L.float
  return $ WriteLogitsSlotTestCase name target args idxOf expected

pTestCases :: MonadParser m => String -> m [TestCase]
pTestCases name = choice [pProbTestCase name, pCumulParser name, pArgmaxPTestCase name, pWriteLogitsLengthTestCase name, pWriteLogitsSlotTestCase name] `sepEndBy` pNewline

pBackend :: MonadParser m => m Backend
pBackend = choice
  [ symbol "interpreter" >> return Interpreter
  , symbol "julia" >> return Julia
  , symbol "python" >> return Python
  , symbol "batched" >> return Batched
  , symbol "dense" >> return Dense
  ]

pBackendsHeader :: MonadParser m => m [Backend]
pBackendsHeader = do
  symbol "backends:"
  bs <- pBackend `sepBy1` symbol ","
  pNewline
  return bs

-- An optional standalone `slow` header line, order-independent with the
-- backends header. Marks the file's cases as expensive enough to belong in
-- the opt-in Slow test group (see End2EndTesting.slowEnd2EndTests) rather
-- than the default `stack test` run.
pSlowHeader :: MonadParser m => m ()
pSlowHeader = do
  symbol "slow"
  pNewline
  return ()

-- | The kind of compile-time failure a @test/cases/known-issues/@ program is
-- pinned to keep reproducing (design testcases-corpus-restructure). A
-- 'known-issues' repro carries an @expect-failure:@ header naming which of
-- these shapes it demonstrates:
--
-- * 'ExpectCrash' -- forcing @compile@'s result throws an uncaught
--   exception/panic, with no particular message pinned.
-- * 'ExpectDiagnostic' -- forcing @compile@'s result throws an uncaught
--   exception whose message contains the given substring. A graceful @Left@
--   (an ordinary, intended refusal) does not satisfy either of these two --
--   that is what "TestRejection" already covers; a known issue is a *bug*,
--   not a deliberate rejection.
-- * 'ExpectRefused' -- 'compile' succeeds, but some variant of some
--   function is absent because the IR compiler refused its shape, with a
--   recorded reason ('refusedVariants') containing the given substring. The
--   graceful form of what used to be an 'ExpectDiagnostic' crash (task
--   static-refusals-become-absent-variants): the missing capability is the
--   open bug, and the recorded reason pins which mechanism declines it.
-- * 'ExpectNoCode' -- 'compile' succeeds, but each named variant of @main@
--   (@no-code probability@, @no-code probability integrate@, ...) is silently
--   absent: not compiled, and no refusal reason recorded. The pin names the
--   variants the bug removes, so a variant that is absent for an unrelated,
--   legitimate reason (integrate beside a neural read) cannot keep it holding
--   once the bug is fixed.
-- * 'ExpectWrongResult' -- compiles and runs, and the ordinary @p(...)@/
--   @cdf(...)@ rows below pin the value the bug actually produces (which is
--   known to be wrong). This shape needs no new assertion machinery -- the
--   header exists purely to document *why* the pinned number is wrong, since
--   the ordinary tuple comparison already fails loudly the day a fix changes
--   the computed value.
-- * 'ExpectBroken' -- the mechanism of failure is not pinned at all. The
--   ordinary @p(...)@/@cdf(...)@ rows below state the *idealized* (correct,
--   once-fixed) value instead of the currently-wrong one, and the check is
--   inverted: the case passes as long as the compiled program does *not yet*
--   produce that value (a crash, a refusal, a missing variant, or simply a
--   different number all count as "still broken") on any backend the file's
--   @backends:@ header declares that "TestKnownIssues" can evaluate
--   (interpreter, python). Reaches for this when a
--   repro is migrated without characterizing exactly how it currently fails
--   -- it still trips the moment a fix makes the idealized value correct,
--   without committing to a crash message or a specific wrong number that a
--   later, unrelated change could shift and make the case noisy for no
--   reason.
data ExpectFailure
  = ExpectCrash
  | ExpectDiagnostic String
  | ExpectRefused String
  | ExpectNoCode [CodeVariant]
  | ExpectWrongResult
  | ExpectBroken
  -- | A performance wall (task known-issues-performance-scaling-checks): over
  -- the program family the @.ppl@ template spans, the measured resource still
  -- grows faster than the stated polynomial degree. See 'GrowthSpec'.
  | ExpectGrowthAbove GrowthSpec
  -- | The emitted Python module is still larger than this many bytes when
  -- compiled under these flags, within this per-compile cap.
  | ExpectCodeSizeAbove Integer [CompileFlag] PointCap
  -- | The compile does not terminate: under these flags it still runs into
  -- this per-compile cap (time or allocation) rather than finishing or
  -- throwing. A compile that finishes is "may be fixed"; one that throws has
  -- changed shape, and fails too.
  | ExpectHang [CompileFlag] PointCap
  deriving (Show, Eq)

-- | A compiled variant of a function, as an @expect-failure: no-code@ pin
-- names it.
data CodeVariant = GenerateCode | ProbabilityCode | IntegrateCode
  deriving (Show, Eq, Ord, Enum, Bounded)

-- | The pin's spelling of a variant.
codeVariantName :: CodeVariant -> String
codeVariantName GenerateCode    = "generate"
codeVariantName ProbabilityCode = "probability"
codeVariantName IntegrateCode   = "integrate"

-- | One CLI compile flag, spelled exactly as on the command line, that a
-- performance pin compiles under (a @flags:@ line). Only the flags that change
-- what is compiled are accepted; a typo is a parse error, not a silently
-- ignored flag.
data CompileFlag
  = FlagOptimizer Int                -- ^ @-O N@
  | FlagNoIntegrate                  -- ^ @--noIntegrate@
  | FlagNoProbability                -- ^ @--noProbability@
  | FlagNoGenerate                   -- ^ @--noGenerate@
  | FlagPruneAnyChecks               -- ^ @--pruneAnyChecks@
  | FlagMaterializationBudget Int    -- ^ @--materializationBudget N@
  deriving (Show, Eq)

-- | The configuration a pin's flags select, on top of the given base (the
-- CLI's defaults are 'defaultCompilerConfig').
applyCompileFlags :: [CompileFlag] -> CompilerConfig -> CompilerConfig
applyCompileFlags fs c0 = foldl apply c0 fs
  where
    apply c (FlagOptimizer n)             = c { optimizerLevel = n }
    apply c FlagNoIntegrate               = c { noIntegrate = True }
    apply c FlagNoProbability             = c { noProbability = True }
    apply c FlagNoGenerate                = c { noGenerate = True }
    apply c FlagPruneAnyChecks            = c { pruneAnyChecks = True }
    apply c (FlagMaterializationBudget n) = c { materializationCardinality = n }

-- | What a growth pin measures at each point of its family.
data GrowthMetric
  = MetricCodeSize   -- ^ bytes of emitted Python (the default; deterministic)
  | MetricIRSize     -- ^ characters of the shown IR environment (deterministic)
  | MetricAlloc      -- ^ bytes the compile allocates (this thread's counter; near-deterministic)
  | MetricWallTime   -- ^ seconds of wall time (noisy; the fallback)
  | MetricEvalAlloc  -- ^ bytes the interpreter allocates answering the pin's @query:@ row
                     --   on the compiled program (the emitted code's runtime; near-deterministic)
  | MetricEvalTime   -- ^ seconds the interpreter takes answering that row (noisy)
  deriving (Show, Eq)

-- | Whether a metric runs the compiled program (and so needs a @query:@ row)
-- rather than measuring the compile.
isEvalMetric :: GrowthMetric -> Bool
isEvalMetric m = m `elem` [MetricEvalAlloc, MetricEvalTime]

-- | The hard per-compile limit of a performance pin. The allocation limit
-- decides; 'capSeconds' is a wall-clock backstop for a compile that stops
-- allocating ('backstopSeconds' unless the @cap:@ line states seconds).
data PointCap = PointCap
  { capSeconds    :: Double
  , capAllocBytes :: Integer
  } deriving (Show, Eq)

-- | The wall-clock backstop of an allocation cap: the allocation cap decides
-- (bytes allocated do not move with machine load), and the timeout is only
-- there for a compile that stops allocating. It is the time the cap would
-- take at 100 MB/s, ten times below the slowest compile rate measured
-- (1.06 GB/s): 8000 MB gives 80 s.
backstopSeconds :: Integer -> Double
backstopSeconds bytes = fromInteger bytes / 1e8

-- | A cap from its allocation limit, with the derived backstop.
pointCapFor :: Integer -> PointCap
pointCapFor bytes = PointCap { capSeconds = backstopSeconds bytes, capAllocBytes = bytes }

defaultPointCap :: PointCap
defaultPointCap = pointCapFor 8000000000

-- | A growth pin: the @.ppl@ is a template over one integer knob (see
-- "ScalingCheck"), compiled at each knob value in turn. The pin holds while
-- the metric's log-log slope between consecutive points exceeds 'growthDegree'
-- somewhere (or a point hits the cap); it fails, "may be fixed", once every
-- consecutive pair stays within it.
data GrowthSpec = GrowthSpec
  { growthDegree :: Int
  , growthKnob   :: String
  , growthValues :: [Int]
  , growthMetric :: GrowthMetric
  , growthFlags  :: [CompileFlag]
  , growthCap    :: PointCap
  , growthQuery  :: Maybe String
    -- ^ The @query:@ line of an @eval-alloc@/@eval-time@ pin, verbatim: one
    -- @p(...)@ or @cdf(...)@ query without an @=@ expectation, itself a
    -- template over the knob (expanded per point, like the @.ppl@).
  } deriving (Show, Eq)

-- | A double-quoted diagnostic substring, e.g. @"set-valued witness
-- construction failed"@. No escape handling -- a diagnostic is prose, never
-- itself containing a literal quote.
pQuotedString :: MonadParser m => m String
pQuotedString = L.lexeme sc (char '"' *> manyTill (satisfy (/= '"')) (char '"'))

-- An optional standalone `expect-failure: ...` header line, order-independent
-- with `backends:`/`slow`. See 'ExpectFailure' for the shapes.
pExpectFailureHeader :: MonadParser m => m ExpectFailure
pExpectFailureHeader = do
  symbol "expect-failure:"
  choice
    [ ExpectDiagnostic <$> (symbol "diagnostic" >> pQuotedString) <* pNewline
    , ExpectRefused <$> (symbol "refused" >> pQuotedString) <* pNewline
    , ExpectCrash <$ symbol "crash" <* pNewline
    , ExpectNoCode <$> (symbol "no-code" >> some pCodeVariant) <* pNewline
    , ExpectWrongResult <$ symbol "wrong-result" <* pNewline
    , ExpectBroken <$ symbol "broken" <* pNewline
    , pGrowthPin
    , pCodeSizePin
    , pHangPin
    ]

-- | One variant name of a @no-code@ pin. At least one is required: a bare
-- @no-code@ held while any variant was missing, which a legitimately absent
-- one satisfied after the bug was fixed.
pCodeVariant :: MonadParser m => m CodeVariant
pCodeVariant = choice [ v <$ symbol (codeVariantName v) | v <- [minBound .. maxBound] ]

-- | A follow-on line of a performance pin, read straight after its
-- @expect-failure:@ line (in any order among themselves).
data PerfLine
  = PerfKnob String [Int]
  | PerfMetric GrowthMetric
  | PerfFlags [CompileFlag]
  | PerfCap PointCap
  | PerfQuery String

-- | @expect-failure: growth above linear@ / @growth above polynomial K@,
-- followed by a required @knob:@ line and optional @metric:@, @flags:@, @cap:@.
pGrowthPin :: MonadParser m => m ExpectFailure
pGrowthPin = do
  symbol "growth"
  symbol "above"
  degree <- choice [1 <$ symbol "linear", symbol "polynomial" >> L.lexeme sc L.decimal]
  pNewline
  perf <- many (try pPerfLine)
  knobs <- return [ (k, vs) | PerfKnob k vs <- perf ]
  (knob, vals) <- case knobs of
    [kv] -> return kv
    [] -> fail "a `growth above` pin needs a `knob: NAME = v1, v2, ...` line"
    _ -> fail "a `growth above` pin takes exactly one `knob:` line"
  metric <- atMostOne "metric:" MetricCodeSize [ m | PerfMetric m <- perf ]
  flags <- atMostOne "flags:" [] [ f | PerfFlags f <- perf ]
  cap <- atMostOne "cap:" defaultPointCap [ c | PerfCap c <- perf ]
  query <- atMostOne "query:" Nothing [ Just q | PerfQuery q <- perf ]
  case (isEvalMetric metric, query) of
    (True, Nothing) -> fail "an `eval-alloc`/`eval-time` growth pin needs a `query:` line (the p()/cdf() query it runs)"
    (False, Just _) -> fail "a `query:` line belongs to an `eval-alloc`/`eval-time` growth pin only"
    _ -> return ()
  if degree < 1 then fail "a growth pin's polynomial degree must be at least 1" else return ()
  if length vals < 2 || or (zipWith (>=) vals (drop 1 vals)) || any (< 1) vals
    then fail "a growth pin's knob values must be at least two positive, strictly increasing integers"
    else return ()
  return (ExpectGrowthAbove (GrowthSpec degree knob vals metric flags cap query))

-- | @expect-failure: code-size above 40 KB@, followed by optional @flags:@
-- and @cap:@ lines. Units are decimal: B, KB (1000 B), MB (10^6 B).
pCodeSizePin :: MonadParser m => m ExpectFailure
pCodeSizePin = do
  symbol "code-size"
  symbol "above"
  bytes <- pByteSize
  pNewline
  perf <- many (try pPerfLine)
  if not (null [ () | PerfKnob _ _ <- perf ] && null [ () | PerfMetric _ <- perf ] && null [ () | PerfQuery _ <- perf ])
    then fail "a `code-size above` pin takes no `knob:`, `metric:` or `query:` line (it measures one program's emitted Python)"
    else return ()
  flags <- atMostOne "flags:" [] [ f | PerfFlags f <- perf ]
  cap <- atMostOne "cap:" defaultPointCap [ c | PerfCap c <- perf ]
  return (ExpectCodeSizeAbove bytes flags cap)

-- | @expect-failure: hang@, followed by optional @flags:@ and @cap:@ lines.
-- The cap is the pin's whole cost on every run, so a hang pin should state a
-- small allocation cap rather than inherit 'defaultPointCap''s 8000 MB.
pHangPin :: MonadParser m => m ExpectFailure
pHangPin = do
  symbol "hang"
  pNewline
  perf <- many (try pPerfLine)
  if not (null [ () | PerfKnob _ _ <- perf ] && null [ () | PerfMetric _ <- perf ] && null [ () | PerfQuery _ <- perf ])
    then fail "a `hang` pin takes no `knob:`, `metric:` or `query:` line (it compiles one program)"
    else return ()
  flags <- atMostOne "flags:" [] [ f | PerfFlags f <- perf ]
  cap <- atMostOne "cap:" defaultPointCap [ c | PerfCap c <- perf ]
  return (ExpectHang flags cap)

atMostOne :: MonadParser m => String -> a -> [a] -> m a
atMostOne _ dflt [] = return dflt
atMostOne _ _ [x] = return x
atMostOne what _ _ = fail ("a performance pin takes at most one `" ++ what ++ "` line")

pByteSize :: MonadParser m => m Integer
pByteSize = do
  n <- L.lexeme sc L.decimal
  unit <- choice [1000000 <$ symbol "MB", 1000 <$ symbol "KB", 1 <$ symbol "B"]
  return (n * unit)

-- | A non-negative number of seconds, with or without a fractional part.
pSeconds :: MonadParser m => m Double
pSeconds = L.lexeme sc (try L.float <|> (fromInteger <$> L.decimal))

pPerfLine :: MonadParser m => m PerfLine
pPerfLine = choice [pKnobLine, pMetricLine, pFlagsLine, pCapLine, pQueryLine] <* pNewline
  where
    pKnobLine = do
      symbol "knob:"
      name <- L.lexeme sc ((:) <$> letterChar <*> many (alphaNumChar <|> char '_'))
      symbol "="
      PerfKnob name <$> (L.lexeme sc L.decimal `sepBy1` symbol ",")
    pMetricLine = do
      symbol "metric:"
      PerfMetric <$> choice
        [ MetricCodeSize <$ symbol "code-size"
        , MetricIRSize <$ symbol "ir-size"
        , MetricEvalAlloc <$ try (symbol "eval-alloc")
        , MetricEvalTime <$ try (symbol "eval-time")
        , MetricAlloc <$ symbol "alloc"
        , MetricWallTime <$ symbol "wall-time"
        ]
    -- The rest of the line, verbatim: the query is a template (its `{{ }}`
    -- would not lex as a row), parsed per point by "TestKnownIssues".
    pQueryLine = do
      _ <- string "query:"
      hspace
      PerfQuery <$> some (satisfy (`notElem` ("\r\n" :: String)))
    -- Not 'symbol'/'sc': those skip `--` as a line comment, which would eat
    -- every long flag. Flags are separated by horizontal space only.
    pFlagsLine = do
      _ <- string "flags:"
      hspace
      PerfFlags <$> some (pFlag <* hspace)
    pFlag = choice
      [ FlagOptimizer <$> (string "-O" *> hspace *> L.decimal)
      , FlagNoIntegrate <$ try (string "--noIntegrate")
      , FlagNoProbability <$ try (string "--noProbability")
      , FlagNoGenerate <$ try (string "--noGenerate")
      , FlagPruneAnyChecks <$ try (string "--pruneAnyChecks")
      , FlagMaterializationBudget <$> (try (string "--materializationBudget") *> hspace1 *> L.decimal)
      ]
    pCapLine = do
      symbol "cap:"
      parts <- pCapPart `sepBy1` symbol ","
      let secs = [ x | Left x <- parts ]
          allocs = [ b | Right b <- parts ]
      if length secs > 1 || length allocs > 1
        then fail "a `cap:` line names at most one time and one allocation limit"
        else return ()
      let bytes = headOr (capAllocBytes defaultPointCap) allocs
      return (PerfCap (PointCap (headOr (backstopSeconds bytes) secs) bytes))
    pCapPart = try (Left <$> (pSeconds <* symbol "s"))
               <|> (Right <$> pByteSize)
    headOr d xs = case xs of { (x:_) -> x; [] -> d }

-- | A parsed @.tst@ file.
data TstFile = TstFile
  { tstBackends        :: [Backend]
    -- ^ The @backends:@ list ('defaultBackends' without one), plus the
    -- standalone @dense@ line.
  , tstSlow            :: Bool
  , tstExpectFailure   :: Maybe ExpectFailure
  , tstNoNormalization :: Bool
    -- ^ A standalone @no-normalization@ line: keep the program out of
    -- End2End's Normalization sweep, which samples the output and cannot
    -- cover a wide support. The file's comment says why.
  , tstIrContract      :: Maybe String
    -- ^ An @ir-contract: violated "<substring>"@ line: the compiler's output
    -- for this program is known not to type-check against the IR contract
    -- ('TestIRContract'), and the checker's message contains the substring.
    -- Fails when the program starts to check, like an @expect-failure:@.
  , tstCases           :: [TestCase]
  } deriving (Show)

-- The header lines are optional and may appear in any order. A missing
-- `backends:` header means 'defaultBackends' (the three scalar backends),
-- never 'allBackends'. A missing
-- `expect-failure:` header means 'Nothing' -- an ordinary corpus program.
pHeaders :: MonadParser m => m TstFile
pHeaders = go (TstFile defaultBackends False Nothing False Nothing [])
  where
    go h =
      (try pBackendsHeader >>= \bs' -> go h { tstBackends = bs' ++ filter (`notElem` bs') (extraTokens h) }) <|>
      (try pSlowHeader >> go h { tstSlow = True }) <|>
      (try (pFlagLine "dense") >> go (addToken Dense h)) <|>
      (try (pFlagLine "no-normalization") >> go h { tstNoNormalization = True }) <|>
      (try pExpectFailureHeader >>= \ef' -> go h { tstExpectFailure = Just ef' }) <|>
      (try pIrContractHeader >>= \m -> go h { tstIrContract = Just m }) <|>
      return h
    extraTokens h = filter (== Dense) (tstBackends h)
    addToken b h = if b `elem` tstBackends h then h else h { tstBackends = tstBackends h ++ [b] }

-- | @ir-contract: violated "some substring"@, the substring of the IR type
-- checker's message for a program whose compiled IR is known to violate the
-- contract.
pIrContractHeader :: MonadParser m => m String
pIrContractHeader = do
  symbol "ir-contract:"
  symbol "violated" >> pQuotedString <* pNewline

-- | A standalone header line holding one word.
pFlagLine :: MonadParser m => String -> m ()
pFlagLine w = do
  _ <- string w
  notFollowedBy (alphaNumChar <|> char '-' <|> char ':')
  sc
  pNewline

pTestFile :: MonadParser m => String -> m TstFile
pTestFile name = do
  scn
  h <- pHeaders
  tcs <- pTestCases name
  scn
  eof
  return h { tstCases = tcs }

parseTstFileFromString :: FilePath -> String -> Either String TstFile
parseTstFileFromString fp content =
  case runParser (runStateT (pTestFile fp) 0) fp content of
    Left err -> Left (errorBundlePretty err)
    Right (val, _) -> Right val

parseTstFile :: FilePath -> IO TstFile
parseTstFile fp = do
  content <- readFile fp
  either error return (parseTstFileFromString fp content)

-- | 'parseTstFileFromString' as the tuple most callers read.
parseTestCasesFromString :: FilePath -> String -> Either String ([Backend], Bool, Maybe ExpectFailure, [TestCase])
parseTestCasesFromString fp content = asTuple <$> parseTstFileFromString fp content

parseTestCases :: FilePath -> IO ([Backend], Bool, Maybe ExpectFailure, [TestCase])
parseTestCases fp = asTuple <$> parseTstFile fp

asTuple :: TstFile -> ([Backend], Bool, Maybe ExpectFailure, [TestCase])
asTuple t = (tstBackends t, tstSlow t, tstExpectFailure t, tstCases t)

-- ---------------------------------------------------------------------------
-- Showcase behavioural-freeze lines (examples/showcase.freeze)
-- ---------------------------------------------------------------------------
-- Each line pins the inference result of ONE named top-level definition, driven
-- directly by name rather than through `main`. See test/TestShowcase.hs.

data FreezeMode = FreezeProb | FreezeCdf
  deriving (Eq, Show)

-- FreezeCase <def> <args> <mode> <sample> <expected probability>
data FreezeCase = FreezeCase String [IRValue] FreezeMode IRValue Double
  deriving (Show)

-- An identifier followed by an OPTIONAL parenthesised argument list. The args
-- must be distinguished from the mode's own `(` -- they only bind when the `(`
-- immediately follows the name (no separating space, unlike `... p(`).
pFreezeArgs :: MonadParser m => m [IRValue]
pFreezeArgs = option [] (between (char '(') (symbol ")") (pIRValue `sepBy` symbol ","))

pFreezeCase :: MonadParser m => m FreezeCase
pFreezeCase = do
  sc
  name <- some (alphaNumChar <|> char '_')
  args <- pFreezeArgs
  sc
  mode <- choice [symbol "p(" >> return FreezeProb, symbol "cdf(" >> return FreezeCdf]
  sample <- pIRValue
  symbol ")"
  symbol "="
  expected <- L.signed sc (L.lexeme sc L.float)
  return $ FreezeCase name args mode sample expected

-- | Parse a whole showcase.freeze file. Blank lines and `--` comment lines are
-- dropped, then each remaining line is parsed independently so that a single
-- malformed line names itself in the error rather than derailing the file.
parseFreezeCasesFromString :: FilePath -> String -> Either String [FreezeCase]
parseFreezeCasesFromString fp = traverse parseLine . relevantLines
  where
    relevantLines = filter (not . irrelevant) . map (dropWhile (== ' ')) . lines
    irrelevant l = null l || "--" `isPrefixOf` l
    parseLine l = case runParser (runStateT (pFreezeCase <* eof) 0) fp l of
      Left err  -> Left (errorBundlePretty err)
      Right (v, _) -> Right v

parseProgram :: FilePath -> IO Program
parseProgram fp = do
  src <- readFile fp
  let prog =  tryParseProgram fp src
  case prog of
    Left str -> error $ "Error parsing " ++ fp ++ ": " ++ errorBundlePretty str
    Right p -> return p

-- ---------------------------------------------------------------------------
-- Corpus discovery (design testcases-corpus-restructure)
-- ---------------------------------------------------------------------------
-- The corpus moved from a flat `testCases/` into topic folders under
-- `test/cases/`. A base name is unique across the whole corpus regardless of
-- which topic folder it lives in, so callers that used to hardcode
-- `"testCases/" ++ name ++ ".ppl"` resolve the name through 'corpusPplPath'
-- instead of needing to know its folder.

-- | Root of the corpus.
corpusRoot :: FilePath
corpusRoot = "test/cases"

-- | The @known-issues@ folder is a sibling of the topic folders, not one of
-- them: its programs are *expected* to fail to compile (see
-- "TestKnownIssues"), so it is excluded from 'listCorpusPplFiles' -- every
-- ordinary corpus sweep (End2End, the batched groups, the @Corpus@
-- metamorphic properties, ...) assumes a corpus program compiles cleanly.
knownIssuesDirName :: String
knownIssuesDirName = "known-issues"

-- | Every @.ppl@ file under 'corpusRoot' (excluding 'knownIssuesDirName'),
-- found by recursing into topic folders -- a flat 'listDirectory' would miss
-- everything not directly at the top level.
listCorpusPplFiles :: IO [FilePath]
listCorpusPplFiles = walk corpusRoot
  where
    walk dir = do
      entries <- listDirectory dir
      fmap concat $ forM entries $ \e -> do
        let full = dir </> e
        isDir <- doesDirectoryExist full
        if isDir
          then if e == knownIssuesDirName then return [] else walk full
          else return [full | ".ppl" `isExtensionOf` full]

-- | Resolve a corpus base name (no directory, no extension) to its @.ppl@
-- path. Errors loudly -- rather than returning 'Nothing' -- on zero or more
-- than one match: a typo or a duplicated name should fail the suite, not
-- silently test nothing, or the wrong program.
corpusPplPath :: FilePath -> IO FilePath
corpusPplPath baseName = do
  matches <- filter ((== baseName) . takeBaseName) <$> listCorpusPplFiles
  case matches of
    [one] -> return one
    []    -> error ("corpusPplPath: no corpus program named " ++ baseName
                    ++ " found under " ++ corpusRoot)
    ms    -> error ("corpusPplPath: ambiguous corpus program name " ++ baseName
                    ++ ": " ++ show ms)

-- | The @.tst@ sibling of a base name's @.ppl@ path.
corpusTstPath :: FilePath -> IO FilePath
corpusTstPath baseName = do
  p <- corpusPplPath baseName
  case stripExtension ".ppl" p of
    Just base -> return (base ++ ".tst")
    Nothing   -> error ("corpusTstPath: not a .ppl path: " ++ p)
# Test suite reference

Structure of the test suite, the `.tst` format, the known-issues corpus, rewrite invariance and the test tiers. Procedures (what to run when) are in CLAUDE.md.

## Test Structure

The suite runs under tasty (`tasty-quickcheck` for properties, `tasty-hunit`
for unit tests). It is split across **two cabal test-suites**, each its own
executable/OS process: `haskell-dppl-test` (`test/Spec.hs`, everything below
except Corpus) and `haskell-dppl-test-corpus` (`test-corpus/SpecCorpus.hs`,
just the `Corpus` group, module `TestCorpus`). `stack test` builds and runs
both automatically, plus a third, `nest-ir:test:nest-ir-test`
(`nest-ir/test`, the IR package's own suite: the IR type checker's constructs,
builtins, rejections and environment rules, and the result layout
(`SPLL.IR.PResult`) and the testkit's answer parsing, built from hand-written IR with no frontend; the main suite's `IRTypeCheck` group keeps the "accepts compiler
output" checks). `--ta` patterns only reach whichever one you invoke
directly (`stack test haskell-dppl:test:haskell-dppl-test-corpus --ta '-p ...'`), since each
process gets its own tasty CLI. This split exists because `Corpus` compiles
the whole `test/cases/` corpus 8 times over (once per config it needs to
cross-check), and tasty holds its whole `TestTree` — including those
compiled-program closures — alive for a process's entire run; sharing a
process with the rest of the suite meant that ~1.4GB+ never got released
before End2End/Fuzz/etc. piled their own allocations on top, which is what
drove a combined `stack test` to an OOM kill (`SIGKILL`/`-9`, no assertion
failure) on a memory-constrained machine. See `TestCorpus`'s module haddock
for the measurements. `TestSupport.hs` holds the handful of compile/query
helpers (`topKConf`, `irDensity`, `reasonablyClose`, ...) both suites need,
since they can't import each other's `main-is` module.

The backend agreement harness is a public sublibrary of the IR package,
`nest-ir:testkit` (`nest-ir/testkit/`), which every test binary depends on. It
imports nothing from the frontend and knows nothing of SPLL programs:
`SPLL.TestKit.Answer` (the drivers' output protocol, `parseAnswerLine`, the
`_ser` serializers, `probAgrees` and `probTolerance`), `SPLL.TestKit.Runner`
(`runModuleBatch`: one Python or Julia process per batch, each case's module in
its own namespace; the shared torch worker; `findTorchPython`/`noTorch`,
`findJulia`, `juliaTestFlags`, `qualifyConstructors`) and
`SPLL.TestKit.Census` (the construct inventory `irConstructs`, the certified
construct lists and the program censuses). What is about SPLL programs (the
typed agreement property's `AgreementCase`, its `Query` and drivers, the
support check of a generate sample) stays in `test/BackendAgreement.hs`.

Each module exports a `TestTree` which `Spec.hs` (or, for Corpus,
`SpecCorpus.hs`) assembles into the top-level groups (`--ta '-l'` prints the
current list for whichever binary you run):

- `test/Spec.hs` — main entry and the static `Spec` properties.
- `test-corpus/SpecCorpus.hs` / `test/TestCorpus.hs` — the `Corpus` group of
  metamorphic properties generated from `test/cases/` (validation,
  sampling-vs-PDF, topK, branch counting, P(ANY)=1, log-space vs linear, and
  `-O0` vs the default `-O2` — the optimizer is a rewrite, so the two levels
  must agree exactly on every corpus query point; a `.tst` expectation alone
  would not have caught a dangling chain-name reference that constant
  folding happened to delete). It compiles the corpus under six configs.
  The topK thresholds 0, 0.05 and 0.1 share one compile, re-thresholded with
  `withTopKCutoff`, because the cutoff is a runtime parameter. topK +
  `logSpace` keeps its own compile.
- `test/TestParser.hs` / `TestInternals.hs` — parser and internal-function
  unit tests
- `test/TestRejection.hs` — unhappy-path: invalid or ill-typed programs must
  be rejected with the expected reason
- `test/TestModality.hs` / `TestModalityInfer.hs` — the capability lattice
  and its projection; hand-verified modalities the engine must pin
- `test/TestDeterminism.hs` — the forward determinism dataflow and its
  call-graph fixpoint
- `test/TestWriteLogitsProperties.hs` — AutoNeural writeLogits, plus corpus-driven
  writeLogits/readLogits roundtrip checks on slot layout and semantics
- `test/TestShowcase.hs` — documentation drift guard: `examples/showcase.*`
  (incl. the `.freeze` definitions) and every ` ```spll ` block in
  `README.md` as a doctest
- `test/End2EndTesting.hs` — `.ppl`/`.tst` integration against interpreter,
  Julia and Python, plus the batched groups (see `batched-mode-pytorch-tensorizer.md`)
- `test/Rewrites.hs` / `test/TestRewrites.hs` — the rewrite-invariance net
  (groups `RewriteInvariance`, `RewriteInvarianceCorpus`, `RewriteSequences`,
  `RewriteIntegration` and `OfToggleCompilesIdentically`; see "Rewrite invariance" below)
- `test/TestKnownIssues.hs` — drives `test/cases/known-issues/`: pinned
  repros of open compiler bugs, each declaring which failure shape
  it demonstrates (see "Known-issues corpus" below)
- `test/ScalingCheck.hs` — the pure half of the known-issues performance pins:
  program-family templates and the growth verdict (see "Performance pins")
- `test/TestFuzz.hs` — `Fuzz`, inside the opt-in `Slow`/`Aspirational`/`SuperSlow` groups,
  plus `Shrinker` (the typed generator's shrink contract) and `Admission
  oracle`, which are in the default suite
- `test/BackendAgreement.hs` / `BackendCoverage.hs` — the batched backend
  drivers behind `prop_Fuzz_BackendsAgree`, and the corpus-minus-fuzz construct
  exception lists, for that property and for the IR fuzz generator (see
  `fuzz-testing.md`, "Backend agreement" and "IR-level backend agreement")
- `nest-ir/testkit/SPLL/TestKit/IRFuzz.hs` — the IR fuzz generator behind `prop_Fuzz_IRBackendsAgree`
  (Slow), with its filed refusal and disagreement families; its `IR fuzz
  generator` group is in the default suite (see `fuzz-testing.md`, "IR-level
  backend agreement")
- `test/GenerateCensus.hs` — `Slow.GenerateCensus`: every non-sampling
  construct of a corpus generate body also occurs in a corpus inference body
  (exact list `generateOnlyConstructs`), the generate half of the
  corpus-minus-fuzz argument
- `test/AdmissionOracle.hs` — the ModalityInfer ↔ IRCompiler admission
  contract (see `modality-and-admission.md`, "The admission contract"), driven by the `Slow` property
  `prop_Fuzz_AdmissionTotality`
- `test/TestCaseParser.hs` / `ArbitrarySPLL.hs` / `TestTolerances.hs` — the
  `.tst` parser, QuickCheck generators, shared numeric tolerances
- `test/CorpusSweep.hs` — the registry every whole-corpus check is built
  through (see "Corpus sweeps" below)
- `nest-ir/test/TestSamplingPrimitives.hs` — `SamplingPrimitives`: the scalar Python
  and Julia sampling primitives checked one at a time (see "Sampling
  primitives" below)

### Sampling primitives

A generate body reaches its runtime only through `rand` (`IRSample
IRUniform`), `randn` (`IRSample IRNormal`) and `categorical_index`
(`BCategoricalIndex`). Each backend has a check of each:

| primitive | interpreter | scalar Python | Julia | batched Python |
|---|---|---|---|---|
| `rand` | `Corpus.SamplingMatchesPDF` | `SamplingPrimitives.Python` | `SamplingPrimitives.Julia` (`Base.rand`) | `generate-density-matches-expected` |
| `randn` | same | same | same (`Base.randn`) | same |
| `categorical_index` | exact CDF-boundary tests (`Internals.categorical index`) | `SamplingPrimitives.Python`: list, `InferenceList` and the `cumsum` path (numpy array) | `SamplingPrimitives.Julia`: `Array` and `InferenceList` | one-hot (`wide neural domain`) plus the generate density check |

`SamplingPrimitives` runs one subprocess per backend (`python3`, and `julia`
when it is on the PATH; the Julia checks are skipped with a note otherwise).
`categorical_index` is compared exactly with the interpreter on the
`Internals.categorical index` fixture, which is where an offset or a `<`/`<=`
slip shows. `rand` and `randn` are checked on 10^5 draws at a fixed seed:
range, mean and variance within 5 standard errors, and a Kolmogorov-Smirnov
distance below its 0.1% critical value. The cumsum check is skipped with a
note when `python3` cannot import numpy. `nest-ir/test/prelude_numerics_probe.py`
classifies all three as not on the float path, so the prelude probes leave
them to this group.

### Sampler checks: generate against the density

Two interpreter sweeps compare a corpus program's forward sampler with its
`.tst` rows, over every interpreter-routed program, neural ones included (their
mock envelopes shaped as End2End shapes them):

- `Corpus.SamplingMatchesPDF` estimates each `p()` row of dim 0 or 1 from
  1000 draws, retried on doubled fresh draws up to five times. Floats are
  windowed; ints, bools, `Either` branches, ADT constructors and symbols match
  exactly; an `ANY` slot matches every draw, so a marginal row estimates the
  marginal. A float coordinate some draw hits exactly is an atom and is matched
  exactly too. A row whose dim exceeds the continuous coordinates left is the
  density of a null event (`x == 0.0` observed `True`) and passes with a label.
  On a `no-normalization` program a draw that raises is failure mass; anywhere
  else it fails the row. Rows marked `no-sample` are skipped, and the programs
  in `TestCorpus.knownSamplerMismatches` must still miss, each owned by a
  ticket.
- `Corpus.SamplesInSupport` covers the dim >= 2 rows, where a window would
  need too many draws: at each such row's parameters, 200 draws must each
  have a finite, positive density. It checks the support, not the weights.

Neither reaches a program without `p()` rows (cdf-only, `argmax_p`,
writeLogits and encode programs), and the scalar Python and Julia `generate`
are only called once per program, for crash-freedom.

## Corpus sweeps

A check that iterates over the programs of `test/cases/` is a **sweep**, and
every sweep is built through `CorpusSweep.corpusSweep` (one tasty node per
program) or `corpusSweepAll` (one node built from the whole selected slice: a
batch, a few aggregate properties, a single test looping over it), from a
`SweepSpec`:

```haskell
SweepSpec { sweepName = "End2End.Python", sweepTier = Default, sweepSlow = SkipSlow
          , sweepSelect = \e -> routed Python e && hasQueries e
          , sweepNote = "every p()/cdf() row against the emitted Python" }
```

A sweep costs one compile or run per corpus program, about 500 of them, so
adding one is not like adding a unit test. Spelling it as a `SweepSpec` makes
it one visible line in a diff, and `grep -n 'SweepSpec' test/*.hs` lists them
all.

- **The corpus is parsed once per binary** (`loadCorpus`, in `Spec.hs` and
  `SpecCorpus.hs`) and handed to every sweep. A `CorpusEntry` holds the parsed
  program and the raw `.tst` rows. Compiles and mock-shaped rows are each
  sweep's own business (`End2EndTesting.shapedCases`).
- **Tiering.** `sweepTier` (`Default`, `Slow`, `Aspirational`) decides which
  environment variable the sweep needs. With its tier off it builds an empty
  group. `sweepSlow` applies the `.tst` `slow` header: `SkipSlow` (the usual
  policy), `OnlySlow` (the `End2End (slow)` twins) or `IgnoreSlow` (static
  checks that neither compile nor run the program, and the population checks
  in `Slow`, below).
- **The cost table.** Every test of a sweep runs under a clock. After the run,
  each binary prints one line per sweep that ran a test: tier, programs
  selected, tests run, build time (the `IO` that built the tree, e.g.
  BatchedPython's eligibility compiles) and test time summed over its tests.
  The last line gives the sweeps' share of the time summed over every test of
  the binary. Tests run in parallel, so summed times exceed the wall time and
  include waiting for a core. Compare them between runs on one machine, not
  with the wall clock. A sweep whose tests share lazily compiled programs
  (the `Corpus` properties' per-config maps) charges each compile to
  whichever test forced it first.
- **The bypass check.** `Internals."no corpus loader is called outside
  CorpusSweep"` fails if a test module other than `CorpusSweep.hs` (and
  `TestCaseParser.hs`, which defines `listCorpusPplFiles` and resolves single
  programs by name with it) calls a corpus loader (`sweepLoaderNames`). A
  lookup of one program by name (`corpusPplPath`) is not a sweep and is fine
  anywhere.

## The `.tst` format

A `.tst` file may start with optional header lines, in any order: a
standalone `slow` line; `dense` (declares a finite query domain, and always
checks the rows on the dense entry points), a line of its own;
`no-normalization`
(keeps a program out of `End2End.Normalization`, which samples the output and
cannot cover a wide support; the file's leading comment says why); and, for a
`test/cases/known-issues/` file only, `expect-failure: <shape>` (design
testcases-corpus-restructure — see "Known-issues corpus" below); and
`ir-contract: violated "<substring>"` for a program whose compiled IR is known
not to type-check ("The IR contract on the corpus").

**The interpreter is the oracle** (impact analysis M2, docs-repo task
`impact-analysis-m2-drop-runtime-from-key`). An ordinary corpus file names no
backends: every row is checked on the interpreter, and only there. Whether the
scalar Python and Julia backends agree with it is the backend-agreement
fuzzers' question (`docs/fuzz-testing.md`). `End2End.Python`, `End2End.Julia`
and their WriteLogits groups run a program's rows only when its construct
census leaves the set the fuzzers certify (`SPLL.TestKit.Census`, see "Impact
analysis" below), which today selects no program. A `backends:` line
(`backends: python`, any non-empty subset of `interpreter`, `julia`,
`python`, `batched`, `dense`) survives in two places: a corpus program the
interpreter cannot serve, which must be listed in
`End2EndTesting.interpreterServesExempt` (empty) and whose rows then run on
the backends the line names, and the known-issues pins, where it says on which
backends the bug lives. `End2End."a .tst names backends only for a program
the interpreter cannot serve"` holds the corpus to that.

**Batched admission is universal** (docs-repo task
`batched-admission-universal`). No header selects batched mode: every corpus
program with `p()`/`cdf()` rows is asserted batched eligible (a batched
compile, a `generateFunctionsBatched` emission, and batchable query points),
the non-slow ones by `BatchedPython.batched-eligible` and the `slow` ones by
`BatchedPython (slow).batched-eligible` (bar `slowForCompileCost`). A refusal
is a bug. The exceptions are the exact list
`End2EndTesting.batchedAdmissionExceptions`, one ticket per row, empty when
the list was introduced; a row whose program becomes eligible fails as stale.
`End2EndTesting.batchedRunExceptions` keeps an eligible program whose batched
kernel is too slow to run out of the Slow group's topK differentials and
batched-vs-expected, also with a ticket per row. `batched` survives only as a backend a known-issues pin's `backends:` line
names; `loadCorpus` refuses it on an ordinary program, and a standalone
`batched` line no longer parses.
Comments are only allowed as a leading/trailing block, not interleaved
between test cases; an unparseable line is a hard parse failure naming
the file and line. Beware CRLF files when adding a token by script —
append before the `\r`.

## `.tst` expectations: prob, dim and the impossible shape

Expected values are compared with `probTolerance` (1e-4). A `p(...)`/
`cdf(...)` expectation has two shapes (`TestCaseParser.Expectation`):

- **`p(x) = (prob, dim)`** or **`p(x) = (prob, dim, imposs)`** — an ordinary
  point. `prob` and `dim` are *both always checked*, on every backend the
  row runs on, unconditionally — there is no "probability
  happened to compute to zero so skip the dim check" special case. The
  optional third component is the expected impossibility flag, checked when
  present; omitting it (most pre-existing corpus lines) means "don't check
  the flag". The corpus rows that pin it target its *structural* semantics
  rather than a zero test — notably `normal p(40.0)`, a 40-sigma tail whose
  density underflows to a hard `0.0` while `imposs` must stay `False` and
  `dim` must still state the true `1.0` (it's on-support, just a tiny
  density — dim is meaningful there and is checked like any other row).
  The dim is an integer (the compiler's result carries it as an `Int`), so
  `(0.35, 0)` and the corpus's older `(0.35, 0.0)` both parse, and a
  non-integral or negative dim is a parse error. The Python and Julia row
  checks assert the dim's runtime *type* too, on `is impossible` rows as
  well: both languages hold `0 == 0.0`, so a value check alone would pass a
  float dim (task `presult-dim-as-int`).

- **`p(x) is impossible`** / **`cdf(x) is impossible`** — the dedicated
  shape for a genuinely impossible query point (wrong `Either` arm,
  off-support sample, unmatched indicator, ...). At such a point the dim has
  no fact of the matter (a hard zero is neither a density nor a mass), so
  none is stated or checked; `prob` is asserted `0` and `imposs` is asserted
  `True`, both unconditionally. This is the *only* way to spell a
  zero-probability, impossible point — `TestCaseParser.pTupleExpectation`
  refuses a `(0.0, dim, True)` tuple outright (a hard parse-time error naming
  the file and line), so a `.tst` author can never write a numeric dim that
  silently goes unchecked. Task `tst-dim-unasserted-at-zero-probability`
  closed that gap: an earlier, purely-documentary pass over this same task
  (corpus sweep + a note, no grammar change) was reopened and redone
  properly once a human review pointed out it left the structural hole open;
  the whole corpus was swept mechanically at the time (25 files' worth of
  `(0.0, dim, True)` rows rewritten to `is impossible`) and every remaining
  zero-probability `(prob, dim)` row was verified against the interpreter
  under the new unconditional dim check.

A zero-probability point that is *not* impossible (the rare on-support
underflow case, `normal p(40.0)`-style) still uses the ordinary tuple shape
with an explicit `imposs = False` third component — omitting the third
component on a zero-probability tuple row is legal (means "don't check the
flag") but unusual, since such a row is exactly the case where stating and
checking `imposs` is most informative.

A query point is written in the *value* grammar (`Parser.pValue`), which
covers ADT constructor values by juxtaposition — `p(Leaf)`,
`p(Node Leaf Leaf)`, `p(Node (Node Leaf Leaf) 0.5)`; a field that is itself
an application needs parentheses. Prefer querying an ADT program at a point
over querying a `Bool`/`Float` projection of it: the projection never
reaches a sibling constructor's field accessors, which is how
`forward-missing-constructor-guard` shipped.

## Known-issues corpus (`test/cases/known-issues/`)

A sibling of `test/cases/`'s topic folders (design
testcases-corpus-restructure), holding `.ppl`/`.tst` pairs pinned to a
*specific, still-open compiler bug* rather than a working feature. It is
**excluded** from every ordinary corpus sweep (`TestCaseParser.listCorpusPplFiles`,
so End2End, the batched groups and the `Corpus` properties never see it) —
those all assume a corpus program compiles cleanly, which a known issue by
definition does not. `TestKnownIssues.hs` discovers this folder on its own and
checks each pair's `.tst` against its `expect-failure:` header instead:

```
expect-failure: crash                          -- an uncaught exception, message unpinned
expect-failure: diagnostic "some substring"    -- an uncaught exception whose message contains this
expect-failure: refused "some substring"       -- compiles; some variant is absent with a recorded refusal reason containing this
expect-failure: no-code probability            -- compiles, but main's named variant(s) are absent with no recorded reason
expect-failure: wrong-result                   -- compiles and runs; the p()/cdf() rows below pin the known-wrong value
expect-failure: broken                         -- mechanism unpinned; the p()/cdf() rows below state the idealized value instead
expect-failure: growth above polynomial 2      -- a performance wall: a templated family still grows faster than this
expect-failure: code-size above 60 KB          -- the emitted Python is still larger than this
expect-failure: hang                           -- the compile still runs into its cap instead of finishing
```

A `no-code` pin names the variants the bug removes (`no-code probability`,
`no-code probability integrate`), and fails once any of them compiles or gains
a refusal reason. Name only what the bug takes away: a variant that is absent
for an unrelated reason, such as integrate beside a neural read, would keep a
bare "some variant is missing" check holding after the fix.

`crash`/`diagnostic` are checked against an exception thrown while *forcing*
`compile`'s result — a graceful `Left` (an intended, working refusal) does not
satisfy either; that is what `TestRejection.hs` is for. `refused` is the
graceful form of an open capability gap: the compile succeeds and some
function's variant is absent with a recorded reason (`refusedVariants`)
containing the substring. Fourteen `diagnostic`/`crash` pins moved there when
static refusals stopped crashing the compile. `wrong-result` rows pin the
value the bug produces today: the program must compile, and each p()/cdf()
row must still match its pinned (wrong) value, within `probTolerance`, on
every backend the `backends:` header declares that the harness can evaluate
(the same interpreter and Python checks `broken` uses, described next). A
different number, a crash, a refused compile or query, or a pin with no
p()/cdf() rows all fail. So a pin fails both the day its bug is fixed (move
the program into the ordinary corpus with the idealized rows) and the day the
wrong value drifts (re-pin it). Before task
`known-issues-wrong-result-rows-unchecked` these rows were not evaluated at
all, and three of the four pins they held turned out to be fixed already.

`broken` is the loose fallback for a repro that was migrated without
characterizing exactly how it currently fails (no exact crash message or
wrong value pinned down by hand). The rows below the header instead state the
*idealized* value -- what the fixed compiler should produce -- and
`TestKnownIssues.hs` runs each row on every backend the `backends:` header
declares (read as everywhere else: no header means interpreter, julia,
python) that it can evaluate -- the interpreter in-process, Python through
End2End's own emitted-module script, and batched through the corpus's own
`batched-vs-expected` driver -- and asserts the compiled program does
**not yet** match it on any of them, within the ordinary `probTolerance`; a runtime crash, a refused compile, a missing variant, or a
merely different number are all "still broken" and pass, while an exact match
fails loudly ("may be fixed now"), naming the backend. The header says where
the bug is pinned: a Python-only bug (e.g. the emitted module failing to load)
is spelled `backends: python`, so the interpreter already giving the right
answer is not misreported as a fix, and a batched-only bug (one the batched
agreement arm found) is spelled `backends: batched`. A batched row needs a
torch-enabled Python: without one it fails, unless `NEST_SKIP_TORCH=1` skips
it, and a row batched mode cannot express (an `impossible` row, a `VAnyExcept`
point) fails rather than running nothing. Julia and dense are not evaluated
here (a missing `julia` binary would read as "still broken", a silently green
pin), and a `broken` or `wrong-result` pin declaring *only* those fails
loudly rather than passing vacuously. This trades away the free "which exact
mechanism regressed" signal `diagnostic`/`wrong-result` give for robustness
against unrelated code churn shifting a pinned message or number -- appropriate
when nobody has run the repro yet to observe its actual failure mode.

### Performance pins: growth and code size

Two further `expect-failure:` shapes pin a *performance wall* rather than a
wrong answer (task known-issues-performance-scaling-checks). Both are checked
in `TestKnownIssues.hs`, with the pure half (templates, the verdict) in
`test/ScalingCheck.hs`:

```
expect-failure: growth above polynomial 2      -- or: growth above linear
knob: N = 2, 4, 6, 8, 10                       -- required; >= 2 increasing positive values
metric: code-size                              -- optional: code-size (default) | ir-size | alloc | wall-time (deprecated)
                                               --   | eval-alloc | eval-time (these two need query:)
query: p(True{{for i in 1..N}}, {{i}}{{end}})  -- the query an eval metric answers, a template like the .ppl
flags: -O 0 --noIntegrate                      -- optional, CLI spelling
cap: 8000 MB                                    -- optional per-compile allocation cap (the default; backstop 80 s)

expect-failure: code-size above 60 KB          -- B, KB = 1000 B, MB = 10^6 B
flags: --pruneAnyChecks                        -- optional, as above; cap: too

expect-failure: hang                           -- flags: and cap: optional, as above
cap: 500 MB                                    -- allocation cap decides, wall backstop derived (5 s); state a small one: the cap is the pin's cost on every run
```

The follow-on lines come straight after the `expect-failure:` line, in any
order among themselves. `flags:` accepts `-O N`, `--noIntegrate`,
`--noProbability`, `--noGenerate`, `--pruneAnyChecks` and
`--materializationBudget N`, applied over `defaultCompilerConfig`. Any other
flag is a parse error, not ignored.

**Growth.** The `.ppl` is a template over the knob: `{{N}}`, `{{N-1}}`,
`{{i+2}}` stand for integers, and `{{for i in 1..N sep ", "}}...{{end}}`
repeats its body (inclusive bounds, an optional separator, nestable). Text
outside `{{ }}` is copied verbatim, so `of 4x.{...}` is fine. A template
beats a directory of pre-generated variants because the knob is explicit.
The harness compiles each knob value in turn and takes the local log-log
slope `log(f2/f1) / log(n2/n1)` between consecutive points. That slope is the
apparent polynomial degree: exactly k for `n^k`, and rising with n for an
exponential. The pin holds once some pair's slope exceeds the degree plus
a margin (0.25 for code-size and ir-size, 0.5 for alloc and eval-alloc, 1.0
for wall-time and eval-time),
or once a point hits the cap. The climb stops there, so the expensive points
are only paid for after a fix. If every pair stays within the bound, the pin
fails with "may be fixed" and prints the table. A first point that already
hits the cap means the knob values are too large, and fails. Choose knob
values so that a family growing within the bound would stay far below the
cap: a capped point counts as evidence of superpolynomial growth.

The metrics, deterministic first: `code-size` counts the bytes of emitted
Python, `ir-size` the characters of the shown `IREnv`, `alloc` the bytes this
thread allocated during compile and codegen (GHC's per-thread allocation
counter, which parallel tests do not disturb), and `wall-time` seconds. A
wall the optimizer folds away (the module comes out linear, but the
unoptimized IR does not) is still visible at `-O 0`, or as `alloc` at the
default `-O2`.

`eval-alloc` and `eval-time` measure the *run* of the compiled program, for a
wall that compiles fast to a small module whose code is exponential to
execute (a joint enumeration the compiler should have factorised). Each point
compiles, then answers the `query:` row on the IR interpreter inside the same
cap, and the metric is that query's own allocation (or seconds); the
compile's is not counted. The row is one `p(...)` or `cdf(...)` query with no
`=` expectation: its value is not checked, since correctness is the ordinary
corpus's job. It is a template over the knob like the `.ppl`, so its arity
and neural envelopes can follow the family. The interpreter runs the same
optimized IR the backends emit, so its allocation tracks the emitted code's
work: for the former pin `defineBoundSumsComparedEvalGrowth` (now
`let-bindings/defineBoundSumsCompared`) the interpreter's slope over the
domain size (about 6) matched the emitted Python's wall time. Prefer
`eval-alloc`; it is near-deterministic.

**Code size.** The program compiles and its emitted Python must still exceed
the bound. A fix that shrinks it below the bound fails the pin.

**Hang.** The compile must still run into its cap. A compile that finishes
fails the pin as "may be fixed", and so does one that throws, because the bug
has then changed shape. A non-terminating loop that allocates hits a small
allocation cap in well under a second.

**The cap.** Every compile runs under a per-thread allocation limit
(`enableAllocationLimit`) and a `timeout`, so a runaway compile is killed and
recorded as "exceeded" instead of hanging the suite or exhausting memory.
Bounding allocation also bounds what the compile can retain. **The allocation
cap decides**: bytes allocated do not move with machine load, while compile
wall time inflates 2-7x when another test process shares the machine (measured
for compile-cost-ledger). The `timeout` is only a backstop, derived from the
allocation cap at 100 MB/s (ten times below the slowest compile rate measured,
1.06 GB/s): the default 8000 MB gives 80 s. A `cap:` line therefore states
bytes (`cap: 2000 MB`). It may add seconds (`cap: 3 s, 2000 MB`) only for a pin
whose compile does not allocate, a true non-allocating hang. A point that hits
the backstop without reaching the allocation cap is reported as such ("did not
allocate its way there"): it fails a growth or code-size pin, and is neither
growth evidence nor "knob values too large". A hang pin passes on it and says
"backstop". The `wall-time` and `eval-time` metrics are deprecated (the
pin's info line says so): use `alloc` / `eval-alloc`. A hang pin's cap is its
cost on every run, so keep it small. A growth pin's family
point that is refused, crashes or fails to parse fails the pin, as does a
code-size pin that hits its cap: these pins describe programs that compile,
only too expensively. Positive-polarity guards ("stays polynomial") for walls
that are already fixed stay `TestInternals` growth tests, as before. The
known-issues folder holds only open bugs.

The pins today, together about 1.2 s of the default suite:
`nestedEqualityChainGrowth` (alloc at `-O2`, about 2.2x per level),
and `gaussianTrajectoryUnprunedModuleSize` (code size), among others. The harness's own tests are
`KnownIssuesScaling` (templates, slopes, the climb) and `KnownIssuesHarness`
(both caps, header parsing).

This coexists with `TestRejection.hs` rather than replacing it: a genuinely
bespoke, multi-assertion regression (e.g. one that additionally checks a
*different*, unaffected variant) stays a hand-written HUnit group there — this
mechanism is for the common single-diagnostic shape only, and migrating the
existing `TestRejection.hs` groups onto it is out of scope. Seeded with
`correlatedGaussianLetSharesLatent` (task
correlated-gaussian-let-shares-latent), the `diagnostic` shape, whose fuller
multi-assertion sibling is `TestRejection.SetWitnessSharedLatent`. That seed
has since been fixed and moved to `let-bindings/` (affine-gaussian-forms M2).

### The IR contract on the corpus

`IRContract` (`test/TestIRContract.hs`) compiles each corpus program and runs
the IR type checker (`checkIREnvWith`, with the program's mock oracle as
externals) on two environments of the same compile: the IR before the
optimizer, after the select pass (`"After Select Pass"`, which is where
`IRSelect` enters under `--batched`), and the final one. A failure names
the stage: `pre-optimizer` is a compiler violation, `final` alone an optimizer
or batched post-pass one. Since `CheckedIR` (step C3 of ir-package-boundary)
`Prelude.compile` checks the IR itself, once, after the per-value install, and
every pass checks its output: the first is a compile error (stage `handover`
here), the second raises (stage `pass`). The two checks above are independent
of that wiring. A corpus row can pass over a violating IR whose
offending code is unreachable, so this checks what the rows cannot.

- **Default tier**, `IRContract.Corpus`: every non-`slow` program, compiled at
  the default config, with `--batched` and with `--topK 0.1`; and
  `IRContract.KnownIssues`, the known-issues programs (but not the performance
  pins, which have no program to check). About 6 s wall (`--topK` adds about
  2 s). The checker itself is cheap (about a
  second over the whole corpus); the cost is the compile, which the sweep does
  not share with other sweeps.
- **Slow tier**, `Slow.IRContractConfigs (slow)`: `--logSpace` and
  `--countBranches` for every program, and all five configs for the `slow`
  programs.
- **Known violations.** `ir-contract: violated "<substring>"` in a `.tst`
  (ordinary or known-issues) requires some check to be rejected with a
  message containing the substring, and fails the day the program checks, like
  `expect-failure:`; a rejection with another message fails too (the violation
  changed shape). Put it on the known-issue that causes it. A program that
  does not compile has no IR and passes.
- **No impact skipping.** The verdict depends on the checker, which the
  manifest's keys do not cover, and the compile is never skipped; the sweep
  runs every time. A skipped End2End check is therefore no gap in the contract
  check.

### Duplication census: catching a fan-out at depth 2

A growth pin guards a wall already found. The duplication census (design
ir-duplication-census, `SPLL.DuplicationCensus`) is the tripwire for the next
one: an exponential compile blowup shows up as *copies* long before it shows
up as size, since a construct copied b times per nesting level already occurs
b² times at depth 2. For each function body of a program's `-O0` IR (`gen`,
`prob`, `integ`, ..., every per-mask variant on its own), the census counts
the occurrences of every subtree of at least 30 nodes, keyed up to renaming
of the variables the subtree binds itself (its binders hash as de Bruijn
indices, its free names verbatim, so two compiles of one expression match but
two different outer variables do not). M is the copy count of the most-copied
subtree. It ignores guards, unlike CSE, and reads the IR before the optimizer,
whose CSE is what hides these copies at `-O2`.

- **Corpus ratchet** (`End2End.DuplicationCensus`, default tier, in
  `test/TestDuplicationCensus.hs`). One test per corpus program, `slow` ones
  included bar `slowForCompileCost`, on the `-O0` compile End2End already
  holds. Every body's M must be exactly its pin in
  `test/duplication-census-pins.txt`, or at most 2 if it has none. A rise
  fails with the copied subtree and its fresh-name tags (which usually name
  the compiler site that built it); a fall fails too, so a pin goes down in
  the commit of the fix. The failure prints the pin line to use. About 3 s of
  wall time.
- **Growth rows** (`DuplicationGrowth`): M on the three families of the
  repeated-computation audit at a few sizes. Reverting any of their point
  fixes turns the corpus ratchet or its row red.
- **Fuzz property** (`prop_Fuzz_DuplicationLinearInSize`, Slow): M stays
  within 6 copies per source node over `genAgreementProgram` draws.
- **Diagnostic**: `--duplicationCensus` prints the census of one program
  (worst bodies first, their most-copied subtrees). Start a new wall's
  investigation there rather than with a bisect.

### Compile-cost ledger: IR size and compile allocation per program

Correctness checks do not look at cost, and a wall-clock cap fires on load as
readily as on a regression. The compile-cost ledger (design
compile-cost-ledger, `test/TestCompileCost.hs`) records two deterministic
figures per corpus program, at the default config (`O2`) and at
`--materializationBudget 0` (`b0`):

- **`ir`**: the node count of the IR the compiler hands to the backends
  (`SPLL.IRUtil.irEnvNodeCount`, every variant body). It is backend-neutral;
  over the corpus it tracks the scalar Python module's size with a log-log
  correlation of 0.96-0.97 (slope 0.87, about 25 bytes per node). What it does
  not see: a codegen-side blowup that leaves the IR unchanged, and the size of
  a literal constant, which is one node however large its value (an enumerated
  domain emitted as a list literal).
- **`alloc`**: the bytes this Haskell thread allocates compiling the program
  up to that handover (GHC's per-thread allocation counter). It stands in for
  compile time and memory and, unlike wall time, does not move with machine
  load: two runs, one beside the main test binary, give identical `ir` and
  `alloc` within 0.5 MB.

`Corpus.CompileCost` (default tier, corpus binary) compiles every program,
`slow` ones included bar `slowForCompileCost`, at both configs under a 2 GB
allocation cap (`CompileCap.underCap`, a 20 s wall-clock backstop), and
compares against `test/compile-cost-ledger.txt`:

```
# ghc 9.6.7 x86_64-linux
# total O2=580K/34G b0=570K/35G
drawBoundSceneIntermediate O2=4.0K/140M b0=8.0K/1.2G
splitReadFieldChain O2=1.1K/39M b0=capped@2.0G
```

Two significant digits. A figure more than 2x from its line, and further than
the floor (400 nodes, 50 MB), fails **in either direction**; a `capped@` cell
that now finishes fails ("record its cost"), as does a compile that becomes
capped, refused or compiles where it was refused. A compile that throws or
hits the backstop fails outright. A program without a line fails ("new
program: add its line"), and a line naming no swept program fails. The
`total` line sums each figure over the programs and fails only on a rise over
1.25x (the `totals` test runs after every program). When the header's
toolchain differs from the build's, `alloc` is not compared (the label says
so) and `ir` still is; regenerate in a commit of its own.

The failure names the config and the figure that moved, says it is not load,
and prints the next commands and the replacement line. `b0` only means the
budget-0 engines; `alloc` without `ir` means compile work grew with the same
output.

- **Updating.** `NEST_UPDATE_COST_LEDGER=1 stack test
  haskell-dppl:test:haskell-dppl-test-corpus --ta '-p /CompileCost/'` rewrites
  only the lines that left their band, new and removed lines, and the totals,
  once, after the run, so the diff is the list of moves. A fall is recorded in
  the commit that causes it (the test fails otherwise). A rise is recorded only
  when intended, and the commit message names program, config, factor and
  cause. Under an automatic approval an unexplained rise is a regression.
- **Report.** After the run the corpus binary prints the ten most expensive
  programs per config, so a new 2 GB program is visible in its own commit.
- **Bisect.** `scripts/compile-cost/bisect.sh <program> <O2|b0> <ir|alloc>
  <threshold>` is a `git bisect run` script: it builds, measures one program
  with `scripts/compile-cost/Measure.hs` (the sweep's own measurement, within
  5 MB of it) and exits 0 at or below the threshold, 1 above it or capped,
  125 when the commit does not build or predates `irEnvNodeCount`.
- **Raw figures.** `NEST_COST_LEDGER_RAW=<file>` writes the unrounded figures
  of a run, for a determinism check or a correlation study.

- **Known-issues pins.** The same ledger file holds a `<pin>@<knob>=<n>
  pin=<ir>/<alloc>` line for the first (cheap) knob point of each `growth
  above` pin, and a `<pin> pin=...` line for each `code-size above` pin, under
  the pin's own flags (`hang` pins have none). The pin reuses the measurement
  it just made (IR nodes, bytes allocated by compile plus Python emission).
  Only a rise fails, over the same 2x band and floors, with a message naming
  the pin: a fall is the pin's own business ("may be fixed"). This is what
  catches a known wall getting worse while its pin stays green. A missing line
  fails and prints the line to add; pin lines are edited by hand (the
  `NEST_UPDATE_COST_LEDGER` rewrite keeps them as they are).

- **Query allocation (`eval-O2`, `eval-O0`).** Some walls compile fast to
  small IR that is exponential to *run* (`define`-bound sums enumerated
  jointly, a deterministic `draw` enumerated again over its domain). The
  compile figures do not move for them; the query's allocation does. So the
  interpreter sweeps (`End2End.Interpreter` at -O2, `End2End.Interpreter
  Unoptimized` at -O0, and their `(slow)` twins for `slow` programs) measure
  the bytes their thread allocates answering a program's p()/cdf()/writeLogits
  rows, with the program, the rows and the compile forced first, outside the
  window (`End2EndTesting.interpreterMeasured`). Argmax rows run after the
  window: they sample from a fresh seed. The figure sits on the program's
  line, `drawBoundSceneIntermediate O2=4.0K/140M b0=8.0K/1.2G eval-O2=12M eval-O0=140M`,
  and is compared in the main binary (`TestCompileCost.checkEvalFigure`) with
  the same 2x band in either direction, floor 5 MB. Every program with a
  ledger line has both.
  A figure on a program no interpreter sweep measures
  fails `the ledger's eval figures name only programs the interpreter sweeps
  measure`. The figures are deterministic: a second run beside a compile
  matched the first for 653 of 654 default-tier figures (95 of the programs
  neural), the other within 152 bytes. Update with `NEST_UPDATE_COST_LEDGER=1
  stack test haskell-dppl:test:haskell-dppl-test --ta '-p /Interpreter/'`
  (with `NEST_SLOW_TESTS=1` for the `slow` programs): it rewrites the eval
  figures that left their band or were missing, re-reading the file first so
  a concurrent `Corpus.CompileCost` rewrite survives (and that rewrite keeps
  the eval figures in turn, dropping them only on a toolchain change, after
  which this update writes them again). `NEST_EVAL_LEDGER_RAW=<file>` dumps
  the unrounded figures. Unlike the compile figures these are impact-keyed
  (below), so they cost nothing on a run that skips the check.

The sweep adds about 20 s of wall time to the corpus binary on 8 capabilities
(about 110 s of CPU, a quarter of it the cells that run into the cap) and no
peak memory (measured 1.04-1.09 GB with it, 1.08-1.28 GB without). It is not
impact-skipped (below).

### Python limits: every corpus module inside CPython's static limits

`End2End.PythonLimits` (slow tier, `NEST_SLOW_TESTS=1`: about 240 s of test time; `test/TestPythonLimits.hs`; docs-repo
task `python-nesting-limits-stress-test`). One test per corpus program, `slow`
ones included bar `slowForCompileCost`, on the -O2 and -O0 compiles End2End
already holds. Every scalar module is written out and compiled, not run, by
`python3` (`test/python_limits_probe.py`, one process per program), which
measures bracket nesting, indentation, nested loop blocks
(comprehensions included), the longest `elif` chain and the AST depth. A
program fails when its module does not compile, or passes the limit the
backends keep on the first three (each has a mechanism in `SPLL.PythonNesting`
that should have kept it inside; for brackets that is the backends' budget of
160, under CPython's 200 and its parser stack), or half of the parser-stack or compiler-recursion limit on
the last two (nothing guards those; they fail at a margin, before a module
stops loading). The last test, `corpus maxima against each limit` (run after the others),
prints how close the corpus runs to each limit, with the program that does. Batched
modules are not in it: the batched census routes any module at a limit to
`batched-vs-expected` instead (`docs/backends.md`, "The rest of CPython's
static limits").

The stress programs of `test/cases/python-limits/` (a 250-deep `if` or `&&`
chain, a 101-wide tuple, 22 chained enumerated draws) are for this check,
End2End and the duplication census, which compile each once. The sweeps that
run a program many times over leave that folder out
(`CorpusSweep.backendLimitStressor`): the rewrite sweeps (every family at
every site, so about a thousand compiles of a 250-site chain, held at once)
`Slow.BatchedPython (slow)` (the draw chain enumerates 2^22 worlds per row
in torch) and `Slow.Corpus (slow)` (each program's rows once per config, ten
interpreter runs of the draw chain at 200 to 400 s each). Each of those
programs alone drove one of the first two groups past 8 GB.

## Rewrite invariance

`test/Rewrites.hs` holds semantics-preserving source rewrites. Four come from
task `rewrite-invariance-net-draw-apply-helper-alias` (law-carrying-modality M0):
draw introduction (`C[e]` → `draw z = e in C[z]`, only where `C` evaluates `e`
once and unconditionally -- never out of an `if` arm or a function body),
linear inlining (its inverse, when the variable occurs once and not under a
function body), helper extraction (a subterm becomes a call of a new top-level
function over its free locals) and alias introduction (`draw y = x in
b[x := y]`). The task's "`draw x = e in b` ⇄ `(\x -> b) e`" is not one of them:
the two spellings parse to the same AST, which a unit test pins.

Five more families are milestone M3 of transformation-differential-testing
(task `transformation-differential-testing-m3-catalog-expansion`): if-flip
(`if c then a else b` → `if not c then b else a`), compare-flip (`a < b` →
`b > a`, and → `not ((b < a) || (b == a))` where both operands are local
variables or constants, since that spelling reads them twice; the language has
no `<=`), injf-identity (a subterm RInfer types `Float` or `Int` becomes
`e + 0`, `1 * e` or `0 - (0 - e)`, and a `+`/`*` call's operands swap; a
program that does not type gets only the swap), alpha-rename (a binder renamed
to a fresh name, and to the name of a binder of another declaration that its
body does not mention -- the validator refuses a name bound twice in one
declaration, so it is not a variant)
and tuple-law (`fst (a, b)` → `a` when `b` makes no call, and a first-order
operand `e` → `fst (e, 0.0)`). They enter log-only. `of`-clause toggling is not
a family: no `of`, `of _` and the written clause resolve to one annotation
before anything reads it, so `Slow.OfToggleCompilesIdentically` asserts the
stronger thing, that removing a written clause or writing out a missing one
(where the declaration round-trips) compiles to an identical `IREnv`.

`TestRewrites` applies every family at every site of every interpreter-routed,
non-neural corpus program outside `python-limits/` (one test per program; group
`RewriteInvarianceCorpus`, which lives in the opt-in `Slow` group) and to the
ten probe pairs (group `RewriteInvariance`, default suite) of
law-carrying-modality's evidence table, judging each pair with the
three-outcome oracle: both answer → probability and dim must agree (hard);
original answers, rewrite does not → logged, unless `refusalIsHard` has
promoted that family (each flips in the commit of the law-carrying milestone
that claims it); original does not, rewrite does → the rewrite is checked
against its own forward sampler. Known disagreements are listed in
`knownDivergences` with their tracking task and a `known-issues/` pin; an
entry that stops diverging fails, so the list cannot rot. The logged frontier
is visible with `TASTY_HIDE_SUCCESSES=false`. Since most of the corpus became
`slow` (below), the sweep sees 37 programs (about 150 test-s); with
`IgnoreSlow` it would see 419 (about 1220 test-s), which is where M3 found its
divergences (docs-repo task `rewrite-invariance-sweep-covers-only-non-slow-programs`).

Helper extraction names a helper's parameters after the caller's variables,
which is how it found `enumerateAppliedLambda`'s capture: the loop bound the
callee's parameter around the argument's own measure, so `h b` called under an
enumerated `draw b` measured `b == b` and lost the draw's weight (29 corpus
programs; `let-bindings/helperParamShadowsEnumeratedDraw`).

### Isolating a divergence: rewrite sequences and the stage diff

Milestone M4 (task `transformation-differential-testing-m4-isolation-automation`)
automates the two steps of the design's isolation loop.

**Rewrite sequences.** A `Rewrites.Step` names one rewrite: a family, the node
(its declaration and child-index path) and which of the family's rewrites at
that node. `applySteps` applies a list of them in turn, each to the program the
previous one produced. `Slow.RewriteSequences` is a QuickCheck property over
(base program, one to three steps of any families): the pool is the corpus
sweep's 37 programs plus the probe pairs' working spellings, the oracle is the
same three-outcome one, and a hard verdict is shrunk over the sequence
(`shrinkSteps`, the last step first), not the program. It runs four fixed
seeds of 200 cases each (about 60 test-s), so a run is reproducible and a new
failure is a finding. A step names its node by path, not by label, so dropping
an earlier step that changed the subterm's text leaves it applying. A sequence
whose steps hit a `knownDivergences` site, or whose families cover a
`knownSequenceDivergences` entry (divergences only a composition reaches), is
judged known. The output tabulates the transitions and, for each compiled →
refuses case, the stage where the stage diff places it, with a guess at the
`dispatch-on-law-certificates` refusal class (`frontierClass`).

**The stage diff** (`SPLL.StageDiff`; CLI `stagediff -j OTHER.ppl [-x SAMPLE]...`,
exit 1 on a divergence) compiles both programs with
`Prelude.compileStages`, which records the program or IR every `-d` stage
prints, and compares them in pipeline order. On the AST stages it aligns the
two trees from each declaration's root, descends through the single differing
child of each node, and compares the nodes it reaches: the rewritten
subterm's root and its ancestors denote the same value on both sides, and
alpha-equal subtrees are compared node by node. Those must agree on `rType`
(type variables aside), `pType` (except for function values) and, where both
have one, the value set (as a set). At the modality stage a node's known point
value must agree too. The engine a node's law names is not compared, since
changing it is a rewrite's purpose. The IR stages compare which `gen`/`prob`
variants each group built. Then come the answers at `-O0` (a difference there
is IR compilation's) and at the configured level (the optimizer's). A side
that refuses or raises at a stage stops there. Every hard mismatch of the
sweeps carries the full report, and a known one its first diverging stage. On
the property's 702 agreeing pairs at landing, 699 reported no divergence; the
three that did were real (a lost point law, an `-O0`-only run-time type error).

`Corpus.TopKOperandOrder` (Slow, task
`transformation-differential-testing-m1-config-differencing`) applies one more
rewrite, `Rewrites.commuteSites`: swap the operands of one call of a
commutative built-in (`plus`, `mult`, `and`, `or`, `max`, `eq` and the int
forms). Each swapped program gets its own topK compile and answers the
original's `p()` rows at threshold 0 (must agree with the original: hard) and
0.1 (a divergence is logged as `ORDER-DEPENDENT`). Programs known to diverge are
listed in `knownOperandOrderDependent` with their tracking task, and an entry
that stops diverging fails. At landing, 393 sites over 247 programs agreed at
both thresholds; only the constructed pin `topk-pruning/topKOperandOrder`
diverges (see `semiring-presult-internals.md`, "topK Branch Pruning").

### Integration: config pairs on rewritten variants, and the metrics

`Slow.RewriteIntegration` (the umbrella pass of design
`transformation-differential-testing`) takes every variant of the corpus
sweep whose default compile agrees with the original, and checks four more
things on it:

- under `-O0`, `topK 0` and branch counting it still answers its rows as its
  default compile does. A refusal under a config is hard too;
- its forward sampler matches its densities (`samplingCheck`), so agreeing
  variants are in the sampling-vs-PDF pool as well;
- the `PType` of `main` equals the original's, by strict equality;
- its branch count at each row against the original's. This one is only
  logged: a branch count measures the path a compile takes, and a rewrite
  changes the path. At landing 92 of 1405 crossed variants differed.

A variant known to diverge under a config is listed in
`knownConfigDivergences` with its tracking task. An entry that stops
diverging fails. There is no `known-issues/` pin for these, because a
`broken` pin runs at the default `-O2` only. Cost is about 220 s wall on 4
cores, most of it `gaussianTrajectory4`'s 235 variants.

## Slow and Aspirational tests

Three tiers, each opt-in by environment variable:

| tier | how to run | expected | run it |
|---|---|---|---|
| default | `stack test` | **green** | after every step; the gate |
| `Slow` | `NEST_SLOW_TESTS=1 stack test` | **green** | before a merge or a push |
| `Aspirational` | `NEST_ASPIRATIONAL_TESTS=1 stack test` | red/flaky, by definition | when working on what it pins |

(`SuperSlow`, `NEST_SUPERSLOW_TESTS=1`, is the sampling-vs-PDF fuzz tier; see
`docs/fuzz-testing.md`.)

**`Slow` is expected green.** A red `Slow` run is a regression like a red
default run, unless it is a `Fuzz` property hitting a new seed-dependent
failure (see below). It holds tests that are expensive and unlikely to catch
regressions outside the code they pin: a `.tst` file's `slow` header (honoured
by `known-issues/` pins too), a `TestInternals.hs` case placed in
`slowInternalsTests`, the corpus-wide rewrite-invariance sweep, and the `Fuzz`
properties not listed as aspirational. The depth-4 plan-enumeration stress
programs (`planHelperOnFoldResult*`, `planFoldDisjunction*`, ~10 s per compile)
and `planEnumRecJointState` are `slow`; their correctness is pinned at small
depth by the default suite's polynomial-growth tests.

The `Corpus` binary's sweeps have a `Slow` twin over the `slow` programs
(`Slow.Corpus (slow).*`, built by `corpusGroup` with `slowVariant`; every sweep,
none left out). It adds about 1 minute of wall time to a `Slow` run.

Most of the corpus is `slow` too: 527 programs whose every HPC tick the
default tier also executes were demoted (docs-repo task
`demote-tick-redundant-corpus-programs-to-slow`, from the report of
"Coverage-informed tiering" below). About 100 of 630 corpus programs stay
default.
A demoted program still runs every `End2End` sweep in `End2End (slow)`: its
interpreter rows, and its Julia and Python row checks wherever its census
leaves what the fuzzers certify (the same routing as the default tree, decided
per test rather than while the tree is built). The text-backend sweeps there
leave out `slowForCompileCost` (below): the Python check of one of those took
up to ten minutes and 3 GB. The
`Corpus` binary's sweeps have their `Slow` twin (above), and
`Slow.BackendAgreementCoverage` reads the `slow` programs too.

**Population checks live in `Slow`.** A check that asserts a floor on how
much of the corpus it saw, or names programs that must be in it, needs the
whole corpus, so it is a `Slow` sweep with `IgnoreSlow`: the three
`ObservationMask (slow)` variant sweeps (at least 30 programs with variants,
300 masked queries, 30 slot marginals), `Julia free names are escaped` (more
than 100 Julia-routed programs), `PlanEngineMatchesDense (slow)` (every
`planEngineCorpus` name present, and the differential on the `slow`
programs), and `BatchedPython (slow)`'s `batched-eligible` (the `slow`
programs' half of universal batched admission), `declared-dense-eligible` and
`dense-matches-expected` (every `dense`-declaring program is `slow`). The
default suite does not run them. They leave out the 13 programs that are
`slow` for their own compile cost (`CorpusSweep.slowForCompileCost`; a name
there that is no `slow` program fails the tree build), which cost minutes
each in these sweeps. Each entry is a claim (`slowForCompileCostClaims`: an
action and an allocation it exceeds), and `End2End.CostClaims` runs it under
that allocation as a cap, as a `hang` pin runs; once the action finishes under
the cap the check fails, naming the list to remove the program from and the
ledger line it then needs. `End2EndTesting.unoptimizedRecompileExempt` (the
-O0 sweep's exemptions, empty today) is checked the same way
(`unoptimizedRecompileClaims`). The claims check is also the only coverage of
the programs that have no ledger line.

**`Aspirational` holds what we want to guarantee but cannot yet**: tests that
fail or flake at HEAD. Today that is three `Fuzz` properties
(`TestFuzz.aspirationalFuzzNames`, each entry with the evidence that put it
there). Measured 2026-10-01 over three seeds, `TypedCompileNeverCrashes` and
`ProbNeverGenerateBacked` failed every time. `SharedDrawConfigInvariants`
(topK at 0 and 0.1, branch counting) replaced three per-invariant properties
that, re-measured 2026-10-07 over six seeds, timed out in a topK compile in
four runs.
Rules:

- Moving a test **into** `Aspirational` is how a known-red test stops making
  `Slow` red. It is not a way to make a change look green. A test your change
  broke is a regression; it does not go here.
- Moving a test **out** is part of fixing what it finds: a fix that makes an
  aspirational property pass moves it back into `Slow` in the same commit.
- A `Fuzz` property is seed-dependent, so a `Slow` property can still fail on
  a seed nobody has tried. Treat that as a new finding: reproduce it with its
  `--quickcheck-replay` seed and file it. Move the property to
  `Aspirational` only once it is shown to fail repeatably.
- An `aspirationalFuzzNames` entry naming no property fails the tree build, so
  the list cannot rot past a rename.

Each `Fuzz` property carries a whole-property wall-clock deadline (120s,
`NEST_FUZZ_SCALE`-scalable) on top of its per-case one, so a property that
would otherwise multiply a high discard rate by a 5s-per-draw hang drains its
remaining draws as discards and reports "Gave up" instead of having to be
abandoned. A one-line note on stderr names any property that hit it. See
`docs/fuzz-testing.md`, "Two budgets".

## Impact analysis: skipping unchanged checks

The expensive corpus sweeps execute a program only when what the check
consumes has changed since it last passed (`test/ImpactManifest.hs`; docs-repo
task `emitted-code-test-impact-analysis`). Each check hashes its inputs into a
key, and the manifest records the key of each (check, program) slot's last
pass. A check whose key matches is skipped. It still appears in the tree and
passes with the QuickCheck label `skipped: unchanged since <commit>`. After
the run, one line per sweep says how many were skipped and how many executed:

```
Impact analysis -- End2End.Interpreter: 499 unchanged, 0 run; ...; End2End.Python: 450 unchanged, 4 run
```

**Covered sweeps and their keys.** Every key also contains the check's
version constant (`End2EndTesting.*CheckVersion`) and the harness
fingerprint, which is the source of `End2EndTesting.hs`, `CorpusSweep.hs`,
`CompileStore.hs`, `ImpactManifest.hs`, `TestCaseParser.hs` and `TestTolerances.hs`. Any edit to those files reruns
everything. A sweep defined in another module adds that module's source to
its own key (`sourcesFingerprint`), so editing it reruns that sweep only.

| sweep | key, besides version and harness |
|---|---|
| `End2End.Python` (only a program the fuzzers do not certify; see M2 below) | the exact script `testPython` runs (the emitted module, the mocks, and the row checks with the tolerance spliced in), `pythonLib.py`, and `python3`'s path and version |
| `End2End.Julia` (per program, inside each shard; as `End2End.Python`, only an uncertified program) | the program's module and row checks as `juliaBatchTestCode` renders them under a fixed module name, `juliaLib.jl`, `julia --version`, and the flags. An all-unchanged shard starts no julia |
| `End2End.Interpreter`, `Interpreter Unoptimized` | `show` of the compiled `IREnv` (at -O2 or -O0), the parsed program's networks, writeLogits registry and ADTs, the rows, the values `testInterpreter` derives from them, the tolerances, and the interpreter fingerprint; for a program with a ledger line, also its `eval-O2`/`eval-O0` figure in `test/compile-cost-ledger.txt`, the ledger's and the build's GHC, and `TestCompileCost.hs` (the query allocation is a function of the rest, so a skipped check's figure is unchanged, and editing the figure reruns the check) |
| `End2End.Normalization` | the `IREnv`, the same program fields, the seeded draws (`normalizationDraws`), the tolerance, and the interpreter fingerprint |
| `End2End.Python Unoptimized`, `End2End.Julia Unoptimized` | as `End2End.Python` and `End2End.Julia`, on the -O0 compile |
| `End2End.Python WriteLogits` | the exact script `testPythonWriteLogits` runs (the emitted module, the mocks, the row checks), `pythonLib.py`, and `python3`'s path and version |
| `End2End.Julia WriteLogits` (per program, inside the batch) | the program's module and row checks as `juliaWriteLogitsBody` renders them alone, `juliaLib.jl` and `julia --version` |
| `SelectPassNoOp`, `PlanEngineMatchesDense`, `BudgetZeroMatchesDefault`, `PlanEngineLogSpaceMatchesLinear`, `NeuralLogSpaceMatchesLinear` | the digest of `show` of both compiles the differential compares (scalar and select-passed; budget 0 and dense; budget 0 and default; linear and log space at budget 0 or at the default budget), a refusal included, the program fields, the rows, the tolerance, and the interpreter fingerprint (`differentialKey`). The digests come from the binary's `CompileRegistry` (`test/CompileStore.hs`), which keeps one per (configuration, program) for the run, so a pair two sweeps share (budget 0 and default appear in three each) is compiled once for its keys |
| `BatchedPython.<differential>` (per program, inside each of the four torch batches, and `BatchedLogSpace`'s `batched-log-space-vs-expected`, keyed as `BatchedPython.batched-log-space-vs-expected`) | the program's name, batched source, query groups and network mocks as the driver renders them, and the torch fingerprint: `pythonLibBatched.py`, and the torch python's path, Python version and torch version. An all-unchanged differential starts no python |
| `KnownIssues` (`broken` and `wrong-result` pins) | the `expect-failure` header, the backends checked, the `IREnv` with the program fields and rows, the interpreter fingerprint, and on Python each row's exact script and the Python runtime; `TestKnownIssues.hs` joins the harness |
| `Corpus.LogSpaceMatchesLinear` (one test per program) | the program's log-space `IREnv`, its fields, its p() rows and the tolerance, and the interpreter fingerprint; `TestCorpus.hs` joins the harness |
| `Corpus.SamplingMatchesPDF`, `Corpus.SamplesInSupport` (one test per program) | the program's default `IREnv`, its fields, the rows (or parameter lists) it samples and the sampling tolerance, and the interpreter fingerprint; `TestCorpus.hs` joins the harness |
| `Slow.RewriteInvarianceCorpus` | the rows, and for the original and every variant (family and site) its program fields and its compile, a refusal's message included, and the interpreter fingerprint; `TestRewrites.hs` and `Rewrites.hs` join the harness. A variant whose compile timed out, or whose shown environment crashed or timed out, leaves the program unkeyed |

The **interpreter fingerprint** (M1 of the task) is the source of every
`src/` module that `IRInterpreter` or `MockNN` (which builds the neural oracle
the interpreter is handed) transitively imports (read off the import lines at
run time), plus `SPLL/Prelude.hs` (the `run*C` entry points),
`stack.yaml` and the GHC version. The compiler proper (`IRCompiler`, the
optimizer, the parser, the typing passes, codegen) is outside it. A compiler
change reaches an interpreter check through the emitted `IREnv`, which is in
the key already, so a commit that leaves a program's IR unchanged reruns
nothing for it.

**M2: the runtimes leave the corpus.** The interpreter is the corpus's only
oracle, so a change to `pythonLib.py`, `juliaLib.jl` or the `python3`/`julia`
in use reruns no corpus program. It is checked by the agreement fuzzers
(`prop_Fuzz_BackendsAgree`, `prop_Fuzz_IRBackendsAgree`) and the runtime-level
tests (`PythonPrelude`, `SamplingPrimitives`). That holds for a program only
when the fuzzers put every construct it emits through both backends. So
`buildEnd2EndTree` takes each default-tier program's census
(`SPLL.TestKit.Census.programCensus`): the `irConstructs` of every body, generate
included, of the compiles the text backends run (-O2 and -O0, already shared
with the sweeps), the sampling primitives included (the IR fuzz generator
compares generate bodies since its M4). The census is not taken per compiler
config: certification is a statement about the backends alone, and a construct
is certified if the IR generator reaches it whichever config emitted it. A
Slow guard (`BackendCoverage.generatorGuardConfigs`, `irGeneratorDeferred`,
empty) holds that the generator reaches everything the corpus compiles to
under log space, budget 0, branch counts and topK too. A program
with a construct outside `certifiedConstructs` keeps its `End2End.Python` and
`End2End.Julia` checks (and the WriteLogits ones), keyed with the runtime as in
the table above. `certifiedConstructs` is a static list of what the IR fuzz
generator's fixed-seed sample reaches, held exact by `Slow.IRGeneratorCoverage`.
`End2End.Python` routes on `pythonProgramCensus`, which adds `Python:deep line`
(never certified) when a compile's scalar module reaches CPython's per-line
limits: a spilled line (`_sN = `), a hoisted block (`def _hN(`), or a line
still too deep to import. That depends on scale (a domain's width, a chain's
depth), which no construct names and the fuzzers' small programs never reach.
Julia has no spill and routes on `programCensus` alone.
Certification is per construct, and a bug can live in a combination of
certified constructs. `ConstructCombinations` measures combinations:
parent/child edges (`IRIf.cond > Op:OpEq`), scoping contexts (a let anywhere
inside a map's iterable) and a few bug shapes, over the corpus's emitted IR
and the two fuzzers' samples. It is an opt-in probe, not a check:
`NEST_COMBINATION_PROBE=<dir> stack test haskell-dppl:test:haskell-dppl-test --ta '-p /Probe/'`
writes per-source counts (`scalar.tsv`, `batched.tsv`) and per-program
features there (`NEST_COMBINATION_PROBE_ALL=1` takes the `slow` programs too).
Findings: docs-repo investigation
`ir-fuzz-certification-covers-real-construct-combinations`.

Two checks stay on the text backends regardless:

- `End2End.Python Unoptimized` and `End2End.Julia Unoptimized`, the -O0
  codegen smoke. The class they guard, a placeholder of the wrong type reaching
  a backend, is a typing fact a construct census cannot see.
- The batched groups other than `batched-vs-expected` (next paragraph).

**Batched reference compliance** (docs-repo task
`batched-backend-reference-compliance`). The same argument, for the batched
backend: `BatchedPython.batched-vs-expected` runs an eligible program's rows on
the batched backend only when its batched census
(`SPLL.TestKit.Census.batchedProgramCensus`: the probability and integrate bodies
of its `batched = True` compile, after the select pass) leaves
`batchedCertifiedConstructs`, what the two batched fuzz arms compare (the
typed fuzzer's and the IR generator's, `docs/fuzz-testing.md`). That list is
held exact by `Slow.BackendAgreementCoverage`. The check stays keyed with the
torch fingerprint, and a stderr line says how many programs it certified and
which constructs keep the rest (today `AcTheta` and `AcSubtree`, the theta
trees, `Batched:structure split`, `Batched:partial-arm split`, `Batched:structural select`, `Batched:deep line spill` and `Batched:one-hot gather`). `Batched:structure split` (like `Batched:partial-arm split`, `usesPartialSplit`) is not an IR
construct: the census adds it when the batched backend splits a body at a
structure select (`usesStructureSplit`, `docs/batched-mode-pytorch-tensorizer.md`),
runtime code the fuzz arms' construct count cannot see. It is never in the
certified list, so a program that splits always runs its rows. Nor is
`Batched:structural select`, which the census adds when the batched backend
demotes a select over a structural condition back to a Python `if`
(`usesSelectDemotion`): the IR still says `IRSelect`, which the arms certify as
an eager `torch.where`, and a select over `sample == []` emitted eagerly read
the head of an empty tail (task
`batched-draw-bound-list-element-reads-empty-tail`). Neither is
`Batched:deep line spill`, which the census adds when the emitted module spilled
a line past CPython's 200-bracket limit (`SPLL.PythonNesting`): how deep a line
gets depends on the program's scale (a 250-value domain, two dozen nested
ifs), which no construct names and the fuzz arms' small programs never reach,
so without it a module that did not even import was certified (task
`batched-enum-comprehension-exceeds-parser-nesting`). Nor is
`Batched:one-hot gather`, added when `SPLL.IRGatherPass` turned a one-hot
sum over a contiguous domain into one guarded `nn_gather`
(`usesOneHotGather`), a rewrite the fuzz arms' programs never trigger (task
`batched-mask-variant-neural-read-nests-v-deep`). The scalar Python
routing has no such label yet. The rest of the batched groups run regardless: the batched
eligibility assertion, `gradients-nan-free` and
`generate-density-matches-expected` (no arm compares gradients or batched
generate), and the dense and topK checks in `BatchedPython (slow)`. `dense`
keeps its row checks by decision: it is a corpus claim about the program, not
backend testing.

**IR fixtures** (docs-repo task `ir-self-contained-test-suite-s5-corpus-ir-fixtures`).
`nest-ir/test/fixtures/` holds corpus programs' handover IR, exported with
their interpreter answers (`scripts/export-ir-fixtures.sh`; one fixture per
program for the programs a greedy cover over construct-pair features picks,
plus the acceptance programs, the known-issues pins that declare `python`, and
the `PythonPrelude` programs). `nest-ir-test`'s `Fixtures` group runs every
fixture on Python, Julia and the batched backend against those answers, a
replayed generate or writeLogits query against the interpreter on the IR the
backend got. A fixture may list expected failures per backend and query,
naming the ticket; the sweep fails when one starts to agree. Its manifest is
`nest-ir/.stack-work/nest-ir-fixture-manifest`. A (backend, fixture) slot is
skipped, without parsing the fixture, when its quick key (the fixture file's
digest, the sources of `nest-ir/src`, the testkit modules the sweep runs on,
and the toolchain: the executable's version and the runtime files) matches;
otherwise the emitted module joins the key, and a slot whose module is
unchanged is still not run. Fixtures are checked in and may go stale: a
fixture the IR no longer parses or checks fails, and a re-export
(`NEST_EXPORT_IR_FIXTURES_REWRITE=1`) replaces it.

A census says nothing about effects or sharing either; for generate bodies
that is `prop_Fuzz_BackendsAgree`'s generate arm and the replayed generate
cases of `prop_Fuzz_IRBackendsAgree` (`docs/fuzz-testing.md`).

**What is never skipped.** The compile always runs: the key is computed from
its output. A compile that fails, or crashes while the key is rendered, has
no key, so the check executes and reports the failure. A failing check is not
recorded. A failing Julia shard records none of its programs, because the
failure cannot be attributed to one of them.

**The manifest** is `.stack-work/nest-impact-manifest`, one per checkout and
so one per worktree. The corpus binary keeps its own,
`.stack-work/nest-impact-manifest-corpus`, since the two processes may run at
once and each writes its manifest back whole. It is never committed. It maps each slot to its last
passing key, so it does not grow without bound, and a `-p` run leaves the
other slots alone. A missing or unreadable manifest means a full run.
`NEST_FULL_TESTS=1` ignores the manifest, executes every check, and records
each pass. Neither the pre-merge `Slow` run nor the timings need it (see
below); use it when a change touches the manifest keys or the harness that
computes them, since a wrong key is exactly what a cached run cannot see.

**Adding a check, or changing one.** Wrap the property in `cachedProperty`
(or `cachedBatch` for a shared process, or `cachedAction` for an HUnit
assertion) and give it a key that covers
*everything the check reads*. A value the check consumes but the key leaves
out lets a pass survive a change that should have invalidated it. When a
check's logic changes, bump its version constant; the harness hash only
backstops a forgotten bump.

**Not covered, deliberately.** Checks whose verdict is the compile itself have
nothing to skip: the `KnownIssues` crash, diagnostic, refused, no-code,
code-size, hang and growth pins, `BatchedPython`'s eligibility properties,
`Julia free names are escaped`, and the compile-cost ledger
(`Corpus.CompileCost`). The ledger also means impact analysis cannot hide a
cost regression: a check it skips has unchanged IR, and the ledger compiles
regardless (the ledger's query-allocation figures ride on the interpreter
checks' keys instead: unchanged IR, rows and interpreter mean an unchanged
figure). Their key could only be the compiler's
source, which every compiler commit changes. The other `Corpus` properties
are one property over the whole pool, so they have no per-program slot until
each is split per program, as `Corpus.LogSpaceMatchesLinear` and the sampler
checks were. The `Slow`
batched topK differentials are not covered either.

## Test suite time

Commit messages no longer report the suite's wall time (user decision,
2026-10-09): with impact analysis on, a timed run measures how much the change
touched, not the suite. How to track the suite's growth instead is open.

The default suite runs in about a minute on 4 cores (main ~50 s, corpus
~17 s). What keeps it there, so a regression is recognisable: the test
binaries run with `-A64m -n4m` (`package.yaml`; the default nursery cost
~15 s of parallel GC); the Julia End2End batch is split into 4 parallel
shards run under `julia --compile=min` (one LLVM-compiled batch was a 60 s
single test); and the batched-eligibility compiles run in parallel while the
tree is built (`parMapIO`). They are deliberately not deferred into the tests
that read them: shared lazy results forced by many tasty threads at once is
the shape that deadlocked the fuzz tier (docs-repo task
`fuzz-tier-blackhole-deadlock-at-property-start`). Don't introduce
`unsafeInterleaveIO`/`unsafePerformIO` values that several tests force. When
the suite slows down, read the per-sweep cost table ("Corpus sweeps"
above), time it per group
(`--ta '-p "$2==\"End2End\""'`) and look for a single test on the
critical path before cutting coverage.

### Coverage-informed tiering

Before demoting a test to `Slow` for its cost, ask what the default suite
would lose. `scripts/coverage-tiering/coverage_tiering.py` answers that
offline (docs-repo task `coverage-informed-test-tiering`). It builds an HPC
build into `.stack-work-coverage`, partitions the default tier into units
(one per corpus program across every corpus sweep, one per non-corpus test
group two levels deep, one per `Corpus` property), runs the instrumented
binary once per unit with its own `HPCTIXFILE`, and runs a greedy weighted
set cover over the units' tick sets with their summed test times as cost.
Units outside the cover execute nothing the cover does not, so they are
demotion candidates. It writes `report.csv` and `report.md` under
`.stack-work-coverage/tiering/`. A human decides the moves.

```bash
scripts/coverage-tiering/coverage_tiering.py all -j 4   # build, timings, units, run, analyze
scripts/coverage-tiering/coverage_tiering.py analyze    # redo the report from existing runs
scripts/coverage-tiering/coverage_tiering.py estimate   # main binary's wall time without the candidates
```

The `timings` step runs the uninstrumented suite with `NEST_FULL_TESTS=1`, so
run it on an idle machine. The `run` step is resumable and takes about an
hour on 4 cores: each unit process spends ~15 s building the tree before it
runs anything. `haskell-dppl-exe` subprocesses are covered through a shim on
`PATH`. Python subprocesses run under `pytrace.py`, which records the lines of
`pythonLib.py`/`pythonLibBatched.py` they execute. Julia is not covered, so
units holding Julia checks are always kept. The report states the other
caveats. Tick coverage is not value coverage, and coverage moves with the
code, so re-run it when the suite has grown materially. Nor does it see
population assertions: a check with a floor on the corpus it reads goes red
when its programs are demoted, though no tick is lost ("Population checks
live in `Slow`" above).

## Test suite memory

A test run that is killed for low memory (an OOM kill, `SIGKILL`/`-9`, or a
memory-pressure reaper) with no assertion failure is a fault of the suite.
`scripts/test-memory/test_memory.py` finds what drives it (docs-repo
investigation `slow-tier-run-killed-for-low-memory`). It runs the already
built test binary (`stack build --test --no-run-tests` first) in a transient
systemd unit under a hard cap (`MemoryMax`, no swap), so a runaway is killed
alone rather than taking the machine and other work with it, and reads the
unit's memory peak (the binary *and* its python/julia/nest children) and
GHC's own `+RTS -t` figures (maximum residency, heap in use, allocation).

```bash
# one capped process per group (Tests.<group>; Slow split one level deeper)
NEST_SLOW_TESTS=1 NEST_FULL_TESTS=1 scripts/test-memory/test_memory.py --cap 6G groups
# which test inside a group: -j1, memory sampled and charged to the running test
NEST_SLOW_TESTS=1 NEST_FULL_TESTS=1 scripts/test-memory/test_memory.py --cap 7G trace -p '/RewriteInvarianceCorpus/'
# the whole selection at its normal -j: what was running when memory peaked
NEST_SLOW_TESTS=1 NEST_FULL_TESTS=1 scripts/test-memory/test_memory.py --cap 7G timeline --window 60
```

`groups` prints the units by peak with their outcome (`ok`, `failed`,
`oom-kill`) and writes `.stack-work/test-memory/groups.csv`; `--split`,
`--depth`, `--only` and `-p` choose the units, `--suite
haskell-dppl-test-corpus` the corpus binary. `trace` builds the tree once,
runs the selection at `-j1`, samples the cgroup's anonymous memory and
charges each sample to the test tasty is running (it prints a test's name
when the test starts). It lists the tests by the rise they caused, and names
the test running when the unit was OOM-killed (`KILLED`). Set
`NEST_FULL_TESTS=1`, or impact analysis skips most of the work being
measured. All modes pass `NEST_*`/`TASTY_*` through, and `groups` runs one
unit at a time by default so the figures are not shared.

`timeline` runs the selection in one capped unit at tasty's usual
parallelism and sets `NEST_TEST_TIMELINE=<file>`, under which either binary
logs every test's start and end (`CorpusSweep.timelineWholeRun`; off, the
tree is unchanged). Tasty's console output is in tree order, so under `-j` it
cannot say which tests ran together; the timeline can. It prints the memory
curve with the groups running in each window and the tests running at each
peak; `--from DIR` re-renders a saved run. Options for every mode:
`--rts='...'` adds RTS flags (say `-hT -i15` for a heap census by closure
type, written to the binary's name `.hp` in the package root), and
`--binary PATH` runs a copy of the binary, so a rebuild during a long
measurement does not swap it.

For *what* holds memory without a profiling build, build a copy with info
table provenance (`stack build --work-dir .stack-work-hi --test --no-run-tests
--ghc-options="-finfo-table-map -fdistinct-constructor-tables"`) and run it
with `--rts='-hi -l-agu -i5'`: the eventlog maps each band of the heap
profile to the source location that allocated it, and `traceMarkerIO` lines
between steps of the tree build show which builder adds what. A band without
a location (ghc-prim's cons cell, typically) was allocated inside a library:
a `String` built by `readFile`, `show`, `lines` or the like.

**The bound.** A full `NEST_SLOW_TESTS=1 NEST_FULL_TESTS=1` run of the
main binary peaks at 4.1 GB (cgroup, children included; 1.6 GB maximum
residency, 3.5 GB GHC heap, 2533 s) and of the corpus binary at 1.4 GB
(527 s), measured on 4 capabilities on 2026-12-12 (docs-repo investigation
`slow-tier-memory-slimming`; the main binary was 8.09 GB on 2026-11-02 and
was OOM-killed under 6.5 GB on 2026-12-12 before the slimming). More
capabilities run more tests at once and each takes a 64 MB nursery, so the
peak grows with `-N`. Run the slow tier under `MemoryMax=7G` with no swap; a
run that is OOM-killed under that cap is a regression of the suite, to be
found with the tool above.

What it found the first time, and the rules that follow:

- **A runaway compile is a memory problem before it is a time problem.** A
  compile that does not terminate can retain a third of what it allocates:
  one rewrite variant in `Slow.RewriteInvarianceCorpus` reached 7 GB inside
  its 20 s timeout and killed the binary. A timeout alone does not bound
  memory. Every compile and query a sweep runs on a program it did not
  choose (a rewrite, a generated program) runs under a per-thread allocation
  cap as well (`enableAllocationLimit`): `TestRewrites.timedTry` (3 GB per
  compile, query run or key rendering, `stepCap`) and the known-issues
  harness (`cap:`, "The cap" above) do. Size the cap from what the
  concurrent actions may retain together, not from the largest legitimate
  action: allocation is only a proxy for retention, and the rewrite sweep
  runs up to one action per capability in each of tasty's parallel tests.
  A cap that bites a legitimate action shows up as a logged refusal
  ("allocation cap"); the comment on `stepCap` lists the known ones.
- **Don't hold a rendering for a hash.** A key over `show` of an `IREnv`
  hashes each rendering as it is made (`hashKey [show env]`), rather than
  collecting the strings and hashing them together: a `String` costs about
  40 bytes a character, and a program with 140 variants held all of them.
- **A program's size multiplies in a sweep that runs it many times.** The
  rewrite sweeps compile every variant of a program before judging any
  (`compileSweep`), so their memory grows with the number of rewrite sites.
  A program whose point is its size (a 250-deep chain) goes in
  `test/cases/python-limits/`, which those sweeps skip (above, "Python
  limits").
- **Tasty keeps the tree.** What a `TestTree` closure captures stays live
  until the run ends (the reason `Corpus` is its own binary, above). Build
  per-program data inside the test's action, not when the tree is built.
  A compile several sweeps share comes from a `CompileStore`
  (`test/CompileStore.hs`): fetched in the test's IO and held by weak
  pointer, so tests running at once share it and the tree keeps none. A map
  of compiles closed over by the tree kept every compile any test forced
  until exit.
- **Force what a long-lived value closes over.** A field or a partially
  applied function that is still a thunk keeps alive everything it refers
  to. `collapsedEnumCtors` over an emitted batched module held that module as
  a `String` from every `BatchGroup` built with it, for every eligible program
  and topK variant: about 330 MB of the slow tree's floor. Force the small
  result (and the function value) where it is built.
- **The interpreter's values are strict where they accumulate.** `VFloat`'s
  field is strict: lazily, a 22-draw chain's enumeration built a 2^22-node
  thunk tree of `Double` arithmetic (1 GB in one test, 3.4 GB in the
  corpus binary's slow twin).
- **The test binaries run with `-F1.5`** (`package.yaml`): GHC's heap
  otherwise runs near three times the live data (copying collection of the
  old generation). Measured against `-F1.2`, `-c`, `-M`, smaller `-A` and
  the non-moving collector in docs-repo investigation
  `slow-tier-memory-slimming`.

## Benchmarks

`benchmarks/` holds compiler-performance stress programs
(`stressPlanEnum.ppl`, `stressContinuous.ppl`). They pin no values and
aren't part of the test suite — run and time them via the CLI:

```bash
stack run -- -i benchmarks/stressContinuous.ppl compile -l python -o /tmp/b.py   # time this
```

Always warm up once before timing: the first invocation after a source
change includes stack's rebuild-and-register, which dwarfs the compile
itself. For the test suite, `TASTY_HIDE_SUCCESSES=false` gives per-test
timings and `--ta '-t 60'` bounds each test.

`benchmarks/batched_vs_scalar.py` instead times the *emitted code*: a
scalar per-point loop against one batched call for the same `ReadNN`
program (needs a torch-enabled Python, same lookup as `BatchedPython`).

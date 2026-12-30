# Test suite reference

Structure of the test suite, the `.tst` format, the known-issues corpus, rewrite invariance and the test tiers. Procedures (what to run when) are in CLAUDE.md.

## Test Structure

The suite runs under tasty (`tasty-quickcheck` for properties, `tasty-hunit`
for unit tests). It is split across **two cabal test-suites**, each its own
executable/OS process: `haskell-dppl-test` (`test/Spec.hs`, everything below
except Corpus) and `haskell-dppl-test-corpus` (`test-corpus/SpecCorpus.hs`,
just the `Corpus` group, module `TestCorpus`). `stack test` builds and runs
both automatically, plus a third, `nest-ir:test:nest-ir-test`
(`nest-ir/test`, the IR package's own suite; see "The two suites" below).
`--ta` patterns only reach whichever one you invoke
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

### The two suites

The suite is split at the handover from the frontend to the IR (design
`ir-self-contained-test-suite`). Each side tests its own obligation:

- **The compiler's** (`haskell-dppl-test`, `haskell-dppl-test-corpus`): what
  the compiler emits passes the IR checker (the `IRTypeCheck` and `IRContract`
  groups), and the interpreter answers every `.tst` row correctly. The suite
  also holds the claims about what the compiler does with a program:
  admission, refusals, batched and dense eligibility, the census pins. The
  interpreter is the only oracle of a `.tst` row, and the default tier runs no
  backend but the interpreter (below).
- **The IR's** (`nest-ir-test`, which imports nothing from the frontend): on
  every IR that passes the checker, each backend (scalar Python, Julia,
  batched torch) answers what the interpreter answers. Its groups: `IRTypeCheck`
  (constructs, builtins, rejections, environments, from hand-written IR),
  `PResult layout`, `Serialization` (the IR text format, `SPLL.IR.Serialize`),
  `TestKit` (the pure half of the harness: answer parsing, tolerances),
  `runtime names` (the runtimes against `SPLL.ReservedNames`),
  `SamplingPrimitives`, `IR fuzz generator` and `IRGeneratorCensus`,
  `Fixtures` (the checked-in corpus IR, "IR fixtures" under "Impact analysis")
  and `PythonPrelude` (the runtimes' value, gradient and dtype probes, whose
  programs are fixtures). Under `NEST_SLOW_TESTS=1`, `Slow.Fuzz` holds
  `prop_Fuzz_IRBackendsAgree`, the IR fuzz generator's agreement property
  (`docs/fuzz-testing.md`). It runs threaded (`-N -A64m -n4m`) like the others.

**Triage rule.** A wrong answer found end to end belongs to exactly one side.
If the interpreter gives the wrong answer on the compiler's IR, the bug is in
the compiler. If a backend disagrees with the interpreter on checked IR, the
bug is on the IR side, and the IR suite was missing a case: the fix comes with
a fixture or a unit test there. If the IR fails the checker, either the
compiler is wrong or the contract is missing a rule.

Where the frontend suite does run a backend, it is a bridge to the IR suite,
not a second oracle: the **live agreement sweep** (`LiveAgreement`, below)
builds each corpus program's fixture in memory and hands it to the test kit,
and `Slow.Backends` holds the codegen and runtime unit tests that still sit in
frontend groups.

The backend agreement harness is two public sublibraries of the IR package:
`nest-ir:testkit` (`nest-ir/testkit/`), which every test binary depends on, and
below it `nest-ir:runner` (`nest-ir/runner/`), which has no test framework among
its dependencies and is also under `sanity-check`; `testkit` re-exports it. They
import nothing from the frontend and know nothing of SPLL programs. In `runner`:
`SPLL.TestKit.Answer` (the drivers' output protocol, `parseAnswerLine`, the
`_ser` serializers, `probAgrees` and `probTolerance`), `SPLL.TestKit.Runner`
(`runModuleBatch`: one Python or Julia process per batch, each case's module in
its own namespace; the shared torch worker; `findTorchPython`/`noTorch`,
`findJulia`/`noJulia`/`withJulia`, `juliaTestFlags`, `qualifyConstructors`), `SPLL.TestKit.PythonSession`
(one module in a process of its own, asked over a pipe),
`SPLL.TestKit.PythonLimits` (CPython's static limits) and `SPLL.TestKit.RuntimeFiles`
(the Python files, built into the binary). In `testkit`:
`SPLL.TestKit.Census` (the construct inventory `irConstructs`, the certified
construct lists and the program censuses), `SPLL.TestKit.Fixtures` (the
fixture sweep and `runFixtures`, which the frontend's live sweep also calls) and
`SPLL.TestKit.IRFuzz` (the IR fuzz generator and its agreement property's
pieces), `SPLL.TestKit.FuzzBudget` (`NEST_FUZZ_SCALE`, the per-case and
per-property budgets, shared by `TestFuzz` and `nest-ir-test`). What is about SPLL programs (the typed agreement property's
`AgreementCase`, its `Query` and drivers, the support check of a generate
sample) stays in `test/BackendAgreement.hs`. The runtimes (`pythonLib.py`,
`pythonLibBatched.py`, `juliaLib.jl`), the numerics probes
(`prelude_numerics_probe.py`, `julia_ad_probe.jl`) and the fixtures live in
`nest-ir/`; `SPLL.TestKit.Runner.runtimeDir` finds the runtimes for every suite
(the current directory when it holds them, else its `nest-ir/` subdirectory).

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
- `test/TestPattern.hs` — `case` and patterns: each `case` against its guarded
  spelling, random arms against a reference matcher, and the refusals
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
- `test/End2EndTesting.hs` — `.ppl`/`.tst` integration against the
  interpreter (at -O2 and -O0, and the neural normalization check), the
  interpreter differentials (select pass, plan engine, budget 0, log space),
  and the batched eligibility checks and torch differentials (see
  `batched-mode-pytorch-tensorizer.md`)
- `test/LiveAgreement.hs` / `ExportIRFixtures.hs` — the live agreement sweep
  and the fixture exporter (see "Live agreement sweep" and "IR fixtures")
- `test/BackendTier.hs` — moves the default groups' backend-running unit tests
  into `Slow.Backends`, by path (see "Slow and Aspirational tests")
- `test/TestRewrites.hs` (over `src/SPLL/Rewrites.hs`) — the rewrite-invariance net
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
- `test/BackendAgreement.hs` / `BackendCoverage.hs` — the drivers behind
  `prop_Fuzz_BackendsAgree`, and the corpus-minus-fuzz construct exception
  lists, for that property and for the IR fuzz generator (see
  `fuzz-testing.md`, "Backend agreement" and "IR-level backend agreement")
- `nest-ir/testkit/SPLL/TestKit/IRFuzz.hs` — the IR fuzz generator behind `prop_Fuzz_IRBackendsAgree`
  (property in `test/TestFuzz.hs`, Slow), with its filed refusal and
  disagreement families; its `IR fuzz generator` unit group runs in
  `nest-ir-test` (see `fuzz-testing.md`, "IR-level backend agreement")
- `test/GenerateCensus.hs` — `Slow.GenerateCensus`: every non-sampling
  construct of a corpus generate body also occurs in a corpus inference body
  (exact list `generateOnlyConstructs`), the generate half of the
  corpus-minus-fuzz argument
- `src/SPLL/SanityCheck/Admission.hs` — the ModalityInfer ↔ IRCompiler admission
  contract (see `modality-and-admission.md`, "The admission contract"), driven by the `Slow` property
  `prop_Fuzz_AdmissionTotality` and by `sanity-check`
- `test/TestCaseParser.hs` / `ArbitrarySPLL.hs` / `TestTolerances.hs` — the
  `.tst` parser, QuickCheck generators, shared numeric tolerances
- `test/CorpusSweep.hs` — the registry every whole-corpus check is built
  through (see "Corpus sweeps" below)
- `nest-ir/test/` — the IR suite's modules, one per group named above
  (`TestIRTypeCheck`, `TestPResult`, `TestSerialize`, `TestTestKit`,
  `TestRuntimeNames`, `TestGeneratorCensus`, `TestFixtures`,
  `TestPythonPrelude`, `TestSamplingPrimitives`, `TestIRBackendsAgree`)
- `nest-ir/test/TestSamplingPrimitives.hs` — `SamplingPrimitives`: the scalar Python
  and Julia sampling primitives checked one at a time (see "Sampling
  primitives" below)

### Sampling primitives

A generate body reaches its runtime only through `rand` (`IRSample
IRUniform`), `randn` (`IRSample IRNormal`) and `categorical_index`
(`BCategoricalIndex`). Each backend has a check of each:

| primitive | interpreter | scalar Python | Julia | batched Python |
|---|---|---|---|---|
| `rand` | `Corpus.SamplingMatchesPDF` | `SamplingPrimitives.Python` | `SamplingPrimitives.Julia` (`Base.rand`) | `Slow.BatchedPython (slow).generate-density-matches-expected` |
| `randn` | same | same | same (`Base.randn`) | same |
| `categorical_index` | exact CDF-boundary tests (`Internals.categorical index`) | `SamplingPrimitives.Python`: list, `InferenceList` and the `cumsum` path (numpy array) | `SamplingPrimitives.Julia`: `Array` and `InferenceList` | one-hot (`wide neural domain`, `Slow.Backends`) plus the generate density check |

`SamplingPrimitives` runs one subprocess per backend (`python3` and `julia`).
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

### `sanity-check`: checking a program without expected values

```bash
stack run -- -i a.ppl sanity-check            # 10 to 20 s for a small program
stack run -- -i a.ppl -I sanity-check -t 60 -p '(0, 7), 2.0' --mayFail
```

It checks any program (`SPLL.SanityCheck`). The program's own samples are the query points.
`sanity-check --help` has the options:

- `-t SECONDS` (10): how long check 1 draws. Compiling and the other checks come on top
  ("Time limits" below). More time means more evidence, not more memory.
- `-p PARAMS`: `main`'s parameters, separated by commas and written as for `probability`; a
  `Float` needs its decimal point, and a `Symbol` is a mock network in one of three forms
  (`MockNN`): `(0, SEED)`, a random one; `(1, (VALUE, SEED))`, one that favours `VALUE`;
  `(2, [P, ...])`, one with exactly these outputs, as many as the network has. A parameter of
  function type cannot be given. Without `-p` the command picks a value of each type, and the report names them
  (`main at:`). The checks speak only for the parameters that `main` was at.
- `--mayFail`: the program may raise (a read past the end of a theta tree, all that is left in
  source), and that is no failure.
- `--seed N` (0): of the draws and of the picked parameters.
- The options for all commands go before `sanity-check`. `-I` leaves the cumulative variant
  out. Many programs whose answer, or a helper's, is an ADT or a tuple need it to pass check
  10 ("Known over-promises" below);
  `-k` and `-c` add the checks of those features.

| exit code | |
|---|---|
| 0 | no check failed. The headline names warnings, and checks that gave no verdict on this program |
| 1 | a check failed (`FAILED`), and nothing else |
| 2 | none failed, but one ran out of time, had no value to judge at (parameters that `main` raises at, or that do not fit it), or found no Python to run (`INCOMPLETE`; "What a run can say" below) |
| 3 | nothing was checked: the options or the program could not be read, or the command itself failed. There is no report |

A program that parses and does not compile fails check 1, as does one without a sampler or a density.

Two results to expect of programs that read a scene of many objects from a network:

- `INCOMPLETE`, out of time in check 2 or 9: a query of the `-O0` compile grows
  exponentially with the objects. A larger `-t` gives each check more time.
- `no evidence` from check 1 where the answer is itself a scene: discrete values are
  compared by exact hits, and each scene is too rare to be hit twice. The other checks
  still judge its densities. A count or another summary of the scene gives check 1 something
  to count.

A picked theta tree is made as wide as the largest `theta _ @ i` and `subtree _ @ i` in the
program and as deep as fits: at most 32 levels, and 10000 parameters and subtrees
(`thetaTree`). The mock of a network with a shaped input is normalised here (`validLogits`),
since its projection of the input need not be a distribution. The compile is the exact,
linear, scalar one at the given `-O`.

| check | fails when | its judgement, and who shares it |
|---|---|---|
| 1 | samples and density disagree: P(match) below 1%, or no sampler or no density | `SanityCheck.SampleDensity` |
| 2 | `-O0` (under `-O 0`: `-O2`) answers differently, `p` and `cdf` | `Invariants.sameAnswer`: `Corpus.UnoptimizedMatchesOptimized` |
| 3 (Python), 3 (`--batched`) | the emitted module does not load, crashes, raises where the interpreter answers, or answers differently, `p` and `cdf`; its `generate` raises, or draws what its own `p` excludes; the compile or the code generator crashes | `Backends.backendAgrees`, on `SPLL.TestKit.PythonSession`; the suite's agreement sweeps share `Answer.answersAgreeBy` and the runtimes |
| 4 | a compile, or a code generator, runs into its cap | `CompileCap`: the performance pins, the cost ledger |
| 5 | a sample has no finite, positive density, or a cumulative query there crashes, raises or gives no probability | `Invariants.supportProblem` (`logSupportProblem`): `Corpus.SamplesInSupport`; `cumulativeProblem` |
| 6 | the sampler raises (`--mayFail` allows the program's own raise) or crashes | `Invariants.raisedProblem`: `Corpus.SamplesInSupport` |
| 7 | P(ANY) is not 1 | `Invariants.anyIsOne`: `Corpus.MarginalAnyIsOne`, `TestFuzz` |
| 8 | a discrete program's probabilities don't sum to 1 | `Invariants.massProblem`: `End2End.Normalization` |
| 9 | log space answers differently | `Invariants.logMatchesLinear`: `Corpus.LogSpaceMatchesLinear` |
| 10 | the compiler crashes, an admitted query type is refused, crashes or is missing, or a function raises with no made-up argument to blame | `SanityCheck.Admission`: `prop_Fuzz_AdmissionTotality` |
| 11 | the IR contract is broken before or after the optimizer, in any compile made | `SanityCheck.Contract`: `IRContract` |
| 12 | an emitted module does not compile in `python3`, or passes a limit that the backends keep (`Kept`) | `SPLL.TestKit.PythonLimits`: `End2End.PythonLimits` |
| `-k` | topK at threshold 0 differs, or at the cutoff raises a probability | `Invariants.sameAnswer`, `neverInflates`: `Corpus.TopK*`, `TestFuzz` |
| `-c` | branch counting changes an answer | `Invariants.countingChangesNothing`: `Corpus.ProbWithBranchCounting`, `TestFuzz` |
| an `Enumerated` signature | a per-value query disagrees with its point queries | `Invariants.perValueProblems`: `TestPerValue` |

The numbers are those of docs-repo task `sanity-check-command`. The compiles for check 3 are
in checks 4 and 11 as well.

#### Running the emitted Python

Checks 3 and 12 take the program as the user's flags compile it (`-O`, `-k`, `-c`,
`--logSpace`, `--memoRecursion`, ...), for scalar Python and for `--batched`, whether or not
the flag is given. Each module is measured (check 12), then loaded once in a process of its
own and asked at the program's own draws, at P(ANY), and for a per-value `main` for the vector
too (`SPLL.TestKit.PythonSession`, `nest-ir/python_session.py`).

- **What an answer is held to.** The interpreter's on the *scalar* compile with the same flags,
  also for `--batched`, so that a fault of the batched passes shows. Dimension, impossibility
  flag, branch count and per-value domain agree exactly, the probability within
  `configTolerance`; under `--logSpace` the logs are compared, so an answer that linear space
  cannot hold is judged too. Under topK, rounding decides for a branch that is just at the
  cutoff: an answer that the interpreter gives at a cutoff 1e-9 (relatively) lower or higher
  is no violation, and no evidence.
- **Its own draws** (`drawnAt`). As many as the queries, from `generate`, seeded by `--seed`.
  The random numbers are the module's, so there is nothing of the interpreter's to compare a
  draw with. It is held to the module's own `p`, with topK's cutoff at 0: a density of 0,
  infinity or NaN is a violation, unless linear space cannot hold the true one, which the
  interpreter's log-space compile tells (`linearLoses`, as in check 5). So a program whose
  density is 0 at its own draws fails here as well as in check 5. This sees a value that the
  program cannot give, not one that comes too often: always drawing 1 from a coin passes.
- **Its own raises.** A raise of the kind that the program itself can make (a read past a
  theta tree) is excused if the interpreter's sampler raised in this
  run, whatever the two raises are, or at picked arguments. Otherwise the module
  is blamed, once chance does not explain it: with `m` draws by the module, `n` by the
  interpreter, and each draw as likely to raise, `k` raises are all the module's with
  probability `C(m, k) / C(m + n, k)`, and they count from below 0.001 (`raiseProblem`).
  Fewer may be a rare raise that the interpreter did not meet, and are reported
  without a verdict on them. `n` counts check 1's draws and the longest reading of the
  stream that all other checks draw from (`Seen`), not the few of check 10.
  A batch that raises is drawn again one at a time. These are new draws, so they
  don't clear it as they would a query: if none raises, the batch is one raise in its draws,
  and the message says so if there are no others ("only in batches").
  Known limit: under `--mayFail`, one raise by the interpreter excuses a module that always
  raises, and one that raises only in batches.
- **Networks** are answered by the command: a module's call comes back over the pipe, so it
  reads the very function the interpreter does. A `--batched` module gets its `Symbol`
  arguments as a column with one handle for each value, also inside tuples, lists, `Either`s
  and records. One inside anything else, or in `main`'s result, has no batched form: `refused`.
- **Batches** are of 2 values at first and up to 16, as long as they are quick. If one raises,
  each of its values is asked alone, to name the one that does; if none does, that is a
  violation too. (Draws: "Its own raises".)
- **Which Python.** Scalar modules run on `python3`, without torch. `--batched` ones run on the
  first of `NEST_TORCH_PYTHON`, `~/.local/share/nest/torchvenv/bin/python` and `python3` that
  can import torch. Without one the check is `no tool`: exit 2, with the reason in the
  headline. (The suite's rule, that a missing torch fails, is its own.)
- **From any directory.** The runtimes and scripts are built into the executable
  (`SPLL.TestKit.RuntimeFiles`) and written to a temporary directory with the module.
  Without a usable one (`TMPDIR`) the outcome is `no tool`.
- **Cleaning up.** The process and the directories go when the check ends, however it ends:
  SIGINT, SIGTERM (which `timeout` sends) and SIGHUP included (`app/EndingSignals.hs`). After a
  SIGKILL nothing can: the directory stays, and a busy process kills itself after the time
  that it could have needed at most, about 3 minutes.
- **Limits.** Importing the runtime, loading the module and measuring it may take 60 s each
  (`loadSeconds`), the queries and draws what other checks have, but at least 10 s
  (`moduleSeconds`). The process may hold as much private memory as the
  command's own heap (3 GB). It is killed when
  the check ends, and kills itself should the command be gone. Values go over the pipe a batch
  at a time, and neither side keeps them.
- **The recursion limit** is 20000, as in every harness of the suite. Python's default is 1000:
  a program that recurses deeper needs `sys.setrecursionlimit` where it is used.

#### Warnings

Two things are reported and never fail the command, whatever comes of them (`srAdvice`; they
are no `Result`, so `statusOf` cannot see them). The headline names a warning.

- **rewrites**: programs that mean the same (`SPLL.Rewrites`, all families and the `of` clause
  in turn) should answer alike, within `configTolerance`, at 5 of the program's draws. A
  different answer or a crash warns, one in making the program included; a refusal is counted. All of them together get the
  time of one check, so a large program has only the first few compared.
- **duplication**: the most copies of one subtree in the `-O0` IR ("Duplication census"), with
  the IR's size before and after the optimizer and that of the modules. More than 64 copies
  warn (`manyCopies`; the corpus has none between 48 and 105).

#### What a run can say

Every check ends in one outcome, and the headline and the exit code follow from the
outcomes alone (`statusOf`). Checks 2, 3, 5, 9, topK and branch counting have two, one for
densities (point probabilities included) and one for cumulative values, so neither hides
behind the other. Check 3 has a third, for the module's own draws.

| outcome | in the report | the run |
|---|---|---|
| held | `ok`, and on what evidence | |
| violated | `FAILED` | `FAILED`, exit 1, whatever the others say |
| out of time | `out of time` | `INCOMPLETE`, exit 2, unless a check fails |
| no value to judge at | `no value` | the same |
| no Python, none with torch, or no temporary directory | `no tool` | the same |
| does not apply | `n/a` | |
| refused | `refused` | exit 0; the headline names it (`ok; no verdict: check 9 (cumulative)`) |
| no evidence | `no evidence` | the same |

What leads to each, by check. "Raises" is the program's own raise: a read past the end
of a theta tree (`Admission.ownRaise`; it also knows the partial reads that only the compiler
can make). "Picked" means that the command made
up `main`'s arguments, without `-p`.

| check | violated | does not apply | refused | no evidence | out of time | no value |
|---|---|---|---|---|---|---|
| 1 | P(match) < 1%; no compile, sampler or density; out of memory | | | no test point could be judged; no round of draws finished, but some have a density (the headline says to raise `-t`) | no draw has a density; one draw or density took over half the time | no argument can be picked; the ones from `-p` do not fit `main`'s types (`givenArguments`); raises at a picked one |
| 2, 9, `-k`, `-c` (each part) | an answer differs, or only one compile answers; the other compile crashes or is refused | no cumulative variant | neither compile answers, or a raise that may be | every answer too small to compare, or infinite | nothing judged in the time; one answer took over half of it; the other compile ran into its cap (check 4 fails too) | as check 1 |
| 3, each backend, `p` and `cdf` | an answer differs; only the interpreter answers, or only the module (under `--mayFail` too); the module does not load; its process ends; the compile or the code generator crashes | no cumulative variant | the compile or the code generator refuses the program; neither side answers | as check 2 | loading takes over 60 s; the compile ran into its cap (check 4 fails too); else as check 2 | as check 1; also when the interpreter crashes at a picked argument, or only the module raises there |
| 3, each backend, its draws | `generate` crashes, or raises, too often for chance, where the interpreter's never does, `--mayFail` or not; the module's own `p` at a draw raises, or is 0, infinity or NaN and linear space could hold it | | `--batched` cannot draw values of different shapes; the program raises as well (checks 5 and 6 judge that) | linear space cannot hold the density at any draw | as above | `generate` raises at a picked argument |
| 4 | a compile or a code generator runs into its cap | | | | | |
| 12 | a module does not compile in `python3`, or passes a kept limit | | both backends refuse the program | | measuring took over 60 s | there is no compile |
| 5, densities | a draw has none, and linear space could hold it | | no log-space compile to judge a 0 by | | as check 2 | as check 1; under `--mayFail`, no draw has a density |
| 5, cumulative | no probability, a crash, a raise | no cumulative variant | every query refused | | as check 2 | as check 1 |
| 6 | raises, or crashes | | | | no draw finished; one took over half the time | raises at a picked argument; under `--mayFail`, every draw raises |
| 7 | not 1 (under `--mayFail`: above 1), or no answer | `--pruneAnyChecks` | raises under `--mayFail` | | no answer in time | as check 1 |
| 8 | the sum is above 1, or below it once nothing new turns up (not under `--mayFail`) | a density; over 1000 values | no probability at a draw (check 5 judges that) | the draws may not have found every value, in the time or in 20000 draws | no value was judged in the time | as check 1 |
| 10 | the compiler crashes; an admitted query is missing, refused statically or crashes; a raise in a helper without parameters, or in `main` without picked arguments (not under `--mayFail`) | | | | an evaluation of `main`, or of a helper without parameters, is cut short | `main` raises at a picked argument |
| 11 | an environment does not type-check | | nothing was compiled | | | |
| per-value | a vector disagrees with the point queries | | the function is refused; a helper raises at made-up arguments | every element too small to compare | as check 2 | as check 1 |

Checks 3 and 12 alone can end in `no tool`. A module past a limit that is only a margin (a long
`elif` chain, a deep AST) still loads, so check 12 holds and mentions it; the corpus guard
fails there.

- **Time.** One rule (`outOfTime`): a part of a check has no verdict if its time ended
  before it had judged anything, or if a single query or draw had by then run for more than
  half of it. The second half of the rule is for a density that never ends at a few values:
  thousands of draws are judged before one is met, and nothing else in the run shows it.
  Few judged draws are no reason: the report gives their number. Two checks need many
  answers before they can say anything, 1 and 8. Cut short with some, they have no
  evidence, and a density too slow for them still counts in the other checks.
- **What was still running** when the time ended is reported, with for how long, if that was
  over a tenth of the check's time (`stillRunning`). A query that hangs late shows nowhere
  else, since it changes the outcome only from half the time on.
- **Weak evidence** in check 1, or answers too small to compare, leave the exit code at 0.
- **Whose raise** (`Raising`). At arguments the user gave, or without any, a raise is a
  violation. `--mayFail` allows it, in the sampler and in the queries, and it is counted in
  the report. At picked arguments it is neither: the headline names them and says to pass
  others with `-p`. It hides no wrong answer at another value. A read past the end of a theta
  tree is such a raise: the picked tree is too small for a program that recurses into
  subtrees, or that needs more than its 10000 values, as one with a very large index and a
  subtree does. A `--batched` module may read past it on its own, since it evaluates arms that
  are not taken. A helper's arguments are made
  up too, and `-p` does not set them; the report names them. A helper without parameters has
  none to blame, and its raise fails check 10
  (`Admission.ownRaises`). Any other exception is a crash, and always a violation.
- **Tolerance** (`configTolerance`). Two compiles may differ by 1e-6 relatively.
  Probabilities and cumulative values (dim 0) also by 1e-14 absolutely, for the rounding of
  `1 - p`. Densities get no such floor: in many dimensions they are tiny. An agreement
  counts as evidence only where that floor is at most 1% of the answer, so from 1e-12 for a
  probability (`tooSmall`); a disagreement counts at any size.
- **What linear space cannot hold.** A linear density of 0, infinity or NaN at a draw is
  looked up in the log-space compile (check 5, the first 200 of them). It passes only if the
  log density itself is out of a `Double`'s range (`linearLoses`). A product that leaves
  the range on its way to a density within it fails: the linear query answers wrongly, and
  `--logSpace` does not. So does a 0 where the density is above the range (the overflow is
  infinity), or an infinity where it is below. The message says which it is (`linearFault`).
- **Adding a check.** A `Check` constructor with its name (`describeCheck`, and `checkNumber`
  or `featureName`), and a `Result` for each part. One that asks at the program's draws goes through
  `overSamples` (`overBatches` for several draws at once), which bounds its time and
  memory and words the outcome. The headline and the exit code need no change; `TestSanityCheck` covers the new constructor in "the table
  of outcomes" once `featureConfig` or the default run makes it.
- **Caps.** Every compile may allocate 64 GB, take 300 s and hold 3 GB
  (`defaultSanityOpts`); the suite's default is 8 GB and 80 s. The memory held is read
  from the RTS statistics, which the CLI switches on (`-T`); without them, as in the
  corpus binary, only the first two apply.
- **Time limits.** `-t` is check 1's. Every other check that asks queries stops after a fifth of
  it (at least 1 s, check 3 at least 10 s) or 1000 samples, check 8 after 20000 draws or
  1000 distinct values.
  Check 10 gives each evaluation a 25th of it (at least 1 s).
- **Known over-promises fail check 10** (the compiler admits a cumulative variant and then
  refuses to build it, for an ADT, or for a tuple whose fields share a draw, as in
  `draw x = Normal in (x, x + Normal)`): they are bugs, `docs/modality-and-admission.md`. `-I` leaves the
  cumulative variant out, and with it the finding.
- **Memory does not grow with the time.** Draws are counted and dropped. Checks keep
  counts and the first failure, check 5 up to 200 generators (`maxOutOfRange`), check 8 the
  distinct values, check 1 at most 200 test
  points (`maxPoints`) and the 10000 draws a round that size its boxes (`maxEarlier`).
  `TestCLI` runs a million draws in a 16 MB heap. At most three compiles are held at a time:
  the exact one, the scalar one with the user's flags, and the batched one; and the log-space
  one, if a module's own draw had a density of 0.

Check 1's statistics are `SPLL.SanityCheck.SampleDensity` (its haddock has the model).
In rounds of growing size, each test point's box is sized from earlier draws, and
the share of fresh draws in it is compared with the mean density over it. The
points' Bayes factors combine into P(match), which starts at 50% and moves with the
evidence.

- **P(match) is a score, not a certificate.** A program with few distinct values
  cannot rise above about 67%: all its test points amount to one independent
  point. Errors around 2% or below are not seen.
- **Not checked by it:** manifolds (`(x, x + x)` has two floats and a 1-dim density;
  the report gives the share of such draws). A `main` with an `Enumerated` signature is
  judged through its `main__point` (`programSubject`).
- **Narrow mass costs evidence, and P(match) does not show it.** Where a density mixes
  scales, the uniform points in a box can miss most of its mass. The densities at the
  draws in the box show that, and the box's variance grows (`massVariance`). The variance
  is what prevents a false alarm: it brings such a point's Bayes factor close to 1.
  Above `maxMassVariance` the point is left out, which only decides whether an
  uninformative point counts in `J` and `J_eff`.
- **P(match) speaks for the judged points only.** The points left out are those where an
  error in a narrow part would show, so P(match) can read high on a density that is wrong
  there: with a tenth of the mass at sd 1e-4 in 4-D and the density giving it half, a
  run of 6400 draws judges about half of its points and reports a match, and 12800 draws
  find the mismatch. The report says how many points were left out and counts them by
  reason (`leftOut`); read P(match) with that beside it. More draws shrink the boxes and
  bring such points back.

## Corpus sweeps

A check that iterates over the programs of `test/cases/` is a **sweep**, and
every sweep is built through `CorpusSweep.corpusSweep` (one tasty node per
program) or `corpusSweepAll` (one node built from the whole selected slice: a
batch, a few aggregate properties, a single test looping over it), from a
`SweepSpec`:

```haskell
SweepSpec { sweepName = path ++ ".Interpreter", sweepTier = tier, sweepSlow = slowH
          , sweepSelect = interpreterRouted
          , sweepNote = "every .tst row against the interpreter, at -O2" }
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
  policy), `OnlySlow` (the `End2End (slow)` twin) or `IgnoreSlow` (static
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

**The interpreter is the oracle.** A `.tst` names no backends: every row is
checked on the interpreter, and only there. Whether Python, Julia and the
batched backend answer what the interpreter answers on the compiler's IR is the
IR suite's question and the live agreement sweep's ("Live agreement sweep"
below), not a re-run of the rows. The `backends:` header is retired: a line
starting with it is a parse error that says so (`pRetiredBackendsHeader`), in a
known-issues pin too. A pin of a bug that lives in a backend is an IR fixture
with an expected failure there ("IR fixtures").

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
kernel is too slow to run out of the Slow group's topK differentials, also
with a ticket per row. `batched` is not a header, and a standalone `batched`
line does not parse.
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
  non-integral or negative dim is a parse error. The test kit's answer
  protocol (`SPLL.TestKit.Answer`) reads a backend's dim as an integer too:
  both languages hold `0 == 0.0`, so a value check alone would pass a float
  dim (task `presult-dim-as-int`).

- **`p(x) is impossible`** / **`cdf(x) is impossible`** — the dedicated
  shape for a genuinely impossible query point (wrong `Either` arm,
  off-support sample, unmatched indicator, ...). `prob` is asserted `0`,
  `imposs` `True` and `dim` `0`, all unconditionally. The row states no dim
  because an impossible result always reports 0
  (`semiring-presult-internals.md`, "Dimension Counting"). This is the *only* way to spell a
  zero-probability, impossible point — `TestCaseParser.pTupleExpectation`
  refuses a `(0.0, dim, True)` tuple outright (a hard parse-time error naming
  the file and line), so there is one way to state such a point. Task `tst-dim-unasserted-at-zero-probability`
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
the interpreter. A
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
`TestKnownIssues.hs` runs each row on the interpreter and asserts the
compiled program does **not yet** match it, within the ordinary
`probTolerance`; a runtime crash, a refused compile, a missing variant, or a
merely different number are all "still broken" and pass, while an exact match
fails loudly ("may be fixed now"). A pin checks the interpreter only: a bug
that lives in a backend, with the interpreter right on the compiler's IR, is
an IR fixture with an expected failure (`nest-ir/test/fixtures/`, "IR
fixtures"), since the IR suite is where a backend disagreement is triaged.
This trades away the free "which exact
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
externals; `SPLL.SanityCheck.Contract`, shared with `sanity-check`) on two environments of the same compile: the IR before the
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
allocation cap (`SPLL.CompileCap.underCap`, a 20 s wall-clock backstop), and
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
`python3` (`SPLL.TestKit.PythonLimits`, `nest-ir/python_limits_probe.py`, one process per program), which
measures bracket nesting, indentation, nested loop blocks
(comprehensions included), the longest `elif` chain and the AST depth. A
program fails when its module does not compile, or passes the limit the
backends keep on the first three (each has a mechanism in `SPLL.PythonNesting`
that should have kept it inside; for brackets that is the backends' budget of
160, under CPython's 200 and its parser stack), or half of the parser-stack or compiler-recursion limit on
the last two (nothing guards those; they fail at a margin, before a module
stops loading). The last test, `corpus maxima against each limit` (run after the others),
prints how close the corpus runs to each limit, with the program that does. Batched
modules are not in it: they run on the batched backend in the live agreement
sweep, whose Slow tier takes every program (`docs/backends.md`, "The rest of
CPython's static limits").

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

`src/SPLL/Rewrites.hs` holds semantics-preserving source rewrites. Four come from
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
failure is a finding. What a seed reaches moves with every corpus change, so a
new `knownSequenceDivergences` entry comes with a `fixedSequences` case: a
program and its steps spelled out (family and site label), in the same group,
which fails once the divergence is gone. Older entries without a case have no
staleness check (task `rewrite-sequence-divergences-need-deterministic-checks`).
A step names its node by path, not by label, so dropping
an earlier step that changed the subterm's text leaves it applying. A sequence
whose steps hit a `knownDivergences` site, or whose families cover a
`knownSequenceDivergences` entry, counting repeats (divergences only a composition reaches), is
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
  variants are in the sampling-vs-PDF pool as well. The check is
  deterministic: each query point draws from a seed hashed from the program,
  the point and its parameters. It is a sequential test per point: pass within
  `samplingTolerance` (0.1), fail outside it only when the miss is also more
  than 6 standard errors, else double the draws (2000 up to 512000, where 6
  standard errors fit inside the tolerance, so a miss there fails). The
  false-positive rate is at most 2e-8 per point, about 2e-4 per run of the
  sweep's ~10900 points;
- the `PType` of `main` equals the original's, by strict equality;
- its branch count at each row against the original's. This one is only
  logged: a branch count measures the path a compile takes, and a rewrite
  changes the path. At landing 92 of 1405 crossed variants differed.

A variant known to diverge under a config is listed in
`knownConfigDivergences` with its tracking task. An entry that stops
diverging fails. There is no `known-issues/` pin for these, because a
`broken` pin runs at the default `-O2` only. Cost is about 1700 s wall on 4
cores (2026-12-30): four compiles of each variant, so a program with a hundred sites
and a large compile takes a minute alone.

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
interpreter rows, at -O2 and -O0, and the neural normalization check. The
`Corpus` binary's sweeps have their `Slow` twin (above), and
`Slow.BackendAgreementCoverage` reads the `slow` programs too.

**The default tier runs no backend but the interpreter** (design
`ir-self-contained-test-suite`, S6), bar the CLI tests (`TestCLI`, including the
`MemoRecursion` ones, which run Python through the binary) and the live
agreement sweep's default slice. What used to run Python, Julia or torch in
the default tier is in `Slow`:

- `Slow.LiveAgreement`, every program on every backend ("Live agreement
  sweep");
- `Slow.Python MemoRecursion`: the corpus under `--memoRecursion` against the
  emitted Python (programs the memo changes);
- `Slow.BatchedLogSpace` (a few programs under `--batched --logSpace`), and,
  in `Slow.BatchedPython (slow)`, `gradients-nan-free` and
  `generate-density-matches-expected` over the non-`slow` batched programs
  (no agreement test compares batched gradients or batched generate);
- `Slow.Backends`: codegen and runtime unit tests that sat inside frontend
  groups (spill and indentation hoist, topK cutoff at call time, result dim,
  normal upper tail, wide neural domain, Python limits unit cases, batched
  bucketing, branch-count backends, the typed agreement property's harness
  checks, ...). `test/BackendTier.hs` takes them out of the default tree **by
  path** (`backendTestPaths`): a group keeps its interpreter half in the
  default tier, and a path that names no test fails the tree build, so the
  list cannot outlive a rename. To find what still runs a backend, run the
  default tier with failing `python3`/`julia` executables and
  `NEST_TORCH_PYTHON` first on the `PATH`: every failure is a test that ran one.
  These belong in the IR suite as fixtures or unit tests (ticket
  `port-slow-backends-unit-tests-to-nest-ir`).

**Population checks live in `Slow`.** A check that asserts a floor on how
much of the corpus it saw, or names programs that must be in it, needs the
whole corpus, so it is a `Slow` sweep with `IgnoreSlow`: the three
`ObservationMask (slow)` variant sweeps (at least 30 programs with variants,
300 masked queries, 30 slot marginals), `Julia free names are escaped` (more
than 100 programs), `PlanEngineMatchesDense (slow)` (every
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
Impact analysis -- End2End.Interpreter: 499 unchanged, 0 run; ...; LiveAgreement: 320 unchanged, 4 run
```

**Covered sweeps and their keys.** Every key also contains the check's
version constant (`End2EndTesting.*CheckVersion`) and the harness
fingerprint, which is the source of `End2EndTesting.hs`, `CorpusSweep.hs`,
`CompileStore.hs`, `ImpactManifest.hs`, `TestCaseParser.hs` and `TestTolerances.hs`. Any edit to those files reruns
everything. A sweep defined in another module adds that module's source to
its own key (`sourcesFingerprint`), so editing it reruns that sweep only.

| sweep | key, besides version and harness |
|---|---|
| `End2End.Interpreter`, `Interpreter Unoptimized` | `show` of the compiled `IREnv` (at -O2 or -O0), the parsed program's networks, writeLogits registry and ADTs, the rows, the values `testInterpreter` derives from them, the tolerances, and the interpreter fingerprint; for a program with a ledger line, also its `eval-O2`/`eval-O0` figure in `test/compile-cost-ledger.txt`, the ledger's and the build's GHC, and `TestCompileCost.hs` (the query allocation is a function of the rest, so a skipped check's figure is unchanged, and editing the figure reruns the check) |
| `End2End.Normalization` | the `IREnv`, the same program fields, the seeded draws (`normalizationDraws`), the tolerance, and the interpreter fingerprint |
| `SelectPassNoOp`, `PlanEngineMatchesDense`, `BudgetZeroMatchesDefault`, `PlanEngineLogSpaceMatchesLinear`, `NeuralLogSpaceMatchesLinear` | the digest of `show` of both compiles the differential compares (scalar and select-passed; budget 0 and dense; budget 0 and default; linear and log space at budget 0 or at the default budget), a refusal included, the program fields, the rows, the tolerance, and the interpreter fingerprint (`differentialKey`). The digests come from the binary's `CompileRegistry` (`test/CompileStore.hs`), which keeps one per (configuration, program) for the run, so a pair two sweeps share (budget 0 and default appear in three each) is compiled once for its keys |
| `LiveAgreement` (default slice; per program, inside each shard) | the compile digests of the program under the scalar and the batched configuration (the handover IR the fixtures are built from), its runtime fields and rows, the source of `test/LiveAgreement.hs` and `test/ExportIRFixtures.hs`, and which backends have a toolchain. Nothing of the IR package: a change under `nest-ir/` does not rerun it ("Live agreement sweep") |
| `Slow.LiveAgreement` (per program, inside each shard) | the same, without the presence line, plus the interpreter fingerprint and the test kit's (its harness, the IR package's source, the toolchains' versions) |
| `BatchedPython.<differential>` (per program, inside each torch batch, and `BatchedLogSpace`'s `batched-log-space-vs-expected`, keyed as `BatchedPython.batched-log-space-vs-expected`) | the program's name, batched source, query groups and network mocks as the driver renders them, and the torch fingerprint: `pythonLibBatched.py`, and the torch python's path, Python version and torch version. An all-unchanged differential starts no python |
| `KnownIssues` (`broken` and `wrong-result` pins) | the `expect-failure` header, the `IREnv` with the program fields and rows, and the interpreter fingerprint; `TestKnownIssues.hs` joins the harness |
| `Corpus.LogSpaceMatchesLinear` (one test per program) | the program's log-space `IREnv`, its fields, its p() rows and the tolerance, and the interpreter fingerprint; `TestCorpus.hs` joins the harness |
| `Corpus.SamplingMatchesPDF`, `Corpus.SamplesInSupport` (one test per program) | the program's default `IREnv`, its fields, the rows (or parameter lists) it samples and the sampling tolerance, and the interpreter fingerprint; `TestCorpus.hs` joins the harness |
| `Slow.RewriteInvarianceCorpus` | the rows, and for the original and every variant (family and site) its program fields and its compile, a refusal's message included, and the interpreter fingerprint; `TestRewrites.hs` and `Rewrites.hs` join the harness. A variant whose compile timed out, or whose shown environment crashed or timed out, leaves the program unkeyed |

The **interpreter fingerprint** (M1 of the task) is the source of every
`src/` and `nest-ir/src/` module that `IRInterpreter`, `MockNN` (which builds
the neural oracle the interpreter is handed) or `SPLL.RunCompiled` (the
`run*C` entry points the checks call) transitively imports, plus `stack.yaml`
and the GHC version. The closure is read off the import lines, and every file
hashed, when the test binary is compiled (`test/SourceFingerprints.hs`, a
Template Haskell splice that registers each file with `addDependentFile`, as
`CompilerFingerprint` does), so it describes the binary, not the sources on
disk at run time; the harness fingerprint is taken the same way. The compiler
proper (`IRCompiler`, the optimizer, the parser, the typing passes, codegen,
the compile driver `SPLL.Prelude`, the readLogits/writeLogits generator
`SPLL.AutoNeural` and the semiring machinery it builds on) is outside it, and
must stay so: `MockNN` reads plans from `SPLL.PartitionPlan`, not
`AutoNeural`, and `SPLL.RunCompiled` imports nothing of the compile driver.
An import that pulls compiler modules into the closure makes every compiler
edit rerun every interpreter check (`ImpactManifest` test "the interpreter
closure is the interpreter, not the compiler" names the ones that must stay
out). A compiler
change reaches an interpreter check through the emitted `IREnv`, which is in
the key already, so a commit that leaves a program's IR unchanged reruns
nothing for it.

**The runtimes are not in a corpus key.** The interpreter is the corpus's only
oracle (impact analysis M2, docs-repo task
`impact-analysis-m2-drop-runtime-from-key`; the backends left the corpus sweeps
with S6 of design `ir-self-contained-test-suite`), so a change to
`pythonLib.py`, `juliaLib.jl` or the `python3`/`julia` in use reruns no
`End2End` program. A backend is checked against the interpreter by the IR
suite (`nest-ir-test`: the fixtures, the IR fuzz generator's unit group and
its Slow agreement property, the runtime tests) and by the live agreement sweep, below. The census modules
(`SPLL.TestKit.Census`) no longer gate any check. They measure what the
agreement fuzzers reach: `Slow.BackendAgreementCoverage` and
`Slow.IRGeneratorCoverage` hold `certifiedConstructs` and
`batchedCertifiedConstructs` exactly equal to it, and `ConstructCombinations`
measures combinations (an opt-in probe, not a check:
`NEST_COMBINATION_PROBE=<dir> stack test haskell-dppl:test:haskell-dppl-test --ta '-p /Probe/'`
writes per-source counts (`scalar.tsv`, `batched.tsv`) and per-program
features there (`NEST_COMBINATION_PROBE_ALL=1` takes the `slow` programs too).
Findings: docs-repo investigation
`ir-fuzz-certification-covers-real-construct-combinations`).

**Missing toolchains.** Every check that runs Julia or torch **fails** when it
finds none, naming what is missing. `NEST_SKIP_JULIA=1` and `NEST_SKIP_TORCH=1`
skip those checks deliberately, noted on stderr; a run with either set is not a
green run. Both act only where the toolchain is missing. A new Julia check goes
through `withJulia` or `noJulia` (`SPLL.TestKit.Runner`), never a bare
`findJulia` that passes on `Nothing`. A pass recorded without a backend is
keyed as such (`fixtureRunPresence`) or not recorded for that backend (the
fixture manifest), so the program runs again once the toolchain is back.

**Live agreement sweep** (`test/LiveAgreement.hs`; design
`ir-self-contained-test-suite`, S6). For each corpus program it builds, in
memory, the fixture the export would write (`ExportIRFixtures.programFixture`:
the handover IR, the interpreter's answers to every `.tst` row and to two
replayed generate queries, the networks as tables), plus a second fixture from
the batched configuration's handover IR (the batched handover differs where
enumeration lays tables out for the batched backend) holding the `main`
`p()`/`cdf()` queries. `SPLL.TestKit.Fixtures.runFixtures` runs the first on
Python and Julia and the second on the batched backend, 16 programs per backend
process. The `-O0` smoke list (`unoptimizedCodegenSmoke`) also runs its scalar
fixture through the `-O0` passes: a placeholder of the wrong type reaching a
backend is a typing fact the optimized IR can hide. A disagreement fails the
program, unless `ExportIRFixtures.knownFixtureFailures` lists it (the fixture
mechanism: a listed query that starts to agree fails as "may be fixed"). A
missing toolchain fails the run ("Missing toolchains" above).

- **Default tier, `LiveAgreement`** (four shards): the non-`slow` programs,
  keyed on their IR only (the key row above). It costs nothing when no IR
  changed and a few seconds per changed program, nearly all of it the
  interpreter building the fixture. A change to the IR package (a backend, a
  runtime, the interpreter) does not rerun it: that is `nest-ir-test`'s
  question, and Slow's.
- **Slow, `Slow.LiveAgreement`** (eight shards): every program bar
  `slowForCompileCost`, rerun on any change to the compiler, the interpreter,
  the backends or the toolchains.

Under both, the test kit keeps its own per-(backend, fixture) manifest
(`.stack-work/nest-live-agreement-manifest`), so a program whose fixture emits
the same module runs no backend again. The frontend uses only `IRFixture` and
five names of `SPLL.TestKit.Fixtures` (`FixtureRun`, `openFixtureRun`,
`closeFixtureRun`, `fixtureFromIR`, `runFixtures`, with
`fixtureRunFingerprint` and `fixtureRunPresence` for the key). What it does not
cover: a fixture with networks is refused on the batched backend ("fixture
networks have no batched table"), so neural programs' batched values go
unchecked there (ticket `batched-fixture-sweep-runs-fixtures-with-networks`).
A tensor of rank 2 or more in a query argument or a table entry is written by
the harness as nested lists (`nestTensors`).

**Batched reference compliance.** `BatchedPython.batched-eligible` (default
tier, and its `slow` twin) asserts batched admission and needs no torch. The
torch checks that no agreement test covers (`gradients-nan-free`,
`generate-density-matches-expected`) and the dense and topK differentials are
in `Slow.BatchedPython (slow)`; `dense` keeps its row checks by decision: it is
a corpus claim about the program, not backend testing. A batched answer is
compared with the interpreter's in the live sweep (the batched fixture) and,
on generated programs, in the fuzz arms (`docs/fuzz-testing.md`).

**IR fixtures** (docs-repo task `ir-self-contained-test-suite-s5-corpus-ir-fixtures`).
`nest-ir/test/fixtures/` holds the corpus's handover IR with the interpreter's
answers, in the `SPLL.IR.Serialize` text format (versioned: a stale fixture
fails loudly). `scripts/export-ir-fixtures.sh` writes them, through the opt-in
`Export.IRFixtures` group of the main test binary
(`NEST_EXPORT_IR_FIXTURES=<dir>`, `test/ExportIRFixtures.hs`): `SPLL.Prelude.compileHandover`
returns the `CheckedIR` at the handover (after the `PerValue` install and the
branch-count strip, before any IR pass), and the passes after it are
`SPLL.IRBackendPasses.backendPasses` in `nest-ir`, which the compiler and the
sweep both run. A fixture holds the handover environment, the tabulated
networks, and the queries with the interpreter's answers: every `p()`/`cdf()`
row of the `.tst` on `main`, every writeLogits row (replayed), and up to two
replayed generate queries per distinct parameter list, on fixed draw streams. A
query whose answer holds a closure is left out. One fixture per program was
too large (about 324 MB for the corpus), so a greedy weighted cover over
`ConstructCombinations`' construct-pair features picks the programs (none above
`nodeCap` handover IR nodes), plus the acceptance programs of
`construct-certification-misses-construct-combinations`, the known-issues pins
that declared `python`, and the `PythonPrelude` programs: about 220 fixtures,
13 MB. Existing fixtures that parse are kept; `NEST_EXPORT_IR_FIXTURES_REWRITE=1`
rewrites all (rerun after changing the IR types).

`nest-ir-test`'s `Fixtures` group (`SPLL.TestKit.Fixtures.fixtureSweepTests`)
runs every fixture on Python, Julia and the batched backend, four shards per
backend, one process per shard. A probability or integrate query is judged
against the recorded answer. A replayed query (generate, writeLogits) is
judged against `IRInterpreter.generateReplay` run at sweep time on the IR the
backend got, since the optimizer drops a draw nothing reads and an answer
replayed on the handover IR would not match it. The batched backend runs the
`main` probability/integrate queries through `bucketed`, and refuses (tabulated
by reason, not failed) a fixture with networks or with no such query. A
fixture may list expected failures per backend and query (`ExpectedFailure`),
naming the ticket; the sweep fails when one starts to agree, and fails a
disagreement on an unlisted query. Its manifest is
`nest-ir/.stack-work/nest-ir-fixture-manifest`. A (backend, fixture) slot is
skipped, without parsing the fixture, when its quick key (the fixture file's
digest, the sources of `nest-ir/src`, the testkit modules the sweep runs on,
and the toolchain: the executable's version and the runtime files) matches;
otherwise the emitted module joins the key, and a slot whose module is
unchanged is still not run. `NEST_FULL_TESTS=1` runs everything. Fixtures are
checked in and may go stale: a fixture the IR no longer parses or checks fails,
and a re-export replaces it.

Generate bodies are random, so a fixture records draw streams and replays
them (above); the generators' own coverage of effects and sharing is
`prop_Fuzz_BackendsAgree`'s generate arm and the replayed generate cases of
`prop_Fuzz_IRBackendsAgree` (`docs/fuzz-testing.md`).

**The compile-digest cache** (prototype, branch `proto-compile-digest-cache`).
A key needs the compile's digest, not the compile: `CompileStore`'s registry
keeps each digest on disk, keyed by the compiler fingerprint, `show` of the
`CompilerConfig` and `show` of the parsed `Program`. The fingerprint
(`test/CompilerFingerprint.hs`) hashes every `.hs` under `src/` and
`nest-ir/src/`, both `package.yaml`s, `stack.yaml` and its lock and the GHC
version when the test binary is compiled (a Template Haskell splice that
registers each file with `addDependentFile`), so it names the compiler the
binary links, not the sources on disk: a binary run after an edit but before
a rebuild records nothing under the edited sources. The file keeps the last
three compilers' entries, so returning to a recent one (a reverted edit,
another branch) hits again. On a hit a check
that is skipped compiles nothing; one that executes compiles in its body. The
file is `.stack-work/nest-compile-digest-cache` (the corpus binary's
`-corpus`). The keyed sweeps above read it, `KnownIssues` included; a summary
line `Compile digest cache -- N hits, M misses` follows the impact line.
`NEST_FULL_TESTS=1` does not read it. `NEST_VERIFY_COMPILE_CACHE=1` compiles
on a hit too and fails the run (exit 3) if a cached digest differs from the
fresh one: the cache key misses an input.

**What is never skipped.** A check whose digest is not cached compiles: the
key is computed from its output. A compile that fails, or crashes while the key is rendered, has
no key, so the check executes and reports the failure. A failing check is not
recorded. A failing Julia shard records none of its programs, because the
failure cannot be attributed to one of them.

**The manifest** is `.stack-work/nest-impact-manifest`, one per checkout and
so one per worktree. The corpus binary keeps its own,
`.stack-work/nest-impact-manifest-corpus`, since the two processes may run at
once and each writes its manifest back whole. It is never committed. It maps each slot to the keys of its last
three passes, most recent first (format `nest-impact-manifest v2`; a v1 file,
one key per slot, is read as it stands). A revert or a switch to another
branch and back therefore hits on the key the slot passed with before the
detour. A hit makes its key the most recent; a pass under a fourth key pushes
out the oldest. So the file does not grow without bound, and a `-p` run leaves
the other slots alone. The test kit's manifests (the live sweep's and the
fixture sweep's) keep three keys per slot the same way
(`nest-ir-fixture-manifest v2`). A missing or unreadable manifest means a full run.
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
~15 s of parallel GC); the backend sweeps' Julia batches are split into
parallel shards run under `julia --compile=min` (one LLVM-compiled batch was a
60 s single test); and the batched-eligibility compiles run in parallel while the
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
offline (docs-repo task `coverage-informed-test-tiering`). It builds both
packages with HPC into `.stack-work-coverage`, partitions the default tier of
the three binaries into units (one per corpus program across every sweep its
`slow` header would take it out of, in both frontend binaries; one per sweep
that reads every program regardless, such as the compile-cost ledger; one per
other test group two levels deep; one per `Corpus` property), records each
unit's ticks, and runs a greedy weighted set cover over the units' tick sets
with their summed test times as cost. Units outside the cover execute nothing
the cover does not, so they are demotion candidates. It writes `report.csv`
and `report.md` under `.stack-work-coverage/tiering/`. A human decides the
moves.

```bash
scripts/coverage-tiering/coverage_tiering.py all -j 4          # build, timings, units, run, analyze
scripts/coverage-tiering/coverage_tiering.py --slow all -j 4   # also the Slow tier: promotion candidates
scripts/coverage-tiering/coverage_tiering.py analyze           # redo the report from existing runs
scripts/coverage-tiering/coverage_tiering.py estimate          # main binary's wall time without the candidates
```

The `timings` step runs the uninstrumented suite with `NEST_FULL_TESTS=1`, so
run it on an idle machine. The main binary spends about 100 s (instrumented,
one capability) building its tree, too much to pay once per unit, so `run`
runs it in a few shards instead: with `NEST_COV_PER_TEST=<dir>` the binary
records each test's ticks on its own (`test/CoverageAttribution.hs`: it
snapshots and clears the counters around each test, one test at a time;
`NEST_COV_ONLY=<file>` limits a run to the listed tests). A value two tests
share counts for the one that forced it first, which keeps the cover sound.
The `Corpus` and IR binaries start in about a second and run once per unit.
`haskell-dppl-exe` subprocesses are covered through a shim on `PATH`. Python
subprocesses run under `pytrace.py`, which records the lines of
`pythonLib.py`/`pythonLibBatched.py` they execute (a persistent torch worker's
lines are lost in a shard). Julia is not covered, so units that run it are
always kept. The report states the other caveats. Tick coverage is not value
coverage, and coverage moves with the code, so re-run it when the suite has
grown materially. Nor does it see population assertions: a check with a floor
on the corpus it reads goes red when its programs are demoted, though no tick
is lost ("Population checks live in `Slow`" above).

With `--slow`, the Slow tier is measured too (each `slow` program across the
sweeps its header puts it in, each Slow-only group), and the report adds what
the Slow tier executes that no default unit does, with the cheapest
interpreter-only slow units that would bring it into the default tier
(promotion candidates). Units that run a backend are not eligible, since the
default tier runs none but the interpreter.

## Test suite memory

A test run that is killed for low memory (an OOM kill, `SIGKILL`/`-9`, or a
memory-pressure reaper) with no assertion failure is a fault of the suite.
`scripts/test-memory/test_memory.py` finds what drives it (docs-repo
investigation `slow-tier-run-killed-for-low-memory`). It runs the already
built test binary (`stack build --test --no-run-tests` first) in a cgroup of
its own under a hard cap (`--cap`, no swap), so a runaway is killed alone
rather than taking the machine and other work with it, and reads the cgroup's
memory peak (the binary *and* its python/julia/nest children), the sampled
anonymous peak with its split over the Haskell, Python and Julia processes,
and GHC's own `+RTS -t` figures (maximum residency, heap in use, allocation).

The cgroup is a transient `systemd-run --user` unit where `systemctl --user`
answers. Otherwise, where `/sys/fs/cgroup/memory` (cgroup v1) is writable, as
on the claude.ai cloud VMs, the tool makes the cgroup there, puts the binary
in it before it starts, ends the whole run at the first OOM kill and removes
the cgroup afterwards, also on an interrupt (a `SIGKILL` of the tool leaves it
behind). Modes and output are the same in both. The peak is the kernel's
(`max_usage_in_bytes` under v1) and includes page cache; compare anonymous
peaks, which are sampled and can miss a short spike.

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
the test running when the run was OOM-killed (`KILLED`). Set
`NEST_FULL_TESTS=1`, or impact analysis skips most of the work being
measured. All modes pass `NEST_*`/`TASTY_*` through, and `groups` runs one
unit at a time by default so the figures are not shared.

`timeline` runs the selection in one capped cgroup at tasty's usual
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
main binary peaks at 5.0 GB of anonymous memory, children included, and 5.1 GB
with page cache (1.8 GB maximum residency, 4.8 GB GHC heap, 4458 s): one run
on 2026-12-30, on branch `no-partial-functions` after `e483fead`, on a claude.ai cloud VM (4 cores, 15 GB,
no swap), in a cgroup v1 limited to 7 GB, `total_rss` sampled every 0.5 s,
GB = 1000 MiB. The rewrite sweeps are not what sets it: alone, they peak at 1.2 GB. Peaks differ between
machines, so compare only runs from the same one (docs-repo investigation
`slow-tier-main-binary-exceeds-7g-cap-again`). The corpus binary peaks at
1.4 GB (527 s; 2026-12-12, investigation `slow-tier-memory-slimming`). More
capabilities run more tests at once and each takes a 64 MB nursery, so the
peak grows with `-N`. Run the slow tier under `MemoryMax=7G` with no swap; a
run that is OOM-killed under that cap is a regression of the suite, to be
found with the tool above.

What the measurements found, and the rules that follow:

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
  rewrite sweeps compile every variant of a program, up to ~140 of them. They
  judge each and drop it before the next (`TestRewrites.sweepWith`), at most
  one per capability over all tests together (`concurrently`). Held until the
  last one was judged, the variants of a dozen 0.5 GB compiles took 6.4 GB, and
  the main binary went over 7 GB. What such a test returns per variant (a digest,
  a verdict, a log line) is evaluated first, or it holds the compile after all.
  The time still grows with size times sites. A program whose point is its size (a
  250-deep chain) goes in `test/cases/python-limits/`, which those sweeps
  skip (above, "Python limits").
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
- **A test of something that does not end must not grow while it runs.** How
  far a loop that collects gets depends on the machine's speed, and nothing
  may stop it: the sanity-check test of a module that never answers built a
  Python list until the check gave up after 10 s, 2.3 to 3.3 GB, since
  `testOpts` lifts the heap limit that also caps the Python process. Loop
  without keeping anything (`[None for _ in iter(int, 1) if _]`). A Haskell
  loop that a timeout must interrupt still has to allocate (`endless` in
  `TestSanityCheck`); it must drop what it allocates.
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

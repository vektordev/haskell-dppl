# CLAUDE.md

Guidance for Claude Code in this repository. If something here is wrong or
outdated, correct it. Keep this file an index: mechanism detail goes in
`docs/`, linked from below.

## Project

NeST (Neuro-Symbolic Transpiler) — a compiler for SPLL (Sum-Product Loop
Programming), a probabilistic programming language. Compiles probabilistic
programs to Python or Julia, supporting neural network integration and
probabilistic inference (sampling, exact probability, integration). Every
program compiles into three variants — **generate**, **probability**,
**integrate** — each present only where inference is tractable.

## Build & Run

```bash
stack build
stack test                     # default suite (all three test binaries)
stack run -- -i file.ppl compile -o output.py -l python   # -o is required
stack run -- -i file.ppl compile -o output.jl -l julia
stack run -- -i file.ppl generate
stack run -- -i file.ppl probability -x 0.5               # P(X=0.5)
stack run -- -i file.ppl cumulative -x 0.5                # P(X<=0.5)
stack run -- -i a.ppl stagediff -j b.ppl -x 0.5           # first stage where two equivalent programs diverge
stack run -- -i a.ppl sanity-check -t 10                  # the suite's invariants on one program (no expected values needed)

stack test --ta '-l'                                      # list test names
stack test --ta '-p "/End2End.Interpreter/ && /dice/"'    # select tests
stack test haskell-dppl:test:haskell-dppl-test-corpus --ta '-p ...'  # one binary
TASTY_HIDE_SUCCESSES=false stack test                     # show every test + timings
NEST_FULL_TESTS=1 stack test                              # execute every corpus check
scripts/export-ir-fixtures.sh                             # add IR fixtures for nest-ir-test (rerun after changing IR types)
```

- The corpus sweeps skip a program whose compiled IR, `.tst` rows, interpreter
  and harness (per check; the live agreement sweep keys on the IR alone) are
  unchanged since it last passed. The manifest is
  `.stack-work/nest-impact-manifest`, per worktree (the corpus binary's is
  `-corpus`, the live sweep's `nest-live-agreement-manifest`, the fixture
  sweep's `nest-ir/.stack-work/nest-ir-fixture-manifest`). Skipped checks pass
  with the label `skipped: unchanged since <commit>`, and a summary line
  follows the run. `NEST_FULL_TESTS=1` executes everything. The compile
  digests the keys hash persist in `.stack-work/nest-compile-digest-cache`
  (keyed by the compiler's sources), so with the compiler unchanged a skipped
  check compiles nothing; `NEST_VERIFY_COMPILE_CACHE=1` checks the cache. See `docs/testing.md`,
  "Impact analysis".

- A run killed for low memory is a suite fault. `scripts/test-memory/test_memory.py`
  measures each group (`groups`) or each test of one group (`trace`) under a
  hard cap. See `docs/testing.md`, "Test suite memory".

- `stack test` runs three test binaries: `haskell-dppl-test` (the compiler's
  suite: everything but `Corpus`), `haskell-dppl-test-corpus` (the `Corpus`
  group) and `nest-ir:test:nest-ir-test` (the IR suite, in the `nest-ir`
  package: the checker, the checked-in IR fixtures and every backend against
  the interpreter, the runtimes' tests; it imports nothing from the frontend).
  The default tier of the compiler's suite runs no backend but the interpreter
  (bar the CLI tests and the live agreement sweep's slice); a wrong answer
  found end to end belongs to one side, by the triage rule in
  `docs/testing.md`, "The two suites". A bare `--ta PATTERN`
  goes to all of them, and a binary it matches nothing in reports "All 0 tests
  passed". To target one, use the full `package:test:suite` form shown above.
- Store test output in a temp file and grep that. Don't rerun to grep again.
- CLI flags: `-v`, `-O 0-2`, `-k CUTOFF` (topK), `-c` (branch counts), `-d`
  (dump AST/IR after each stage), `--logSpace`, `--batched`, `--marginals`,
  `--duplicationCensus` (copies of large subtrees in the -O0 IR),
  `--marginalSlots N`, `--materializationBudget N`, `--noTypeCheck`,
  `--pruneAnyChecks`, `--memoRecursion` (per-query table for recursive
  calls, Python only; `docs/backends.md`),
  `--no{Integrate,Probability,Generate}`. Subcommand flags: `--help`.
- Use `stack`, never `cabal`. `package.yaml` is the source, the `.cabal` is
  generated.

## Rules

- **Never rebase; integrate with `git merge`.** Commit hashes are cited in
  the docs-repo tickets and in commit messages, and a rebase rewrites them.
  `pull.rebase` is `false` and a local `pre-rebase` hook refuses rebases
  (override: `NEST_ALLOW_REBASE=1`, only when the user asks).
- **Zero warnings.** `src/`, `app/` and `test/` build with `-Wall -Wcompat
  -Wincomplete-record-updates -Wredundant-constraints -Werror`. Don't add
  `-Wno-*` flags to `package.yaml`. Fix the code. For a real false positive,
  use a module-scoped `OPTIONS_GHC` with a comment explaining why (today:
  `test/ArbitrarySPLL.hs` `-Wno-orphans`, `IRCompiler.Generate` and `IRCompiler.Plan` `-fmax-pmcheck-models`).
- **Test tiers.** Default `stack test` must be green after every step.
  `NEST_SLOW_TESTS=1` must be green before a merge or push, run under a
  memory cap: `systemd-run --user --scope -q -p MemoryMax=7G -p
  MemorySwapMax=0 ...` (the main binary peaks near 4.5 GB on 4 capabilities;
  `docs/testing.md`, "Test suite memory"). Impact analysis
  stays on for both; `NEST_FULL_TESTS=1` is not required (use it when a change
  touches the manifest keys or the harness that computes them).
  `NEST_ASPIRATIONAL_TESTS=1` holds tests known to be red. A test your change
  broke is a regression and does not go into Aspirational. A fix that makes
  an aspirational test pass moves it back to Slow in the same commit.
  Torch-dependent tests (the batched arms of the live agreement sweep and of
  the fixture sweep, PythonPrelude, `Slow.BatchedPython`) **fail** when no
  torch-enabled python is found (`NEST_TORCH_PYTHON`); `NEST_SKIP_TORCH=1`
  skips them deliberately, and a run with it set is not a green run.
  Likewise every check that runs Julia **fails** with no `julia` on the PATH;
  `NEST_SKIP_JULIA=1` skips them, and that is not a green run either.
  Details: `docs/testing.md`.
- **Static refusals use `Semiring.refuse`, not `error`.** A shape an engine
  can't handle becomes an absent variant with a recorded reason. `error` is
  for internal invariants only (`docs/modality-and-admission.md`).
- **Never hand-write a linear identity on a probability.** Use the
  `Semiring` (`srComplement`, `srZero`, ...). Any new complement or
  subtraction site must compile its operand unpruned (`IRCompiler.Monad.unpruned`)
  (`docs/semiring-presult-internals.md`).
- **Generated names go in `SPLL.ReservedNames`.** A new runtime function or
  Julia `Base` call goes in that backend's escaped-name list. The tests name
  anything missing (`docs/language-frontend.md`).
- **Emitted `Double`s go through `pyDouble`/`juliaDouble`.** Python and Julia
  have no `Infinity`/`NaN` names (`docs/backends.md`).
- **A new public `pythonLib` function needs a classification** in
  `nest-ir/test/prelude_numerics_probe.py` (`docs/backends.md`).
- **A new `RType` constructor means grepping for every match on `RType`.**
  Catch-alls such as `RInfer.matches _ _ = False` fail silently on it.
- **A raised compile-cost ledger line is explained in the commit message**
  (program, config, factor, cause); under an automatic approval an
  unexplained rise is a regression. A fall is recorded in the commit that
  causes it (`test/compile-cost-ledger.txt`; `docs/testing.md`,
  "Compile-cost ledger").
- **Benchmarks**: warm up once before timing, since the first run includes
  stack's rebuild.

## Pipeline

```
source → Parser → Validator → PerValue (helper expansion) → CalleeNormalize
  → RInfer (let-generalisation + Monomorphize) → DrawSplitting → Analysis (DiscreteValues) → DrawSinking
  → ForwardChaining → ModalityInfer
  → IRCompiler (generate / probability / integrate) → PerValue (install) → checkIR
  → IRSelectPass (batched only) → IROptimizer → IRGatherPass, IRLeafTablePass (batched only)
  → CodeGen{PyTorch,PyTorchBatched,Julia}
```

`SPLL.Prelude.compile` is the authority on stage order.

`checkIR` is the handover from the frontend to the IR: it yields a `CheckedIR`
(constructor hidden), and the passes, the interpreter and the codegens accept
nothing else. IR the checker rejects is a hard compile error, not a fallback.
Each pass checks its own output (`passOver`) and raises, naming the pass.

## Modules

`src/SPLL/`:

- `Parser` — megaparsec surface parser, with desugaring of `draw`/`define`/`case`/`observe` and the `Maybe` names.
- `Pattern` — patterns: the constructors they may name, exhaustiveness, and their elimination into constructor tests and field reads.
- `Lang/Types`, `Lang/Lang` — `Expr`/`ExprF`/`Value`/`Program`, plus generic traversals and substitution.
- `Validator` — structural checks on a parsed program (reserved names, neural shapes, ...).
- `CalleeNormalize` — rewrites function values in callee position into lambdas the compiler can see.
- `Typing/RInfer` — return-type (`RType`) inference with source-positioned errors.
- `Typing/Monomorphize` — clones polymorphic top-level functions once per type they are used at.
- `Typing/RType`, `Typing/PType`, `Typing/Typing` — type and annotation (`TypeInfo`, `Tag`) definitions.
- `Typing/AlgebraicDataTypes` — implicit ADT functions (constructors, accessors, tests).
- `Typing/ForwardChaining` — chain names and invertibility certificates (point inversion).
- `Typing/WitnessFold` — constructions in the IR, and folding what is decided of an inversion's guards and witnesses.
- `Typing/Determinism` — forward determinism dataflow with a call-graph fixpoint.
- `Typing/Modality`, `Typing/ModalityInfer` — the capability lattice and its inference, projected to `PType`.
- `Typing/Infer` — legacy all-in-one typing entry point, used by tests.
- `InferenceRule` — `RType` schemes of the built-in expression forms, used by RInfer.
- `Analysis` — `DiscreteValues` tags, enumeration domains and applicability, and decomposability verdicts (latent sharing, `materializationVerdicts`).
- `DrawSplitting` — the `draw` of a pair or record as one draw per field, where its fields are read apart.
- `DrawSinking` — moves enumerable `draw`s into the operand that reads them.
- `ObservationMask`, `MaskVariants` — which `ANY` query shapes a function answers, plus their per-mask variants and runtime dispatcher.
- `PerValue` — per-value queries: a signature's `Enumerated` slot answered as one vector over its domain.
- `IRCompiler` — AST to IR for all three variants: the driver (`envToIR*`, refusal propagation, normal-function groups). The translators and engines live in `IRCompiler/*`:
- `IRCompiler/Monad` — `CompilerMetadata`, the binder environment (`LawEnv`), the `Recur` record the engines call back through, shared helpers.
- `IRCompiler/Inference` — the probability/integrate translator (`toIRInference`) and the knot that fills `Recur`.
- `IRCompiler/Generate` — the generate translator (`toIRGenerate`).
- `IRCompiler/Dispatch` — the engine dispatch (`dispatchEngines`, applicability tests, `applyBinding`).
- `IRCompiler/Binding` — binding resolution (`resolveBinding`, entering a callee's scope, field reads).
- `IRCompiler/MetBounds` — the bounds of a cumulative query a recovered variable meets by construction, and the samples that leave them out.
- `IRCompiler/Witnessed` — a binding's argument at its recovered value, with the change of variables taken field by field.
- `IRCompiler/Enumerate` — enumerated inference: enumerated bindings, draw stacks, constraint nets, agreement fusion, `toIREnumerate`.
- `IRCompiler/Materialize` — materialized marginals: the dense budget gate, marginal tables, convolution, point queries.
- `IRCompiler/Worlds` — the one `World` type of both witness engines and its measure (`measureWorlds`), and set-witness inversion (`invertToWorlds`).
- `IRCompiler/Plan` — plan-guided enumeration (`planInvert`, `planWitnessApply`).
- `IRCompiler/Gaussian` — the Normal engines: `toIRNormal`, moments, affine forms, the joint affine Gaussian, log-normal parameters.
- `IRCompiler/Affine` — the pure part of the affine/joint-Gaussian machinery: `AffineForm`, its collapse, tuple-field paths, the Cholesky density.
- `Semiring` — re-exports `SPLL.IR.Semiring` (nest-ir), the `PResult` combinators over the linear/log/max-product semirings.
- `AutoNeural` — generated readLogits/writeLogits functions for neural declarations; re-exports `PartitionPlan`.
- `PartitionPlan` — partition plans (a target type's logit layout), a network input's flat packing, and the writeLogits Gaussian check; kept free of the compiler's semiring machinery (interpreter fingerprint, `docs/testing.md`).
- `RunCompiled` — the `run*C` entry points (run a compiled program in the interpreter with mock networks); `Prelude` re-exports them.
- `CompileWarnings` — compile-time warnings (non-blocking diagnostics), computed by `Prelude.programWarnings`/`compiledWarnings`.
- `CompilerConfig` — `CompilerConfig` and the defaults (re-exports `SemiringFamily`, defined in `SPLL.IR.SemiringFamily`); `OptimizerProjection` projects it onto the IR optimizer's `OptimizerConfig`.
- `Prelude` — `compile`, smart constructors and the `run*` query entry points.
- `DuplicationCensus` — counts copies of large subtrees in unoptimized IR, the tripwire for exponential compile blowups (`docs/testing.md`, "Duplication census").
- `Rewrites` — semantics-preserving rewrites of a program, by family and site: the suite's rewrite-invariance net and `sanity-check`'s warning (`docs/testing.md`, "Rewrite invariance").
- `StageDiff` — compiles two equivalent programs side by side and names the first stage that diverges (`docs/testing.md`, "Rewrite invariance").
- `SanityCheck` — the CLI `sanity-check`: checks a program without expected values, by the invariants below and its samples against its density (`docs/testing.md`, "`sanity-check`").
- `SanityCheck/SampleDensity` — the statistics of samples against a density, on any sampler and density; streaming, so memory does not grow with the draws.
- `SanityCheck/Invariants` — the judgements the command and the test suite share: compiles that must agree, P(ANY) = 1, sums to one, topK, per-value vectors.
- `SanityCheck/Backends` — an emitted Python module against the interpreter: its networks, its arguments, when two answers agree.
- `SanityCheck/Admission` — the admission oracle: every query type modality inference admitted is compiled and answers.
- `SanityCheck/Contract` — the IR contract on a compile's stages, before and after the optimizer.
- `CompileCap` — runs a compile under an allocation, time and heap cap.
- `Examples` — hand-built example programs.

`src/`: `PredefinedFunctions` (InjF table: forward, inverse, derivatives),
`MockNN` (mock networks for tests), `PrettyPrint`. `SPLL/IRTypeBridge`
translates `RType` into the IR's `IRType`; `SPLL/Typing/AlgebraicDataTypes`
holds the ADT functions' `RType` schemes and `irADTDecl`.
`app/Main.hs` is the CLI. The runtimes are `pythonLib.py`,
`pythonLibBatched.py` and `juliaLib.jl`, in `nest-ir/` (the codegens' targets).
Tests find them through `SPLL.TestKit.Runner.runtimeDir`: the current directory
when it holds them (`nest-ir-test`), else its `nest-ir/` subdirectory (the
frontend suites, whose working directory is the repository root).

### The `nest-ir` package

`nest-ir/` is a second Stack package (`stack.yaml` lists `.` and `nest-ir`).
The frontend (`haskell-dppl`) depends on it; it imports nothing from the
frontend, and GHC enforces that. Module names are unchanged (`SPLL.IRTypeCheck`
is `nest-ir/src/SPLL/IRTypeCheck.hs`). It has the same warning flags
(`-Werror`) and its own test suite (`nest-ir/test`: the checker's constructs,
builtins, rejections and environments, the serialization format, the runtime
tests, and the fixture sweep that runs every backend against the interpreter;
that the checker accepts compiler output is in the main suite's `IRTypeCheck`
group; `docs/testing.md`, "The two suites"). Design:
`ir-package-boundary` in the docs repo. New code that the IR side needs from
the frontend is a sign something belongs IR-side: put the vocabulary in
`SPLL.IR.*` and convert at the lowering boundary.

`nest-ir/src/SPLL/`:

- `IntermediateRepresentation` — `IRExpr` and `IRFunGroup`.
- `TrySync` — `trySync`, the `try` for a handler that turns a failure into a value: a timeout or cap gets through. Don't write a plain `try` on `SomeException` around bounded work.
- `IRTypeCheck` — the IR's type contract: `IRType`, an inference checker over an `IREnv`, and `CheckedIR` (an environment the checker accepted; `checkIR` is the only way in, `passOver` lifts a pass).
- `IRSelectPass` — `IRIf` → `IRSelect` for batched mode.
- `IRGatherPass` — batched only: a one-hot sum reading a logit tensor over a contiguous key range → one guarded `nn_gather`.
- `IRLeafTablePass` — batched only: a neural leaf decode a nested enumeration loop reads per world → one table bound ahead of the outer loop.
- `IRUtil` — pure helpers over `IRExpr`: free variables, let-chain surgery, renaming, substitution, node counts.
- `IROptimizer` — constant folding, CSE and let-in optimization.
- `IRBackendPasses` — the passes from the handover to the backends (select, optimizer, batched post-passes), in their one order; `Prelude.compile` and the IR suite's fixture sweep both call it.
- `IRReadoutGather` — scalar Python only: a reader's per-value readout over a contiguous domain → one slice of the network output (`docs/backends.md`).
- `CodeGenPyTorch`, `CodeGenPyTorchBatched`, `CodeGenJulia` — the backends.
- `PythonNesting` — CPython's per-line bracket and indentation limits, and the deep-line spill both Python backends share.
- `ReservedNames` — the single registry of compiler-claimed and target-language names.
- `IR/Value`, `IR/Type`, `IR/ADT`, `IR/Neural` — the IR's value vocabulary, `IRType`, the ADT functions' IR-level semantics, and the injected neural oracle.
- `IR/Semiring`, `IR/SemiringFamily` — the semiring algebra over `IRExpr`, the `PResult` combinators and the compiler monad they run in (the frontend's `SPLL.Semiring` re-exports it), and the family enumeration.
- `IR/Serialize` — the IR's text format (`Show`/`Read`, versioned), and `IRFixture`: a handover environment with its queries and the interpreter's recorded answers (`docs/testing.md`, "IR fixtures").
- `IR/Numerics` — the normal CDF and its log (`logNormalCDF`, finite down the lower tail), shared by the interpreter and the optimizer's constant folding; the runtimes mirror it.
- `IR/PResult` — the layout of a probability/integrate result (fields, packing, projections, the pruned dim, `VProbDim`), and `stripBranchCount`.

`nest-ir/src/`: `IRInterpreter` (reference semantics), `StandardLibrary` (IR
stdlib), `Utils`.

`nest-ir/runner/` is the public sublibrary `nest-ir:runner`, what running an
emitted module takes, without a test framework: the frontend's library depends
on it for `sanity-check`. `SPLL.TestKit.Answer` (driver output protocol,
`probAgrees`), `SPLL.TestKit.Runner` (one backend process per batch, the torch
worker, `findTorchPython`/`noTorch`, `findJulia`/`noJulia`/`withJulia`, `runtimeDir`),
`SPLL.TestKit.PythonSession` (one module in a process of its own, asked over a
pipe; the other side is `nest-ir/python_session.py`), `SPLL.TestKit.PythonLimits`
(CPython's static limits) and `SPLL.TestKit.RuntimeFiles` (the runtimes built
into the binary).

`nest-ir/testkit/` is the public sublibrary `nest-ir:testkit`, the backend
agreement harness every test binary depends on: it re-exports `runner` and has
`SPLL.TestKit.Census` (the construct inventory and the
fuzzers' reach), `SPLL.TestKit.Fixtures` (the fixture sweep, and `runFixtures`
for the frontend's live agreement sweep), `SPLL.TestKit.IRFuzz` (the IR fuzz
generator) and `SPLL.TestKit.FuzzBudget` (`NEST_FUZZ_SCALE` and the fuzz
budgets, shared by `TestFuzz` and the IR suite's `prop_Fuzz_IRBackendsAgree`). The runtimes, the numerics probes and the fixtures
(`nest-ir/test/fixtures/`, written by `scripts/export-ir-fixtures.sh`) live in
`nest-ir/` too (`docs/testing.md`).

## Documentation index (`docs/`)

| doc | covers |
|---|---|
| `pipeline-and-types.md` | stage order, `Expr`/`TypeInfo`/`Value`/`MultiValue`/`CompilerConfig`, the `PType` order, compile-time warnings, the `-d` dump |
| `language-frontend.md` | `draw` vs `define`, `case` and patterns, `observe`, type signatures, reserved names and mangling, type-error provenance, monomorphization |
| `modality-and-admission.md` | the Modality layer, conditioning inside `if` arms, re-inferring recovered variables, refusals as absent variants, the admission contract |
| `witness-inversion-engines.md` | plan-guided enumeration, set-valued witnesses, affine Gaussian marginalisation, the one application rule (`Binding`), forward-chaining acyclicity, the spine-only change of variables |
| `callee-normalization.md` | callee rewrites, pointwise lifting of arrow-typed `if` mixtures |
| `enumeration.md` | enumerated branches, enumerability across calls, draw sinking, marginal materialization, the dense budget gate, agreement fusion, tensors in the IR |
| `semiring-presult-internals.md` | `PResult` combinators, log space, dims, the impossibility flag, branch counting, `anySafeShared`, topK and lower bounds, the query-type guard |
| `observation-masks.md` | `ANY` query shapes, correlation classes, per-mask variants |
| `per-value-queries.md` | `Enumerated` signatures, the per-value result layout, fast path vs fallback, refusals |
| `neural.md` | neural declarations, input types (`Tensor`), `of` annotations, the categorical sampler, sharing one network call per argument, readLogits/writeLogits |
| `batched-mode-pytorch-tensorizer.md` | batched backend, dense mode, refusals |
| `backends.md` | runtime libraries under torch, float literals, Python nesting spill and CPython's other static limits, safe unary math |
| `testing.md` | suite layout (the compiler's and the IR's suites, the triage rule), the sampler checks (generate against the density), corpus sweeps (the registry and its cost table), `.tst` format and expectations, the known-issues corpus and its performance pins (growth over a templated family, code size), the duplication census, the compile-cost ledger, the Python-limits guard, rewrite invariance, tiers (`Slow.Backends`), impact analysis (skipping unchanged checks, the live agreement sweep, the IR fixtures), suite time, coverage-informed tiering, suite memory (per-group and per-test measurement, allocation caps), benchmarks |
| `fuzz-testing.md` | generators, shrinking, coverage, budgets, the admission-totality and backend-agreement properties |

Design, task and investigation documents live in the separate
`~/code/NeST_internal_docs` repository.

## Work docs

- docs: ~/code/NeST_internal_docs
- code: ~/code/haskell-dppl
- test: stack test
- module-docs: ~/code/NeST_internal_docs/src-docs/ (refresh, in the docs repo: python3 tools/srcdocs.py gen && python3 tools/srcdocs.py check)

NeST's own rules for those docs (topics, repros and known-issues pins, never rebase) are in `~/code/NeST_internal_docs/CLAUDE.md`. `workdocs.yaml` here only points the `workdocs` tool at the docs.

@~/.local/share/workdocs/CONVENTIONS.md

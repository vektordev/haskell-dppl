# Code generation backends and runtime libraries

Backend-specific hazards in the emitted Python/Julia and the hand-written runtimes they call.

## Runtime Libraries

Generated Python code depends on `pythonLib.py` (scalar) or
`pythonLibBatched.py` (batched mode, see `batched-mode-pytorch-tensorizer.md`); generated Julia code
depends on `juliaLib.jl`. These provide runtime helpers for the transpiled
inference functions.

## The Python runtimes under torch: gradients and dtype

Both Python runtimes are hand-written code the emitted modules call into, and a
model trained through them passes torch tensors where the value tests pass
floats. Two silent failure classes lived there, each found by an experiment
rather than by this suite (task `python-codegen-silent-precision-traps`):

- **`pythonLib` severed autograd.** `math.erf`/`exp`/`log` convert a tensor
  through `__float__` and return a float with only a `UserWarning`, so
  `cumulative_normal`, `log_cumulative_normal`, `log_cumulative_uniform`,
  `safe_exp`, `safe_log` and `logsumexp` (the log-space enumerated sum) trained
  through a dead gradient. Each now dispatches on `torch.is_tensor` (via
  `_torch_for`, which reads `sys.modules` so the library stays torch-free for
  float callers). Experiments' `torch_math_patch.py` monkey-patches are inert
  now and no longer needed.
- **`pythonLibBatched` built python numbers in torch's global default dtype**
  (float32): a folded constant selected by `torch.where` between two python
  floats lost half its digits while the emitted source showed all of them.
  Every such site now uses the runtime-local `DTYPE = torch.float64`, and the
  emitted select is `where_anchored(c, t, f)` rather than a bare `torch.where`.
  This is deliberately **not** `torch.set_default_dtype`: importing a compiled
  module must not change the dtype of the caller's own networks, and a tensor
  the caller passes keeps its dtype.

`nest-ir/test/TestPythonPrelude.hs` (probes in `nest-ir/test/prelude_numerics_probe.py`; its programs are fixtures in `nest-ir/test/fixtures/prelude/`) pins
value, gradient and dtype for both runtimes, and **fails on any new public
`pythonLib` function** that is not classified in the probe's tables — adding
one means deciding whether a tensor can reach it. All but that classification
check need a torch-enabled python and fail without one, like `BatchedPython`
(`NEST_SKIP_TORCH=1` skips them).

## Scalar-mode tensors: a list, or the network's own vector

In scalar Python a rank-1 tensor is a Python list, or the vector a network
returned when a builtin reads it directly (task
`scalar-backend-tensor-ops-lower-to-torch`). The tensor builtins are runtime
calls that accept either: `BReduce` is `vec_sum`/`vec_max`/`vec_logsumexp`,
`BZip` over `+ - * /` is `vec_zip_add`/`_sub`/`_mul`/`_div`, and a `BMap` whose
body is elementwise arithmetic in its variable over a named tensor is applied
to the whole tensor when `vec_is_torch` says it is one. On a list each is the
comprehension or builtin the codegen used to inline, so list callers answer
bit for bit as before and the runtime stays torch-free; on a torch tensor each
is one torch op (`.sum()` is pairwise, so a sum differs from the list's in the
last bits), and the autograd graph is kept.

What makes the network's vector reach those ops is the **readout gather**
(`SPLL.IRReadoutGather`, applied at the scalar backend's entry only). A map of
a reader's probability function over a domain,
`map (\v -> AcFst (camNN_auto_prob(raw)(v))) over [lo..hi]`, is inlined with
the map's own facts (`v` is not ANY; every domain value is in the reader's
`of` domain, so its membership guard holds) and optimized. When that reduces
to exactly `raw[v + c]` over a contiguous domain, the map becomes
`vec_slice(raw, lo + c, hi + c + 1)`, which raises rather than come back short
on a too-short vector, and an unread domain literal let is dropped. Anything
else (a log-space reader, a Gaussian slot, a non-contiguous domain) keeps the
call per value. For the agreement fusion at V = 10^4 this is ~40 µs per query
on tensors, from ~175 ms (`benchmarks/stressAgreementProduct.ppl`).

## Gradients with respect to the sample, export, and Julia AD

Three more gaps blocked gradient or export use of an emitted module without
changing any answer (task `emitted-runtime-differentiability-gaps`):

- **The scalar query-type guard** (`CodeGenPyTorch.pyConforms`) tests a TFloat
  with `pythonLib.isFloat`, which admits a 0-d floating tensor as well as a
  python float, so `p(x)` with `x` a `requires_grad` tensor gives a score
  function without `--noTypeCheck`. A batch-shaped or integer tensor is still
  refused. The Julia guard tests `isa Real && !(isa Integer)` rather than
  `isa AbstractFloat`, which a ForwardDiff `Dual` is not.
- **`pythonLibBatched.check_result`** raises a `ValueError` eagerly on an
  unmasked `poison()` (a refusal arm nothing selected away) reaching a return.
  It recognises the poison by its NaN payload (`_POISON_BITS`, high mantissa
  bits: it survives `torch.where`, a float32 round trip and NaN-propagating
  arithmetic; `torch.maximum`/`torch.logsumexp` make a fresh NaN and drop it).
  A genuine NaN (a NaN argument or literal) is returned, as the interpreter
  answers it. That test is a data-dependent branch, which `torch.export`
  refuses, so while tracing (`torch.compiler.is_compiling()`) it records the
  same check as `torch._assert_async(no poison, message)` instead: the
  exported module raises a `RuntimeError` with the same message. The eager path stays a `ValueError`,
  because `_assert_async` on an accelerator is a device-side assert.
- **`juliaLib`'s `cumulative_IRNormal`** keeps the libm `erfc` call for the
  types that convert to `Float64` losslessly (IEEE floats, integers,
  rationals) and sends any other `Real` (an AD number, a `BigFloat`) through
  `_erfc_generic`, CPython's former series / continued-fraction `erfc` in plain
  arithmetic (within 6e-14 of libm). `isclose` takes any `Real`.

`PythonPrelude` pins all three; the Julia one runs `nest-ir/test/julia_ad_probe.jl`,
which carries a minimal dual number since no Julia AD package is a dependency.

## The normal CDF is `erfc(-x / sqrt 2) / 2`

Every runtime, the interpreter (`irCDF`/`irLogCDF`) and the optimizer's
constant folder compute `Phi(x)` as `erfc(-x / sqrt 2) / 2`, not
`(1 + erf(x / sqrt 2)) / 2`. The latter cancels in the lower tail
(`Phi(-8)` came out 6.1e-16 for 6.22e-16), which is where the compiler puts
every upper tail too, as `Phi(-z)` (`Semiring.upperTailComplement`). Python
uses `math.erfc`/`torch.special.erfc`. Julia calls `erfc` from the libm it
already links (`ccall((:erfc, Base.Math.libm), ...)`), because Base has no
`erfc` and SpecialFunctions is not a dependency. It used to carry a 5-term
Abramowitz-Stegun `erf` with ~1.5e-7 absolute error. A batched query passed
as a float32 tensor is still computed in float32 (~1e-7 relative), since a
caller's tensor keeps its dtype (see above).

The log CDF is never the log of that `Phi(x)` in the deep lower tail:
`Phi(x)` underflows to 0 near `x = -38`, and its log to `-inf`, where the
true value is finite (`log Phi(-800)` is about -320007.6). Below `x = -30`
the interpreter and the folder (`SPLL.IR.Numerics.logNormalCDF`), scalar
Python's float arm and Julia take the asymptotic series
`-x^2/2 - log(-x) - log(2 pi)/2 + log1p(-1/x^2 + 3/x^4 - 15/x^6 + 105/x^8 - 945/x^10)`,
same cutoff, same terms. Batched and scalar Python's tensor arm call torch's
`log_ndtr`, which agrees to rounding. Change one and change them all.

## Emitting float literals

Haskell's `show` renders the non-finite doubles as `Infinity`, `-Infinity` and
`NaN`. **None of those is a Python name, and `-Infinity` is not Julia syntax**,
so a backend that `show`s a `VFloat` straight into its output emits code that
dies with a `NameError` at run time instead of failing the compile. Log space
reaches this constantly — its zero is `-1/0` (`Semiring.negInfIR`), so every
impossible arm of a `--logSpace` program carried one.

All four value renderers therefore go through a per-language helper —
`pyDouble` (`float('inf')`/`float('-inf')`/`float('nan')`, needing no import),
shared by `CodeGenPyTorch`'s `pyVal` and `CodeGenPyTorchBatched`'s `batchedVal`
and `domainVal`, and `juliaDouble` (`Inf`/`-Inf`/`NaN`) for `juliaVal`. Adding a
new site that emits a `Double` means routing it through one of those.

This survived 1507 tests because the corpus's log-space properties compare
against the **interpreter**, which never renders a literal.
`Spec.prop_LogSpace{Python,Julia}RendersInfinity` are the only tests putting a
log-space compile through a text backend, and each asserts both halves — no
bare `Infinity`, *and* the mapped literal present — so neither can go vacuous.

## Python lines deeper than 200 brackets are spilled

CPython's tokenizer refuses to open a 201st bracket level in one line
(`MAXLEVEL`, "too many nested parentheses") -- a constant, not a limit a caller
can raise -- and the scalar Python backend parenthesises every `IROp`, so a
right-nested world sum over ~190 plan worlds (`isbn_checksum` at depth 6, the
`planOverBudget*` programs at up to 3296 levels) compiled to a module that
could not be imported. `CodeGenPyTorch.liftedLine` renders each line as
before, measures it (`pythonNestingDepth`, string-literal aware), and only
past `pythonNestingBudget` (160, see "The parser's stack" below) regenerates it with its deep subterms let-bound into
`_sN` temporaries first (`spillDeep`, cutting at an estimated depth of 64).
Every module that parsed before is byte-identical (checked across the whole
corpus when this landed).

A subterm moves only if it sits in a **strict** position (operator operands,
an `if`-expression's condition, constructor/accessor/builtin/call arguments --
never an arm, the right operand of `and`/`or`, or anything under a binder) and
is **pure arithmetic** (`spillable`: no draw, no generator reference, no
lambda, and no call except two kinds that draw nothing: a function group's
inference method, `f.forward`/`f.integrate`, which is what `writeLogits`'s
V-deep `ConsInferenceList(main.forward(..)[0], ...)` chain is made of (docs-repo
task `writelogits-cons-chain-nests-v-deep`), and the functions an ADT
declaration emits -- constructors, `is<Ctor>` tests and field accessors
(`adtCallees`)). A whole conditional expression may move, intact with its
guard. The measurement, the
walk and its admission rules live in `SPLL.PythonNesting`, shared with the
batched emitter (below); the Julia emitter has no such pass and was not
checked. Pinned by `End2End`'s
`deep expression spill` group (hand-built IR: a 300-term sum, with a
divide-by-zero arm as the laziness canary).

A list constant is one leaf, so no spill can cut it, and its cons spine opens
one bracket per cell. The scalar `pyVal` therefore spells a list of more than
32 cells flat, `toList([x1, .., xn])` (with an ANY tail,
`listConcat(toList([..]), AnyInferenceList())`); shorter lists keep the nested
spelling. Before, a 250-value domain constant made a module that did not
import at -O0, and a harness row passing a 250-entry logit vector failed to
parse. Docs-repo task `python-census-certifies-spilled-modules`.

The batched emitter's one known V-deep line no longer arises: a select chain `x == k0 ? v0 : x == k1 ? v1 : .. : d` with scalar
constant keys and arms and a pure scrutinee -- what `indexOfChain` makes of a
read-logits network's value-to-slot lookup for a non-contiguous domain -- is
emitted as one `table_select(x, keys, vals, d)` (`tableSelect`, from two keys
up), a broadcast compare plus first-match argmax that answers in the arms'
kind as `where_anchored` did. Pinned by `End2End`'s `wide neural domain`
group, batched at 250 values. Docs-repo task
`batched-table-domain-lookup-nests-v-deep`.

A line whose depth is *inside* a comprehension body -- an enumerated `draw`'s
`sum([body for b in xs])`, where nested ifs over the latent render as a
walrus/tuple let chain ~10 brackets per `if` -- has nothing strict outside the
body to cut. There, a `BMap` over a lambda whose body and list are both pure
(`spillable` admits one, though not a bare lambda) is spilled whole as a loop
(`generateSpillStatement`):
`_sN = []`, `for _vM in xs:`, the body as statements into `_eM`,
`_sN.append(_eM)`. Same list, same order, so `sum(_sN)` adds the same floats.
The loop variable is renamed to a fresh `_vM` because a `for` target, unlike a
comprehension's, lands in the function scope. Docs-repo task
`python-emitted-expression-exceeds-parser-nesting`.

Purity is checked recursively, so a comprehension whose body holds another
pure comprehension moves too, and the inner one is spilled from its own line
in the loop body. That is the shape of nested enumerated `draw`s (an
enumerated latent, readings gated on it, answers over pairs of readings):
before, the inner comprehension counted as a lambda, the outer one was not
pure, and the line stayed at 200+ brackets. Pinned by the `deep expression
spill` group (a hand-built nested pair, and the 11-answer chain through the
pipeline). Docs-repo task `chained-answers-exceed-python-paren-depth`.

An answer record's guarded slots read their observations through the record's
field accessors (`a0(sample)`), so before the ADT functions were admitted, the
enumeration comprehension of a large shared answer group (91 AND-pair slots
over 14 coins: 212 brackets) could not move at all. Pinned by the `deep
expression spill` group, scalar and `BatchedPython` (both in `Slow.Backends`). Docs-repo task
`answer-record-group-exceeds-python-paren-depth`.

The batched emitter spills the same way (`CodeGenPyTorchBatched.batchedLine`,
the counterpart of `liftedLine`, running `SPLL.PythonNesting.spillDeep`): its
enumerated `draw` sums `tensor_sum([body for b in xs])`, ~20 nested ifs over
the latent pass 200 brackets, and the comprehension becomes a loop
(`batchedSpillStatement`) appending one `[B]` tensor per domain element, so
`tensor_sum` stacks the same `[E, B]` tensor. Two batched-specific points.
Each spill binding is threaded into the structural environment (`bindS`), and
the loop variable is bound as the comprehension's was (`bindMap`), so a
structural read of the latent is still a Python `if`, not a `torch.where`.
That needs the domain to stay a literal at the `for`: `spillDeep` never cuts a
`BTensor` of constants (one bracket level, nothing to gain). And `IRSelect`
(a `torch.where` call, all three operands evaluated) counts as strict in all
its operands; the scalar emitter never sees one. Pinned by the `deep
expression spill` group's `BatchedPython` case (the 24-if chain). Docs-repo
task `batched-enum-comprehension-exceeds-parser-nesting`.

## Python methods indented past 99 levels hoist their deep blocks

Statement emission trades bracket depth for **indentation** depth, one level
per conditional nested in an arm (and one per spilled loop), and CPython caps
that too: a line indented 100 levels is an `IndentationError` (`MAXINDENT`).
That ceiling was backend-wide: ~97 nested ifs in a method body did not load,
with or without an enumerated `draw` around them.

The fix has the same shape as the bracket spill. `generateMethodBody` renders
a class method as before and measures its deepest line (`blockIndent`); only
past `pythonMaxIndent` (99, counting the class and `def` levels) is the method
regenerated with hoisting on, so every module that loaded before is
byte-identical. While hoisting, `hoistDeepBlock` turns any `if` arm or spilled
loop body nested deeper than `hoistIndentThreshold` (32) into a local function
`_hN` defined at the top of the method body, and the block into one call
(`name = _hN(a, b)`, or `return _hN(a, b)`), so it runs exactly where and when
the block ran. A 100-deep chain costs about three functions.

The functions are **flat** -- all at the method's top level -- because a `def`
body is an indentation level of its own: nesting them would give back one
level per hoist. Being flat, a hoisted block cannot see variables bound in the
block it was cut from, so it is **closure-converted**: each free IR variable
(`irFreeVars`) is a parameter, passed at the call. Dotted method references
and `stCallables` stay globals. Pinned by `End2End`'s `deep indentation hoist`
group (hand-built 150-deep chains in return, let and loop-body position, a
60-deep chain that must not hoist, and the 100-if program through the
pipeline). Docs-repo task `python-nested-conditionals-exceed-indentation-limit`.

The batched emitter indents too: once per structural `if` arm, twice per
ANY test (`anyIfAssign`), once per spilled loop. A query on a 100-wide tuple
nests an ANY test per component, 104 levels, and did not load. It hoists the
same way (`CodeGenPyTorchBatched.generateMethod`, `hoistBlockB`, the same
threshold 32, regenerating only past 99). Its emitter threads no state but the
name supply, so a hoisted function's lines travel up inside the statement
lists, each marked (`hoistMark`), and `extractHoisted` moves them to the
method's top. Docs-repo task `python-nesting-limits-stress-test`.

## The rest of CPython's static limits

Docs-repo task `python-nesting-limits-stress-test` stressed every limit
CPython 3.14 puts on a module's shape (measured there: 200 brackets per line,
99 indentation levels, 21 nested loop blocks, an `elif` chain of 5953, an AST
about 27000 deep on an 8 MB stack) with templated program families over both
backends. Besides the batched indentation above, it found and closed these.

**Statically nested blocks.** A code object may nest at most 20 loop blocks
(`CO_MAXBLOCKS`, "too many statically nested blocks"; 3.14 accepts 21), and
since 3.12 a list comprehension is inlined into its function and counts as a
loop, so comprehensions and spilled loops add up. 22 enumerated draws, each
conditioned on the one before, did not load. Both emitters count the loops
around what they emit (`stBlockDepth`, `sBlockDepth`; a `def` or `lambda`
starts over at zero). A comprehension that would be the 21st is wrapped in a
lambda called on the spot, `(lambda: [..])()`, and a spilled loop in a local
function defined and called in place (`def _bN(..)`), a fresh code object
each, evaluated where the original was (`comprehensionBlock`,
`comprehensionBlockB`). `PythonNesting.pythonMaxBlocks`.

**Depth the pure spill cannot reach.** `spillDeep` moves only pure subterms
from strict positions, so a deep subterm in a lazy position (a conditional's
arm, the right operand of `and`/`or`), in a lambda's body, or beside an impure
sibling (`randn() + ..`) stayed on its line: a 250-term conjunction over a
parameter beside a random conjunct, a `map` whose lambda body is 250 nested
ifs, and in the batched backend 250 nested ifs over a parameter (emitted as
`torch.where`s, whose arms the spill read as lazy) all failed with "too many
nested parentheses". When `spillDeep` leaves a line too deep,
`PythonNesting.spillDeepAll` binds instead **every** compound strict child of
a deep node, pure or not, but only together with every strict sibling Python
evaluates before it, so the bindings run the line's evaluations in the line's
order. A bound conditional becomes an `if` statement, a lambda a `def`, a
comprehension a loop, each holding its deep parts on lines of their own; a
root that is one of these is bound whole. The scalar backend first spells
`a and b` as `b if a else False` and `a or b` as `True if a else b`
(`desugarAndOr`), which a statement can hold; the batched one spells every
conditional it renders as a `torch.where` as the `IRSelect` it is
(`selectify`, threading the structural environment as `batchedExpr` does),
and reads its `and`/`or` as the eager `&`/`|` they are, except inside a
structural condition. The batched backend's structural `if` conditions and
ANY tests, which were rendered without measuring, go through the same line
renderer (`structuralLine`). A line that passed before is byte-identical.

**Deep constants.** A constant is one leaf to the spill, and its spelling
opens a bracket per constructor level. A recursive ADT value 210 deep, a
250-element list in the batched backend (which, unlike the scalar one, had no
flat list spelling) and a 210-wide tuple in a batched `DOMAIN` did not load.
Past 48 levels (`valueTooDeep`) both backends spell a constant in postfix, a
flat list for the runtime's `nest_build`:
`nest_build([1, 2, nest_ctor(T, 2)])` is `T(1, 2)` (`valuePostfix`).

**Deep type checks.** The query-type guard spelled a tuple's check inline, two
to three brackets per level with nothing to cut: a 100-wide tuple's guard was a
203-bracket, 89 KB line. Past 48 levels the scalar backend calls the runtime's
`conforms_spec(x, "T I T I .. B")`, the same check driven by the type's flat
prefix encoding with an explicit stack (`pyConforms`, `conformsSpec`). The
batched backend checks only `Float` there.

**The parser's stack.** The tokenizer's 200 brackets is not the only bound
on a line: the parser has a fixed stack (`MAXSTACK`, "Parser stack
overflowed - Python source too complex to parse"), which some shapes spend
faster per bracket, more so under deep statement nesting. On 3.14 a chain of
`(a == ..)` parses to 192 levels at a function's top and 175 under 90 nested
`if`s, the walrus-tuple let chain to 198 and 180, and the topK compile of the
22-draw chain had a 200-bracket line 47 levels deep that did not load. Lines
are therefore spilled past `pythonNestingBudget`, 160, not 200; one corpus
module (batched `listOfFieldReads`, 171) moved.

**Not reached.** An `elif` chain past ~5950 overflows the parser's stack, and
an expression whose AST is ~27000 deep the compiler's C stack (postfix chains
such as `a[0][0]..` reach that without brackets). Nothing emits either: a
6000-value neural domain compiles to a table lookup, not a chain. The corpus
guard below holds a margin of half on both.

**The guard.** `End2End.PythonLimits` (`test/TestPythonLimits.hs`, Slow) compiles,
without running, every corpus program's scalar module at -O2 and -O0 in
`python3` (`SPLL.TestKit.PythonLimits`, shared with `sanity-check`), and fails a program whose
module does not compile, passes the 160-bracket budget, 99 indentation levels or 20
nested blocks, or comes within half of the parser-stack or AST-depth limits.
Its last test prints the corpus's maxima against each limit. Pinned besides
by `End2End`'s `python limits` group (hand-built IR for each mechanism, with a
laziness canary; it runs Python, so it is in `Slow.Backends`) and the corpus
folder `python-limits/` (the families' own programs: their rows are checked on
the interpreter, and the live agreement sweep runs their IR on Python; the
22-draw chain is `slow`, its interpreter rows enumerating 2^22 worlds).

## A walrus never sits in a comprehension's iterable

Both Python backends lower an expression-position `IRLetIn` to an assignment
expression, `((v := e), body)[1]`, and `BMap`, `BZip` and a list or tensor
`IRConformsTo` check to comprehensions (a check whose operand is not a bare
name or number literal binds it to `_ctN` first, see below, so its
comprehension iterates over a name). CPython refuses `:=` anywhere inside
a comprehension's iterable, even under a lambda or a nested comprehension
there, and the optimizer's CSE does put lets there (a cumulative's
materialized cell list, `[T(((l := ...), ...)[1]), ...]`), so such a module
did not load. `PythonNesting.bindIterable` binds an iterable whose rendered
text contains `:=` to a temporary first, `((_itN := it), [b for v in
_itN])[1]`. That is the same evaluation (a comprehension evaluates its first
iterable once, eagerly, in the enclosing scope), and an iterable without a
walrus is emitted as before, so every module that loaded before is
byte-identical. Pinned by the corpus program
`arithmetic/intProductLetInComprehensionIterable` and the IR fuzz group's "a
let in a comprehension's operand" cases (scalar, Julia, batched). Docs-repo
task `backends-agree-python-walrus-in-comprehension-iterable`.

## Unary math must not raise where the interpreter answers

The interpreter is the reference semantics, so a backend's unary math has to be
IEEE-conforming the way Haskell's is: `exp` **saturates** to `inf` past the
representable range, `log 0` is `-inf`, and `log` of a negative is `NaN`.
CPython's `math` module *raises* on all three (`OverflowError` /
`ValueError`), and Julia's `log` throws `DomainError` on a negative.

That is reachable, not hypothetical. An `InjF` inverse's monotonicity-direction
guard evaluates the inverse derivative **eagerly** just to read its sign, so
`cdf(1000.0)` on `main = log Uniform` emitted `math.exp(1000.0) > 0.0` and took
the whole query down with an `OverflowError` before any branch was chosen — a
crash rather than a wrong number, and one nothing in the corpus caught, because
`exp`'s forward `applicability` is unconditionally `True` and so no guard
stands between a large query and the eager call.

`OpExp`/`OpLog` therefore route through `safe_exp`/`safe_log` in `pythonLib.py`
and `safe_log` in `juliaLib.jl` rather than the raw stdlib name
(`CodeGenPyTorch.pyUnaryOps`, `CodeGenJulia.juliaUnaryOps`). Julia needs no
`safe_exp` — its `exp` already saturates. The batched backend was already right
by construction (`torch.exp` saturates, and `safe_log` in `pythonLibBatched.py`
exists for a different reason: gradient safety under `torch.where`, which
evaluates both arms).

`log` is *currently* safe on every reachable path anyway, because each of its
call sites happens to sit behind an inverse's `applicability` guard — but that
is a property of today's set of `InjF` inverses, not an enforced invariant, so
it is wrapped too. Pinned by `test/cases/distributions/uniformLog.tst`'s `cdf(1000.0)` row and
`test/cases/arithmetic/multExp.tst`'s `cdf(-5.0)`.

Division follows the same rule. Python's float `/` raises `ZeroDivisionError`
at a zero divisor where the IR answers a signed infinity (NaN for `0/0`), so
scalar Python lowers `OpDiv` to `pythonLib.safe_div` unless the divisor is a
nonzero literal (`CodeGenPyTorch.ieeeDivision`). An `ROpAdd` reduction is
`sum(xs, 0.0)`: the builtin's int start would make an empty sum the int `0`,
which has no negative zero.

## `--memoRecursion`: a per-query table for recursive calls

A recursive probability function called with equal arguments from several
branches recomputes the subtree each time: an HMM whose hidden state the query
does not fix costs 2^n calls. Under `--memoRecursion` (`CompilerConfig`
`memoRecursion`, off by default) both Python backends decorate every
probability and integrate method on a recursive call cycle with `nest_memo`,
and every other one that reaches such a cycle with `nest_memo_scope`
(`CodeGenPyTorch.memoPlan`). The table lives for one top-level query: the
first decorated call opens it and drops it on return, so it never serves a
value computed under other weights. The HMM then costs 2n+1 calls.

Arguments are keyed by value (scalars by type and value, tuples, `Left`/`Right`
and constructors by their parts, linked lists through a per-cell key with a
stored hash, so `sample[1:]` costs one lookup). Anything else (a tensor, a
closure) is keyed by identity, and the table holds a reference to it, since
Python reuses a freed object's id. A varying tensor therefore never hits, while
a pass-through one shares. A hit returns the same object, which for a torch
result is the same autograd node.

The flag is dropped under `--topKCutoff`, where a pruned probability depends on
the path to a call, and by the Julia backend. The CLI warns in both cases.
Without the flag, and for a program without recursion, the emitted code is
byte-identical. Tests: `test/TestMemoRecursion.hs` (call counts and exactness
through the binary) and the `Slow.Python MemoRecursion` corpus sweep.

## A type-tag check reads its operand once

`IRConformsTo t x` tests `x` several times (the wildcard, the tag, each
component), so both text backends bind an operand that is not a bare name or
number literal once before the tests: Python `((_ctN := x), check(_ctN))[1]`,
Julia `(let _ctN = x; check(_ctN) end)`. An operand that draws then draws
once, as in the interpreter. The check tests what the interpreter's
`valueConformsTo` does: unit is `None`/`nothing`, a theta tree a tuple, and an
ADT slot takes an instance of any ADT constructor, which derives the runtime's
`ADTValue` (Python class, Julia abstract type). Unchecked are type variables
and arrows, as in the interpreter, and symbols, which have no text-backend
value. Pinned by the IR fuzz group's "type-tag check of a unit, theta-tree or
ADT slot, or of a drawn operand" case. Docs-repo tasks
`text-backends-conformsto-reevaluates-its-operand` and
`ir-conformsto-lowering-gaps-in-text-backends`.

# Fuzz testing (`test/TestFuzz.hs`)

`test/TestFuzz.hs` runs randomly-generated SPLL programs
(`test/ArbitrarySPLL.hs`) against the same metamorphic invariants the
hand-written corpus checks in `Spec.hs`'s Corpus group, rather than known
expected values. `genRawFuzzProgram`/`genRawFuzzExpr` cover the full AST
space and are only useful for crash-freedom (almost every draw is
ill-typed); `genTypedProgram`/`genTypedExpr` build well-typed programs
over scalars, tuples, `Either` and lists (roughly half of all draws are
structured) with `let`-bindings (most draws carry one — see "how many draws
carry a `let`" below, and read the figure the coverage property prints for the
run in front of you rather than any number written down here) and function
values (about a third of draws — see "The arrow surface" below), one draw in
six declaring and reading a neural network, one in six declaring a named
top-level function and one in six a parameterised `main` (see "Parameterised
`main`" below), and drive the
real invariants (programs validate, P(ANY)=1,
probability is never negative, topK at threshold 0 reproduces exact
inference and at a real threshold never inflates it, branch counting
doesn't change the probability value, and mixtures follow the
dimension-combination rules). Each property caps structural size and wraps each
case in a wall-clock timeout — and, since a QuickCheck property is a *lazy*
value, each one that computes a probability must force that computation inside
the timed action (`forcedProbAt`), or the bound covers only the compile. Since most draws end up with no
probability function to check, every such branch returns `discardVacuous`
rather than `property True`, so QuickCheck's own discard-ratio accounting
reports this honestly instead of it being invisible inside an inflated
success count.

`prop_Fuzz_TypedSamplesNeverFail` draws from typed programs and fails on a draw that raises:
no expression can fail at run time (`language-frontend.md`, "No partial operations").

The two crash-freedom properties (`prop_Fuzz_CompileNeverCrashes` on raw
draws, `prop_Fuzz_TypedCompileNeverCrashes` on typed ones) go all the way
through codegen: a draw that compiles is also emitted as scalar Python, Julia
and batched Python along the CLI's own path (`SPLL.Prelude.codeGenToLang` /
`emitCompiled`, refusal guard included), and the emitted source is forced. A
codegen refusal passes; an exception fails, naming the backend. Nothing is
executed, so neither needs Python or Julia. Batched Python costs a second
compile, which is why both budget two compiles per draw.

The five inference invariants share draws (`invariantsProperty`): one draw is
compiled once per config its invariants read (default, topK, branch
counting; topK 0 and 0.1 share one compile, since the cutoff is a runtime
parameter) and every invariant runs against those compiles, each with
its own `Holds`/`Vacuous`/`Broken` verdict. A failure names the invariant, and
shrinking is pinned to the first failure the draw showed (an invariant or a
hang), so the shrunk program still breaks that same invariant. They are two
properties, split by tier: `prop_Fuzz_SharedDrawInvariants` (P(ANY)=1, never
negative; one compile, `Slow`) and `prop_Fuzz_SharedDrawConfigInvariants` (the
topK and branch-counting comparisons; three compiles, `Aspirational`, because
its topK compiles exceed the per-case budget on most seeds). Merge them once
that is fixed.

**The `Fuzz` group is currently red**, and legitimately so. Widening the typed
generator to structured types (design `typed-program-generator-expansion`
milestone M1) turned up three distinct compiler bugs, tracked as
`fuzz-structured-type-bugs` in the internal-docs repo — `head []` throwing
inside the IR interpreter, a compile-time blowup specific to structured
shapes, and the generate-backed-prob guard reporting by `error` rather than
`Left`.

Milestone M2 (`let`-bindings) widened the reach of the last of those a great
deal: **43% of typed draws now make `compile` throw instead of returning
`Left`**, measured over 200 draws, and 62% of the witness-shaped ones do. Four
distinct messages account for all of them — the set-valued witness engine's own
refusal (`setWitnessApply`'s `refuse`, ~72% of the crashes), the
generate-backed-fallback guard, `toIRInference`'s "found no way to convert to
IR" fallthrough, and `PredefinedFunctions`' "has 0 inversions solving for". All
four report by `error`, which is what makes them crashes rather than refusals;
the last one needs no `let` at all. Tracked as `fuzz-let-witness-bugs` in the
internal-docs repo.

Milestone M3 (neural declarations) is the same story again and sharper:
**roughly three quarters of neural draws make `compile` throw**, against 43% of
typed draws overall. The exact figure is *not* pinned, and the record disagrees
with itself: this file said 76% over 300 draws, the design's own progress note
says 73% and "222 of 300" (which is 74%), and an independent 200-draw run in
the ninth shift saw 26 of 34 neural draws crash (76%, but n=34). Take "about
three quarters" and re-measure if a number has to carry weight. The dominant
message is new -- a generate-backed fallback reported from *an enumerated
conditional*, which is the plan/enumeration path's own variant of the guard M2
found on the ordinary path, and is the majority of the neural crashes on its
own (recorded as 58% here and 68% in the design; neither was re-derived, and
the coverage instrumentation does not break crashes down by message, so this
one cannot be settled without a fresh instrumented run). Two more are new and rarer: `unionMultiValues` reporting a
mismatch between an empty `MultiDiscretes` and a `MultiEither`, which is an
internal invariant violation rather than a refusal, and a `toIRNormalParams`
failure to extract Normal parameters from a `PNormal` expression. The rest are
the already-filed M2 messages, reached again because a neural draw's body is an
ordinary generated expression and can contain a witness-`let` like any other.
Tracked as `fuzz-neural-plan-bugs` in the internal-docs repo.

**Historical (superseded, kept because the diagnosis below is built on it):**
before the whole-property deadline landed, the Slow `Fuzz` group did not
complete at the default size on this machine. A full run stalled for over 25
minutes inside `prop_Fuzz_TopKNeverInflates`, and
`prop_Fuzz_NeuralMaterializedTwinAgrees` was abandoned after 40 minutes against
a worst case of about 18 by its own per-case budget. The group completes today
— see "The group now completes" below for the current measurement.

**The earlier reading of that overrun — a hang `System.Timeout.timeout` cannot
interrupt — is wrong, and the correction matters.** Run at
`NEST_FUZZ_SCALE=0.9` (see below), `prop_Fuzz_NeuralMaterializedTwinAgrees`
finishes in 50s and *fails properly*: `did not terminate within 5000000us`,
reported as a counterexample and then **shrunk four times**. The per-case budget
fires, is caught, and minimizes. What is unbounded is the **aggregate**, not any
one case. The property discards ~95% of its draws, needs 20 successes, and
spends a full 5s budget on each hanging draw *and on each of its shrink
candidates* — so a run costs (draws + shrinks) × 5s with no ceiling on either
factor. A per-case timeout bounds a case; it does not bound QuickCheck's search.

The minimized draw confirms the culprit is item 2 of
`fuzz-structured-type-bugs`, and sharpens it: **the network is not involved at
all.** The bound variable is dead — the read is applied and then ignored — so
the non-terminating core is pure structured-accessor code,

```
snd (headPartial (Cons (TCons (right (Uniform < 0.79))
                       (TCons (TCons (Uniform < 0.84) (Uniform < 0.65))
                              (Cons (if False then 3 else if False then 2 else 1) [])))
                []))
```

which is the first *minimized* repro for that item (it was recorded there as
"large program, re-derive via replay").

**The group now completes, because each property carries a whole-property
deadline as well as a per-case one** (see "Two budgets" below), and because
every property that computes a probability now forces it inside the per-case
timeout (`forcedProbAt`) rather than handing the driver a thunk. Measured at
scale 1 over four runs in the ninth shift: the whole group finishes in
**128–131s**, against a stall of over 25 minutes and a 40-minute abandonment
for a single property before the deadline landed. Which properties are green
and which spend their deadline **moves from run to run** — the draws are seeded
differently and several properties sit near the 120s line — so read the run in
front of you rather than a list written here. A typical run: 5 of 12 properties
green, two (`TopKZeroMatchesExact`, `TopKNeverInflates`) announcing budget
exhaustion by name on stderr, the rest reporting `did not terminate within
5000000us` against a shrunk counterexample. The group total is well under the
sum of the budgets because tasty runs the properties in parallel — which also
means each property's *wall-clock* deadline is contended, and 120s of deadline
does not buy 120s of one property's compute.

The underlying bug is untouched — the draws still hang, and the properties
reporting it are still red — but a run now ends and prints what it found instead
of having to be killed, so a red `Fuzz` result is readable again. Running at a
reduced `NEST_FUZZ_SCALE` remains the way to get *more* draws through in the
same time; the deadline caps the clock, it does not buy coverage.

The default suite is unaffected; per the design, findings are filed rather than
fixed so that coverage work is not blocked behind bug triage.

## Shrinking

`genTypedProgram` draws shrink, via `shrinkTypedProgram`/`shrinkTypedExpr`
in `ArbitrarySPLL.hs`, and every typed property is wired with
`forAllShrink` rather than `forAll`. Before this, a failure was reported
only as a `--quickcheck-replay` seed against a large opaque draw — and
those seeds replay the RNG stream, not the draw, so they do not survive an
edit to the generator or the property.

The shrink is **type-preserving**, and has to be: almost every structural
reduction of a well-typed SPLL expression is ill-typed, so it is discarded
downstream and reduces nothing. `tyOfTypedExpr` recovers a node's `Ty`
from its shape alone (the generator annotates everything `makeTypeInfo`),
and the shrinker offers only strictly-smaller candidates whose type is at
least as general (see below): the smallest inhabitant of the node's type, either arm of an
`IfThenElse`, a type-matching argument of an `InjF`, and
one-child-at-a-time recursion. A node `tyOfTypedExpr` does not recognise
simply does not shrink, so the shrinker is safe to point at any `Expr`.

Structured types made type recovery **partial**, so the contract is
*generality* rather than equality. A `left x` node fixes only the left
component of its `Either` and says nothing about the right, which
`tyOfTypedExpr` records as `TyAny`; the arms of an `if` are joined rather
than one being picked. Replacing a node whose type was pinned only by both
arms with a single-arm leaf is a well-typed shrink whose recovered type is
strictly *more general*. What keeps that sound is that `typedLeaves` never
offers a leaf committing a free position — `typedLeaves TyAny = []`, and
that propagates through the structured cases — so a shrink may leave a
position free but can never disagree about a fixed one. For the scalar
fragment, generality and equality coincide.

The test is `tyGeneralizes`, and it is deliberately **asymmetric**. M1 stated
it as `tyJoin`-compatibility, which is too weak: a join succeeds whenever no
position actively disagrees, so a `TyAny` on the *node's* side absorbs an
unrelated type on the replacement's. `left (right 0)` recovers as
`Either (Either ? Int) ?` and its own argument `right 0` as `Either ? Int`;
those join, so the argument was offered as a shrink of the node — stripping a
constructor and changing the expression's type. M2's deeper nesting made that
reachable in practice, and `tyGeneralizes` refuses it while still admitting
every reduction the symmetric test was meant to allow. Pinned by the
`Shrinker` group's "a constructor stack is not stripped a layer".

`let`-bindings add a **scope** to all three directions. Generation, recovery and
shrinking are indexed by a `TyEnv` as well as a `Ty`; `collapses` may reduce a
`let` to its bound value always, but to its body only when the binding is dead,
since otherwise the "shrink" would strand an unbound variable — a different and
invalid program rather than a smaller one. Every leaf `typedLeaves` offers is
closed, which is what makes the workhorse reduction scope-safe everywhere.

One consequence of `let` worth knowing: the generator names binders after their
scope depth and then alpha-renames the whole draw with `uniquifyBinders`, because
`SPLL.Validator` is stricter than lexical scoping. It rejects shadowing outright,
and it rejects an `Apply` whose two sides declare any name in common — which two
*sibling* `let`s in disjoint scopes do. A caller composing two independent draws
into one program (`genMixturePair`) has to re-prefix one of them with
`uniquifyBindersFrom`, since both start numbering at `v0`.

Its contract is pinned by the `Shrinker` group, which — alone in this
module — lives in the **default** suite, not in `Slow`: it is pure and
fast, and a break in it would hide every other failure in here behind an
unreadable counterexample. Those tests are named without the `prop_`
prefix so `$(allProperties)` does not also collect them into `Fuzz`.

## Generator coverage instrumentation

`prop_Fuzz_GeneratorCoverage` reports, every run, what the generator
actually produced: the outcome split (validate-failed / compile-crashed /
compile-rejected / compiled-without-a-probability-function / with one),
the realized `pType` of `main`, the top constructor, and node-count and
depth buckets. Without it, a generator that silently collapses to a
single shape after a refactor still gives a fully green run — every
invariant holds vacuously on `Normal` alone.

Since M3 it also reports which neural annotation a draw carries (`none` /
`lazy` / `materialized (of _)` / `explicit (of [..])`) and cross-tabulates the
outcome over just the neural draws -- at one draw in five, the neural surface's
own compile/refuse/succeed split is invisible in the aggregate row, and that
split is the thing M3 is about.

A draw that does not terminate is now *classified* (`CompileTimedOut`) rather
than failing this property. Reporting a hang is
`prop_Fuzz_TypedCompileNeverCrashes`' job, and it still does; a property whose
whole purpose is to print a distribution must not be the one that dies of a
single draw and loses every row gathered before it. There is at least one such
draw in the current generator's range, so this was not hypothetical -- before
the change, a full-length coverage run reported nothing at all.

It also reports the target type and shape, and (since M2) the `let` shape:
`NoLet`, `PlainLet`, or `WitnessLet` — the last being a continuous binding
observed only through an `if` whose condition reads it. That classifier is
*syntactic*: it says which shape was generated, not which engine ran, there
being no hook on `setWitnessApply` to read. It is a sound proxy nonetheless,
because a `WitnessLet` reaches its bound variable only through a comparison and
an `if`, which is exactly what forward chaining cannot point-invert — so a
witness-shaped draw that ends up with a probability function got it from the
set-witness engine and from nowhere else.

Measured at 200 draws when M-I landed: 100% compile, 35% reach a
probability function, and the realized `pType` splits 65% `Bottom` / 23%
`Integrate` / 9.5% `Deterministic` / 1.5% `PNormal` / 1% `PLogNormal`.

**How many draws carry a `let`** has been measured three times and come out
differently each time, because the generator kept changing under it and because
the runs differ in `n`:

| When | n | witness / plain / none | carry a `let` |
|---|---|---|---|
| After M2 | 500 | 51 / 19 / 29 | 71% |
| Sixth shift (catalog widened) | 400 | 55 / 25 / 20 | 80% |
| Ninth shift (after `recip` left the catalog) | 200 | 52.5 / 17.5 / 30 | 70% |

Read it as "most draws, roughly 70–80%", and take the exact split from the
coverage property's own output for the run in front of you — that is what the
instrumentation is for. Earlier versions of this file quoted 65% in one place
and 71% in another, neither traceable to a run still reproducible.

The ninth shift's 200-draw run also gives the current outcome split: 51.5%
compile-crashed / 30% with a probability function / 15.5% without / 2%
rejected / 1% timed out, with 73% of realized `pType`s `Integrate`. Compare
M2's 43% / 35% / 17% / 4% — the crash rate has gone *up* as the generator
widened, which is the instrumentation doing its job. The `cover` bounds are set well below all of those and
are
deliberately *not* wrapped in `checkCoverage`, so a miss prints
"Only N% ..., but expected M%" as a warning rather than failing the run —
observe first, enforce once the distribution has been characterized over
larger runs.

The `Fuzz` group lives inside `Slow`, except for the properties listed in
`TestFuzz.aspirationalFuzzNames`. Those fail or flake at HEAD and run in the
`Aspirational` group instead (`NEST_ASPIRATIONAL_TESTS=1`), so that `Slow` can
be expected green; see `docs/testing.md`, "Slow and Aspirational tests". One property,
`prop_Fuzz_SamplingMatchesPDF`, cross-checks `generate` against
`probability` independently (every other property only cross-checks
different `CompilerConfig`s against each other) and, since sampling is
expensive, lives in its own further opt-in tier, `SuperSlow`
(`NEST_SUPERSLOW_TESTS=1 stack test --ta '-p SuperSlow'`).

Every `try`/`catch` here must catch only *synchronous* exceptions
(`trySync`, not a bare `SomeException` handler) — `System.Timeout.timeout`
cancels via an async exception, and a blanket handler would swallow the
cancellation itself, defeating the per-case budget for exactly the slow
cases it exists to bound.

The interpreter is handed a neural oracle (`SPLL.IR.Neural`), and the
`run*` entry points build it from the mocks (`MockNN.programMockOracle`); `(2, [logit0, ...])` (a verbatim logit vector) is the only
deterministic mode, used to pin exact densities in `.tst` files.

## The InjF catalog

The typed generator does not keep its own list of predefined functions. The
scalar InjF productions are *derived* from the compiler's `globalFEnv`
(`injFCatalog` in `test/ArbitrarySPLL.hs`), which is the design's Axis 1
requirement and what milestone M1 deferred.

The reason is drift, not breadth. A hand-maintained per-type table is a second
copy of `globalFEnv` with nothing keeping the two in step, and the failure is
silent: a predefined function added to the compiler is simply never generated,
and the run stays green. The table it replaced had in fact drifted — it never
emitted `double`, `sq`, `recip` or `max`, never compared `Int`s, and never used
`eq` at all, none of which was a decision anyone took. (`recip` is excluded
again today, but deliberately and by derivation — see below.)

A declaration enters the catalog when its *forward* direction **claims** to be
total on its argument types — `applicability` is `IRConst (VBool True)`, which
is the declaration's own statement about its domain — and every position in its
contract is a scalar. The first condition is the safety one: `log`, `sqrt` and
`recip` are defined only on part of `Float`, and generating them unguarded
would manufacture NaN/Infinity densities that say nothing about the compiler.
Reading the guard off the declaration keeps that judgment in one place, so a
function that later gains an applicability test drops out automatically.

**What `applicability` guarantees is what the declaration claims, not that the
claim is true.** The catalog is exactly as honest as `PredefinedFunctions`, and
`recip` was the counterexample: body `1/a`, applicability `True`, while its own
inverse two lines below carried a `b /= 0` guard with a comment about NaN/Inf
densities. It was generated for eight shifts — 47 occurrences in 400 draws —
and because `typedLeaves TyFloat = [constF 0]`, the shrinker *preferentially*
minimized any failing draw containing it toward `recip 0`, turning genuine
counterexamples into `Infinity` artifacts: the exact false-counterexample class
the shrinker work exists to prevent. The fix was to correct the declaration
(`recipFwd` now states `a /= 0`) rather than to exclude the name test-side, so
that the derivation stays the one place the judgment is made; nothing in the
compiler reads a *forward* applicability test, so that correction is a
statement of domain and not a behaviour change. `recip` is now an
`InjFGuarded` exclusion, derived rather than listed.

A polymorphic contract contributes one entry per instantiation, which is
coverage a monomorphic table could not express: `plus` is generated at both
`Float` and `Int`, `eq` at all three scalars.

Everything with a container in its signature (`Cons`, `head`, `fst`, `left`,
`isNull`, …) is excluded and keeps its dedicated production in `genTypedRec`,
because those need the target type to drive the *shape* rather than just the
argument list — and their element types come from `genTy`, which is wider than
the three scalars the catalog would have offered.

`tyOfTypedExpr` reads the same catalog backwards to recover an application's
result type. That is not an optimization: generation and recovery must agree,
or the shrinker silently declines to shrink the shapes they disagree on, and
counterexamples come back full-size with nothing going red. The `InjF catalog`
test group (default suite, 7 tests) pins the agreement, pins the partition of
`globalFEnv` into generated and excluded — each exclusion carrying its derived
reason — and checks that no draw ever names a function the compiler does not
define. Adding a predefined function changes that partition and fails the
group until someone has decided which bucket it belongs in.

## Boundary constants and division (task `fuzz-boundary-value-leaves`)

A numeric leaf's constant is drawn half the time from `{0, 1, -1}`
(`boundaryFloats`, `boundaryInts`) and half the time uniformly from
`(-10, 10)`. A uniform `Double` is exactly `0.0` with probability ~0, but the
optimizer's constant folding special-cases a literal `0` and `1`, and the
`mult` and `recip` inverses branch on a zero operand. Before this change those
branches were effectively never reached.

`genTypedRec` also generates `a / b` at the weight of one catalog entry.
`recip` stays out of the catalog for its `a /= 0` guard (see above). The
division production adds it back on purpose, because what the compiler does
with a zero divisor is exactly what is under test. A literal zero divisor is
now a draw (0.5% of draws at scale 1), and the shrinker can reach one, so a
counterexample that minimizes to `x / 0.0` is measured as IEEE arithmetic
(two point masses at the infinities, task
`zero-divisor-probability-disagrees-with-generate`), but a divisor that is
zero only at run time (a helper's parameter, a random divisor) is still a
known gap (`runtime-zero-divisor-probability-disagrees-with-generate`), so a
counterexample that minimizes to one may be that rather than the bug that was
first found. `tyOfTypedExpr` recovers `recip` by hand, since
the catalog does not cover it.

The coverage property tabulates both: a `boundary constant` row (which ones a
draw contains; the Int `1` is mostly recursion scaffolding) and a `division`
row, with cover floors "contains a Float boundary constant" (15%, measured
40%) and "divides" (4%, measured 12%).

Non-finite and extreme-magnitude constants are deliberately not leaves. They
fail the value-level invariants by IEEE design (`exp 1e300` overflows,
cancellation at `1e300`, an absolute `probTolerance`), so they belong in a
crash-only property instead (`fuzz-extreme-magnitude-leaves`). Hand-probing
them found `nan-constant-hangs-enum-annotation-fixpoint`.

## The depth knob (`NEST_FUZZ_SCALE`)

The knob and both budgets below live in `nest-ir:testkit`
(`SPLL.TestKit.FuzzBudget`), so `nest-ir-test`'s `prop_Fuzz_IRBackendsAgree`
runs under the same rules as `TestFuzz`.

Structural size and case count are the two dials that decide how much program
space a run visits, and they used to move independently: `fuzzSize` was a source
constant (edit, rebuild) while the count was a flag (`stack test --ta
'--quickcheck-tests N'`). "Same code, shallow in CI, deep nightly" could not be
said in one switch.

`NEST_FUZZ_SCALE` is that switch — a positive multiplier, default 1, applied to
`fuzzSize`, to every `withMaxSuccess` in the module, and (upwards only) to the
per-case wall-clock budgets. Anything that is not a positive finite number
(unset, empty, unparseable, `0`, negative, `1e400`) falls back to 1: a typo in a
cron line should leave the suite doing its ordinary job rather than report a
fake regression. An absurd but *finite* setting is **clamped** to
`maxFuzzScale` (1000) rather than dropped, which is the other half of that
promise: `scaleFuzz` rounds into an `Int`, so `NEST_FUZZ_SCALE=1e30` overflowed
it, and while `scaleFuzz`'s `max 1` catches a negative result it does not catch
a wrapped-positive one — a wrapped-negative `perCaseBudgetMicros` would have
handed `System.Timeout.timeout` a negative argument, which never fires, so a
typo could switch the per-case bound *off*. It is read once through `unsafePerformIO`, because the things
it feeds — `resize`, `withMaxSuccess` — are pure and are evaluated while tasty
builds the test tree, before any property runs.

The budgets scale **up only**. A deeper run draws bigger programs and needs the
room; a shallower one must keep the full budget, or ordinary draws start being
reported as hangs — the false failure the 1s-to-5s history above already paid
for once.

## Two budgets, and they bound different things

The per-case budget (`perCaseBudgetMicros`, 5s; 8s in the SuperSlow tier) bounds
**one case**. It works: a non-terminating draw is cut off, reported as a
counterexample, and shrunk.

The budget is wall-clock (`System.Timeout.timeout`), so machine load can spend
it: a draw that takes ~1s alone overran 5s with eight busy loops sharing its
core, and the property failed on a counterexample that passed when replayed
alone. GHC has no per-Haskell-thread CPU clock to measure instead (`getCPUTime`
is the whole process, and a thread's OS thread moves under `-N`), so an overrun
is **retried once** before it is reported (`timeoutRetrying`), at
`hangCeilingFactor` (10) times the budget. Retries run one at a time across the
fuzz properties (a reentrant slot, since `prop_Fuzz_AdmissionTotality` nests a
guarded check inside a guarded case). A load-slowed draw finishes on the retry;
a real hang overruns the ceiling too and fails as before, with "did not
terminate within Bus, nor within 10·Bus on a retry". A hang now costs 11
budgets rather than one, which the property deadline below still bounds.

It does not bound the **property**. QuickCheck keeps drawing until it has
`withMaxSuccess` successes or has discarded `maxDiscardRatio` times as many, and
it re-runs the case for every shrink candidate besides — so a property that
discards most of its draws and meets a draw that reliably burns its whole
per-case budget multiplies the two together, with no ceiling on either factor.
That is what stopped the group completing. For the properties whose per-case
work is genuinely inside the timed action, it is not a hang the timeout failed
to catch: the timeout fires every time, and there are simply too many firings.

That qualification is not pedantry — the unqualified version of this sentence
let a real hole survive three shifts. `withinBudgetScaled` wraps `timeout`
around an `IO Property`, so it bounds only what that action actually *forces*.
Five properties returned their probability comparison as an unforced thunk
(`return $ case irProb … of …`); `ioProperty`'s rose tree is forced by the
QuickCheck driver *after* `timeout` has returned `Just prop`, so `runProbC` —
the entire IR interpretation — ran outside the bound, and only `compileSafe`
was actually guarded. A draw that failed to terminate inside `runProbC` could
therefore hang the group with no timeout able to fire, the whole-property
deadline included (it is consulted at the *entry* of the next case, which never
arrives). The repair is `forcedProbAt`: draw the sample and `evaluate` the
comparison inside the timed action, which is what
`prop_Fuzz_NeuralMaterializedTwinAgrees` had done from the start. Anything
added here that computes a probability must do the same; returning a lazy
`Property` from `withinBudget` silently opts out of both budgets.

So each property also carries a **whole-property wall-clock deadline**
(`propertyBudgetMicros`, 120s, scaled upwards only by `NEST_FUZZ_SCALE`; 600s in
the SuperSlow tier, whose length is expected rather than pathological). Once it
is spent, the remaining cases are **discarded** rather than failed, so the
property drains in milliseconds and QuickCheck's own "Gave up! Passed only N
tests" is the verdict. Failing instead would be actively misleading: every
shrink candidate would also be over budget and fail instantly, so the run would
report an arbitrary minimal program as the counterexample for what is really a
timekeeping event. A one-line note naming the property and the budget goes to
stderr, because a discarded case's `label`/`counterexample` does not survive into
the give-up report, and "gave up" alone cannot be told from a picky
precondition.

This is a wall-clock bound on a test and so is machine-dependent, in exactly the
way the per-case budget already is. The default is set well above what any
property needs when it is behaving — the slowest, `prop_Fuzz_GeneratorCoverage`,
takes ~11s at scale 1 solo (34–37s when the whole group runs) — so hitting it
means something is genuinely wrong rather than that the bound was tight.

That "solo" is worth spelling out, because tasty runs ~12 of these properties
**in parallel** and a wall-clock deadline is therefore contended: a property's
120s buys it rather less than 120s of compute. The ninth shift checked whether
that had quietly turned any well-behaved property into a permanent give-up, and
it had not: `prop_Fuzz_ProbNeverGenerateBacked`, the suspected victim, spends
~78–116s of its deadline but **fails on a real per-case timeout**, `did not
terminate within 5000000us` against a shrunk counterexample, rather than
exhausting the deadline — and it is not a property that "does no compiling", it
compiles every draw and some of those compiles hang. So the deadline was left
alone. If a property ever *does* start giving up for timekeeping reasons, the
fix is to lower its `withMaxSuccess` to what the deadline can buy, not to raise
the deadline: the deadline exists to make the group terminate. The deadline is fixed at the property's first
case and does not slide forward, which is what makes it an aggregate bound
rather than a second per-case one; `budgetStep` is split out pure and pinned by
the `Fuzz scaling` group, since a bound that silently never fired would let the
stall it exists to prevent come back unnoticed.

The deadline table and the exhaustion-note table are process-global `MVar`s,
and the new table is fully evaluated before the lock is released
(`claimBudget`). They were `IORef`s updated with `atomicModifyIORef'`, and that
deadlocked the group in about a quarter of runs, on GHC 9.6.7 and 9.12.4 alike.
The process sat at 0% CPU forever, with no per-case timeout able to fire.
`atomicModifyIORef'` installs `f old` unevaluated and forces it afterwards.
Every property makes its first update within the same ~100µs on its own tasty
thread, so a dozen updates chained into thunks that several threads evaluated
at once. Stack dumps of hung runs showed every test thread blocked on a black
hole inside `budgetStep`. With the `MVar`, 120 runs gave 0 hangs, against
34/120 before. Keep shared mutable state in these properties behind a lock that
is held while the new value is evaluated (docs-repo task
`fuzz-tier-blackhole-deadlock-at-property-start`).

It scales **down** as well as up, which is not what the design originally asked
for but is the more useful direction today: the draws that hang are the large
structured ones, so a reduced scale is how a verdict gets out of the
already-written oracles while the underlying bugs are drained. Measured on
`prop_Fuzz_GeneratorCoverage`: 0.01s at `0.02`, 0.89s at `0.25`, 10.6s at `1`.
Cost grows faster than the scale, since size and count both move.

`prop_Fuzz_GeneratorCoverage` tabulates the effective setting, so a nightly run
deep enough to be worth reading can be told apart from an ordinary one in its
own output.

The contract is pinned by the `Fuzz scaling` group in the **default** suite,
beside `Shrinker` and `Error channels`. A knob that silently read as 1 would
turn a nightly deep run into an ordinary one with nothing going red — the run
would simply pass, shallowly — so `parseFuzzScale` and `scaleFuzz` are split out
of `fuzzScale` to be testable without an environment.

There is no CI configuration in this repository, so the design's "CI-vs-nightly
split that actually invokes it" has nothing to attach to yet; the knob is the
half that can exist without one.

## The neural surface (milestone M3)

A neural draw is the corpus' `planEnum*` shape, generated:

```
neural nn :: (Symbol -> T)            -- optionally `of <MultiValue>`
main sym = let s = nn sym in if <observation of s> then _ else _
```

Three things make it different from every other draw.

**`main` takes an argument.** `TestFuzz.fuzzArgs` supplies it: `(0, seed)`, the
mock network's random mode, which produces a logit vector of exactly the
partition plan's width whatever that plan is -- so nothing here has to
recompute the plan. The seed is *derived from the declaration* rather than
drawn, because the declaration is the one part of a neural draw the shrinker
never touches: a seed that moved as the program minimized would let the failing
behaviour evaporate mid-shrink, which is the workflow the shrinker exists to
retire.

**The generated core is wrapped.** `tyOfTypedExpr` cannot recover a type for
the `sym` lambda or for the `ReadNN` (the network's target type lives in the
`Program`, not on the node), so everything that consumes a draw goes through
`ArbitrarySPLL.typedMainCore` instead of reading `main` directly. Without that
indirection every neural draw would report as `<unrecognised>` and, worse,
would silently stop shrinking. The shrinker reduces the core and rebuilds the
wrapper around each candidate; it never reduces the declaration, the read or
the binding, since those are what make the draw a neural draw at all.

**The `of` clause is a second oracle, for free.** A declaration over a purely
discrete target compiles two ways: with no `of` clause the reads go through
plan-guided lazy enumeration, and with `of _` the same declaration gets a
`DiscreteValues` tag and the support is materialized into an `IREnumSum`
instead. The two are one distribution computed by two engines and must agree
exactly. The corpus pins this with hand-written `planEnumRec*`/`*Materialized`
file pairs; `prop_Fuzz_NeuralMaterializedTwinAgrees` gets a fresh pair out of
every draw. `of _` over a target containing a `Float` is *not* such a pair:
`annotateEnumsProg` declines to tag a `MultiValue` with a continuous leaf, so
the twin would be the same compilation. `genNeuralTwinProgram` draws from the
discrete-only lattice for that reason.

Target types are narrower than `Ty`: `Float`, `Bool`, and tuples/`Either`s of
those (what `autoDeriveMultiValue` can produce a plan for), plus `Int` with an
explicit `of [0..k-1]` -- and, since milestone M4, any declared ADT that
auto-derives: not recursive (directly or mutually), fields of those same
shapes, plan at most six slots wide (`neuralADTs`). Of the pool that is `Hue`
(a three-way enumeration) and `Pt` (a record of a `Float` and a `Bool`).

The `Neural generator` group (default suite, beside `Shrinker`) pins the
machinery the properties depend on being right about: that a neural draw
validates, that its core type is still recoverable and so still shrinks, and
that shrinking never quietly turns a neural draw into an ordinary one.

## The arrow surface (task `fuzz-arrow-generator-coverage`)

The generator emits function *values* — a lambda bound, passed, selected by an
`if`, projected out of a tuple or list, or declared at the top level — and
applies them. Mechanism and productions: `api/test/ArbitrarySPLL.md` in the
internal-docs repo. What matters here is what it costs and what it found.

**It is deliberately one production slot, not three.** `genTypedExprIn` picks
with `oneof`, so anything added at a node dilutes everything else there
equally. At three slots the axis measurably cost the two properties that draw
a *pair* of programs — `prop_Fuzz_MixtureFollowsCombinationRules` and the
neural twin oracle — their power: both need two draws to reach a probability
function, so they see the square of that rate, and both stopped falsifying and
started giving up on their discard ratio. At one slot the rate of draws
reaching a probability function is 20–26% against a 31% pre-axis baseline, the
compile-crash rate is 52–54% against 51.5%, and a third of draws still carry a
function value.

**`Slow` was red before this and is red after it** (at the time; the failing
properties have since moved to `Aspirational`). Three full runs: 8 of the
25 `Fuzz` properties fail without the axis, then 9 and 7 with it. Read that as
"the same eight-ish properties, all of them falsifications of the already-filed
`fuzz-structured-type-bugs` / `fuzz-let-witness-bugs` / `fuzz-neural-plan-bugs`
families, plus or minus a seed" — **the count is not stable enough to carry an
argument**. Each property is bounded by a wall-clock budget rather than by a
draw count, so which ones get far enough to falsify moves between runs. The
one property that failed with the axis and not without it,
`prop_Fuzz_MixtureFollowsCombinationRules`, did not fail on the third run
either.

What the axis found, in one run each:

- The **curried-callee crash** (`toIRInference/Apply: chain name 'ast2' should
  resolve to a lambda, but resolved to … IfInfo …`), which is gap 1 of the
  already-filed `callee-normalize-curried-and-accessor-gaps` — an independent
  rediscovery of a known defect, which is the axis working as intended.
- A **new** crash with no function value in it at all:
  `main = 6 * (if Uniform < 0.5 then 1 else 0)` dies in `forceOp` at `-O2` and
  in the interpreter at `-O0`, because the `Int` multiplication inverse is
  written with a division that neither evaluator defines. Filed as
  `int-mult-inversion-divides-and-crashes`. The axis only changed which draw
  the search reached first.
- A **compile blowup** on a draw carrying function values, filed as
  `mixture-blowup-on-function-value-draws` — unminimized, seed-dependent (it
  reproduced in one run of two at the same commit), and not established to be
  caused by the function values rather than by the 19-comparison chain in the
  same draw.

The `Arrow generator` group (default suite, beside `Shrinker` and `Neural
generator`) pins the classifier every coverage bound is stated in terms of,
that a helper draw validates and applies its helper, and the one soundness
rule the shrinker has to respect here: a function value reduces to the
constant function as a whole and is never minimized from within, because
nothing at a bare lambda says what its parameter was bound at.

## Parameterised `main` (task `fuzz-parameterised-main-generation`)

`main x = e` is the conditional distribution `p(a | x)`, so
`genParamMainProgram` (one draw in six, taken from the plain share) draws a
`main` of one or two parameters at `genTyIn` types, never an arrow, with the
body generated in a scope holding exactly them. Half the draws carry a
signature `main :: T0 -> [T1 ->] R`. The corpus never writes one, but where the
body does not pin a parameter, the signature is the only place the drawn types
survive into the `Program`.

`ArbitrarySPLL.mainParamRTypes` gives the shrinker and the argument draws a
single answer to "what does `main` take". It reads the signature, or for an
unsigned draw what `RInfer` infers. An inferred type variable (a parameter that
is never read, or one read only through polymorphic nodes) is grounded at the
first of Float, Int, Bool under which the program still types with that
instance as a trial signature, so the compiler's own checker, class constraints
included, decides the instance.

Every property that runs `main` does it at the draw's argument tuples
(`TestFuzz.fuzzArgSets`): up to three distinct seeded draws of those types
(`argGen`). A nullary `main` has the one empty tuple, and a neural one its mock
envelope. The seed travels with the program as a `Draw = (Program, Int)`, and
`shrinkDraw` keeps it, so a shrink is queried at the same values as the draw it
came from. Declaration shrinks leave alone an ADT that `main` takes an argument
of, for the same reason. The invariants (`runInvariantCase`) share their
compiles across the tuples. Each tuple then gets its own sample from
`generate(x)` and its own `p(. | x)` at that `x`, so nothing is pooled across
tuples. A `Broken` verdict names the tuple it was found at. The crash
properties, `prop_Fuzz_AdmissionTotality` (`admissionCheckAt`) and
`prop_Fuzz_SamplingMatchesPDF` check every tuple. The per-case timeout grows by
one budget per extra tuple (`argsBudget`) and the property budget does not grow.

`prop_Fuzz_BackendsAgree` compares a program at one tuple `x` picked by its
seed. It also compares an off-support neighbour `x'` of `x`
(`prepareAgreementNeighbour`) at the samples drawn from `x`, so it asks
`p(a | x')` for `a ~ generate(x)`. That happens only where the neighbour is
still a value of the parameter's type (`valueOfType`): a nudged Float is one,
but the other arm of an `Either` usually is not.

Coverage: a `main arity` row (`0`, `neural`, `k (signed|unsigned)`), a
`parameterised main outcome` cross-tab and a `cover 8` floor. The invariants
property tabulates `main argument tuples checked`. The two pair-drawing
properties (`MixtureFollowsCombinationRules`, `NeuralMaterializedTwinAgrees`)
draw from `genTypedExpr` and `genNeuralTwinProgram`, which this production does
not touch, so their power is unchanged.

## ADTs and recursion (milestone M4)

Mechanism: `api/test/ArbitrarySPLL.md` in the internal-docs repo. In short,
`Ty` gained `TyADT`, and every program draw first draws a **declaration
context** (`genADTDecls`, task `fuzz-generate-adt-declarations`): each of the
fixed pool's four declarations with probability 1/3 (`Hue` an enumeration,
`Pt` a single-constructor record, `Mix` mixed arity, `Chain` recursive with
`depth 3` -- the corpus' ADT shapes, kept as a named seed set), plus zero to
three **generated** declarations. Those vary everything the pool fixes: names
(one in seven a name a target language claims -- `None`, `T`, `Module`,
`len`, `end` -- and sometimes a constructor spelled like its own type), one
to five constructors, nullary-only enumerations through four-field records,
field types (scalars, tuples/`Either`s/lists of them, other declared types,
lists of declared types, the type itself in one or several fields), and an
optional `depth N` on a self-recursive type. Every generated type's first
constructor holds only already-grounded types, so each has a finite leaf. The
declarations are checked by the validator before use, and the program
declares exactly the ones it uses. Constructors are generated at an ADT
target; field projections and constructor tests are eliminators open at any
target of a field's type, so ADT nodes reach far more draws than ADT targets
do -- about half of all draws declare one. A fourth program shape,
`genRecursiveProgram`, declares a recursive top-level function `loop`, in one
draw in six.

Three rules keep the new surface from manufacturing **false counterexamples**,
each pinned by the default-suite `ADT and recursion generator` group:

- **The internal read of a field of a multi-constructor type (`lv!`) only stands
  under its own constructor test** (`let v = e in if isLink v then lv! v else ...`),
  as a `case` makes it, and a list is only read behind its `isNull` test
  (`readCell`). The accessor `lv` itself is total and is applied to any value.
  Unguarded, either raises on a value of the other constructor. The shrinker is
  held to the same rule (`unguardedProjections`): on the first Aspirational
  run it had collapsed such an `if` onto its then-arm and minimized a crash
  down to `lv! Stop` -- the partial read's own error, not the bug it started from.
- **Recursion terminates by construction**: a counted shape, `loop k = if k < 1
  then b else <step calling loop (k - 1) at most once>`, and a geometric one
  whose every recursive call is the recursive field of a constructor
  (`Link x loop`, `cons x loop`), so each call consumes one constructor of the
  observation. The scalar geometric shape, `loop = if Uniform < p then 0 else
  loop`, is **deliberately not generated**: it samples fine but its probability
  function calls itself at the same point and never returns -- the open bug
  `unbounded-recursion-admitted-then-diverges` in the internal-docs repo, which
  the first Slow run of M4 re-found and minimized to exactly that program in
  seven draws. Re-finding a filed bug every run only spends the probability
  properties' budgets on timeouts.
- **The shrinker never touches a recursive declaration's skeleton**
  (`declShrinks`, `recursionSafe`): only its base and step shrink, and a step
  candidate is refused if it moves a call out of its productive position or
  changes the counted call's `k - 1`. Rewarded for keeping a timeout alive, the
  shrinker would otherwise walk straight into non-termination.

Since M4 the non-`main` declarations shrink too (a helper's body, a recursive
function's base and step), which is why the `Shrinker` group's size measure is
now the whole generated program rather than `main`'s core. Since
`fuzz-generate-adt-declarations` the ADT declarations shrink as well: a
constructor nothing builds, tests or reads a field of is dropped, and so is a
field nothing reads, together with that argument at every application of its
constructor. A candidate that leaves some type with no finite value is
refused, and a declaration nothing uses any more disappears. The size measure
counts one per declared type, constructor and field.

**The generator, recovery and shrinker share one declaration table.** It is
passed as an implicit parameter (`HasADTs`). Program-level entry points read
it from the program's own `adts`, and the expression-level exports
(`genTypedExpr`, `tyOfTypedExpr`, `shrinkTypedExpr`, `typedLeaves`, `genTy`)
run against the pool, so standalone-expression properties are unchanged.

**One shape the generator can build is switched off, because it re-finds a
filed bug** (the M4 rule for the diverging scalar recursion, above):

- **Mutually recursive pairs** (`generateMutualPairs = False`). A program
  using one does not finish compiling. `data A = A0 | A1 ab::B; data B = B0 |
  B1 ba::A` with `main = A0` hangs after RType
  inference (internal-docs `mutually-recursive-adt-hangs-compiler`; the first
  probe hit it 18 times in 1,500 draws). The pair generator stays and is
  pinned by `a mutually recursive pair validates, is mutual, and has finite
  leaves`.

Target-language names a backend breaks on go in `knownCollidingNames`, which
is empty. It held the constructors `Any` (whose `isAny` test shadowed the
runtimes' own) and `Base` (which redefined Julia's `Base` module) until
internal-docs `adt-constructor-name-shadows-runtime` escaped them; they were
found by `prop_Fuzz_BackendsAgree` in 3 of its first 6 runs, and a
deterministic sweep of every name in the generator's hazard lists, as a
constructor, a type and a field, through both backends found nothing else.

Measured over 200 draws at `fuzzSize = 12` when M4 landed, with the pool
only: 46.5% of draws declare an ADT, 10.5% have an ADT target, 16% contain a
recursive declaration (9% counted, 7% geometric). The default and `Slow`
tiers stayed green over six `Slow` `Fuzz` runs. Twelve
`TypedCompileNeverCrashes` runs found no ADT- or recursion-specific crash;
every message was one of the already-filed families.

With generated declarations (200 draws, 2026-10-06), 40% of draws declare an
ADT and 20.5% a generated one. Of the declared types, 65% have mixed arity, 20%
are records, 15% enumerations and 1% unit types. Features per declared type:
13% self-recursive, 13% a structured field, 12% a `depth`, 12% a
target-language name, 9% a constructor named like its type, 6.5% an ADT
field, 5% more than three constructors. Recursion through a list and several
recursive fields are each about 1%. The coverage property's `adt`, `adt shape`
and `adt feature` rows report these, with a floor of 10% on generated
declarations. Over 3,000 probe draws no new crash family appeared: the
`unionMultiValues` crashes and arrow-comparison crashes that remain are the
filed `fuzz-neural-plan-bugs` and `function-value-compared-in-probability-mode`.

## The admission contract (`prop_Fuzz_AdmissionTotality`)

Task `admission-totality-property` (phase P0 of design `pipeline-coherence`).
Every top-level function the modality engine admits must compile probability
and integrate functions that evaluate to a value or a refusal; every function
it refuses must still generate. The oracle is `src/SPLL/SanityCheck/Admission.hs`; the
contract and the bucket rules are in `docs/modality-and-admission.md`, "The admission contract".

What its first runs measured (2026-10-02, at `295003c` + this task): ~12% of
typed draws violate the contract, every one a compile- or run-time `error` in an
admitted function. Eleven families were already filed and are excepted by
message in `knownAdmissionCrashes`; nine more were not, and are filed as
`fuzz-admission-oracle-bugs` with known-issues pins
(`test/cases/known-issues/admission*`), plus one fixed outright (`OpMax`
constant folding, `enumerability/maxConstantOperands`). With those filed, about
one random-seed run in eight at the default 200 draws (~10s) still finds a new
family. The property lives in `Slow` regardless: by the tier rules a fuzz
failure on a fresh seed is a finding to file, not a regression, and this one
only ever fails on a family nobody has written down yet.

The integrate variant is evaluated too, which no other fuzz property does, and
one of the new families is only visible there (a `cdf` through a
projected-away draw, item 5).

Since task `admission-oracle-promised-variants-present` the property also
fails on a lattice over-promise (an admitted function whose variant the IR
compiler refused with a recorded reason) unless the reason matches an entry of
`knownOverPromises`. First measured 2026-10-08 over 1768 draws: 51% of admitted
inference evaluations were promised-absent, 45% values, 4% query-time
refusals, across seven refusal sites, all filed as `fuzz-admission-over-promises`.
The `over-promise shape` table splits them by refusal site and refused node.

## Backend agreement (`prop_Fuzz_BackendsAgree`)

Task `backend-agreement-fuzzing`. The interpreter is the reference semantics,
and the scalar Python and Julia backends must give the same `(prob, dim,
imposs)` wherever it answers. The property (Slow) draws batches of 60 programs
(`genTypedProgram`, with the neural and named-helper generators weighted up),
four batches a run, and for each program:

1. compiles it at the default config, dropping it if it has neither a
   probability function nor a normal or writeLogits body to compare (the run's
   `drawn program` table says why each was dropped);
2. draws three forward samples from the interpreter with a per-program seed,
   plus their `ANY`-holed variants (`anyHoles`: the whole point, and each tuple
   component or ADT field in turn) and off-support neighbours (`offSupport`: a
   nudged scalar, the other `Either` arm, a list grown by one), at most 12
   points;
3. keeps the points the interpreter answers at, for `probability` and, on
   wildcard-free points, `integrate`;
4. evaluates every top-level function's other two deterministic bodies, where
   it has them (task `backend-agreement-writelogits-and-normal-functions`):
   its normal-parameter function (`QNormal`, the `(mu, sigma)` of a Gaussian
   result) and its writeLogits function (`QWriteLogits`, the logit vector).
   `main` is evaluated at its own arguments (a neural `main`'s mock envelope);
   any other function at three seeded draws of its parameter types and their
   off-support neighbours, at most 6 argument tuples, and not at all when a
   parameter type has no value to draw (an arrow, a symbol). A writeLogits
   slot of a dead arm holds random noise (task `writelogits-dead-arm-nan`);
   the interpreter is run under two seeds and a slot that differs is not
   compared;
5. calls `main`'s generate function three times per backend (`QGen`, task
   `backend-agreement-generate-support`), each call under its own seed
   (`random.seed`, `Random.seed!`). A sample has no value to agree on, so the
   check is on support: the driver prints it as prefix tokens (`_ser`), the
   harness decodes them as `main`'s return type (`decodeSample`; a float where
   an `Int` is due, an unknown constructor or a runtime value with no
   `IRValue` form is a disagreement), and the interpreter's probability
   function must not call the decoded value impossible (`supportCheck`). A
   backend raising is a disagreement. The check is only asked where the
   interpreter can judge it: all of its own ten generate samples are
   renderable, and its probability function answers at each and calls none
   impossible. The interpreter not answering at a backend's sample is not a
   disagreement; the `generate sample (python|julia)` tables count each
   outcome. This is what reaches the generate-only lowerings (a let-bound
   draw read twice must stay one draw, the spill of a deep generate line).

All programs of a batch then go through **one** `python3` and **one** `julia
--compile=min` process (`test/BackendAgreement.hs` over `SPLL.TestKit.Runner.runModuleBatch`; a subprocess costs 70 ms /
470 ms against a ~1 ms compile). Each program loads into its own namespace (a
fresh `dict` for Python, its own `module ProgN` for Julia, N its position in the
batch and never derived from the program, since a batch can draw one program
twice), every load and every query sits in its own `try`, and results are
printed one line per query with `repr`, so one broken program reports against
itself only. A module that fails to load reports its load error (the driver's
`L` line) for every query, not the error each call then meets. A query point is
evaluated inside the program's namespace, since it names that program's ADT
classes. Python additionally bounds each query with a 10 s alarm; both
processes have a 300 s bound. Comparison: `probAgrees` on the probability
(`probTolerance`, relative above 1; NaN equals NaN, infinities exactly), exact
on dim and the flag. A body query's vector is compared slot by slot with
`probAgrees`, and its length exactly. A backend that raises, a module that fails to load, or
codegen throwing on the Haskell side, where the interpreter answered, is a
disagreement.

On failure the batch is first cut to single programs (one of them fails), and
only a single program is shrunk with `shrinkTypedProgram`. Without `julia` on
the PATH the property fails, unless `NEST_SKIP_JULIA=1` skips the arm (noted
on stderr and in the `julia arm` table), and then it checks interpreter vs
Python only.

**The batched arm** (task `backend-agreement-batched-arm`). Every compared
program also goes to the batched Python backend (`--batched`,
`pythonLibBatched.py`) when batched mode takes it, decided as the corpus
decides it: a `batched = True` compile, a `generateFunctionsBatched`
emission, and query points `End2EndTesting.batchSamples` can batch
(`prepareBatchedCase`). A refusal is not a disagreement; the run's
`batched eligibility of a compared program` table names it, normalised to its
kind (`batchedRefusalReason`). A Haskell-side crash of the batched emitter is
tabulated the same way (`batched codegen crashed: ...`) rather than failed:
crash-freedom of codegen is `prop_Fuzz_TypedCompileNeverCrashes`'s job, and
its known batched crashes (`no infix form for OpMod`/`OpIntDiv`) are filed
there. Only `probability` and `integrate` queries go through this arm (the
batched backend emits no normal or writeLogits bodies), and not the ones the
interpreter answers with a NaN (an exclusion from when `check_result` raised
on every NaN; it now raises only on an unmasked `poison()`). Each program's points of one
kind are **one** batched call, built as the batched fixture sweep builds them
(`End2EndTesting.batchSamples`): one float32 structure-of-arrays literal, or the host bucketing
wrapper when a point carries structure (an `ANY`, a list, an `Either`, an
ADT). All batch-eligible programs of a property batch run in one
torch-enabled Python process (`runBatchedPythonBatch`, a 20 s alarm per
call). The comparison is `answersAgree`, exact on dim and the flag, and
float32-aware where the literal is float32: an answer also agrees if it
matches the interpreter at the point rounded to float32 (`float32Point`).
A batched raise whose message names a filed family
(`knownBatchedFamilies`: message needle to ticket, empty today) is tabulated under `known
batched family` rather than failed, as `knownOverPromises` does for the
admission oracle; a wrong value always fails. A call that raises reports
every point in it, so one bad point fails its batch-mates too; a disagreement's minimal repro is a single point, as in
the `known-issues/batched*` pins. Without a torch-enabled Python the arm fails
the property, unless `NEST_SKIP_TORCH=1` skips it (noted on stderr and in the
`batched arm` table), the same rule as every other torch-dependent check.

Each run tabulates the IR constructs (`irConstructs`: `IRExpr` constructors,
`Operand`s, `UnaryOperand`s, `Builtin`s, density/cumulative leaves,
`ConTag`s, `Accessor`s) of the bodies it compared. The Slow unit test
`BackendAgreementCoverage` (`test/BackendCoverage.hs`) computes the same set over
a fixed-seed sample of the property's draws and over the corpus, and requires
the corpus-minus-fuzz difference to be exactly `fuzzCoverageExceptions`, the
generator's to-do list. (`SPLL.TestKit.Census.certifiedConstructs`, the IR
fuzz generator's reach, covers these too. It gated the corpus's per-program
Python and Julia checks until the live agreement sweep took every program, and
now only measures reach; `docs/testing.md`, "Impact analysis".) The corpus side counts every
probability, integrate, writeLogits and normal body (`deterministicBodies`);
the fuzz side counts the bodies the property evaluates (`comparedBodies`:
every group's inference bodies, and the normal and writeLogits bodies of the
functions it queried). Generate bodies are only support-checked, never
compared by value, and count on neither side. A random draw inside a
writeLogits body (the dead-arm noise, `IRSample`/`Sample:IRNormal`) is masked
rather than compared, so the fuzz side drops it (`maskedConstruct`) and the
exception list names it.

The batched arm has its own census, the second case of
`BackendAgreementCoverage`: over the corpus programs (`slow` ones included bar
`slowForCompileCost`),
compiled with `batched = True` (so after the select pass), the constructs of
their probability and integrate bodies, against the batched-compiled bodies of
the sample's batch-eligible draws (`batchedComparedBodies`). The difference
must be exactly `batchedFuzzCoverageExceptions`; the IR generator's batched
arm (`IRFuzz.irGeneratorBatchedConstructs`) counts on the fuzz side too. The
third case holds `SPLL.TestKit.Census.batchedCertifiedConstructs` equal to what the
two arms reach together. It is a measure of the arms' reach and gates nothing
(the corpus's batched values are the live agreement sweep's, `docs/testing.md`,
"Impact analysis"). The batched gradient, generate-density, dense and topK
checks compare nothing either arm runs. Each
run tabulates the batched arm's constructs too (`IR construct in a
batched-compared body`).

Measured when it landed: a run takes ~10-15 s, compares ~150 of its 240
programs at ~1100 queries, and the corpus uses 59 constructs in inference
bodies of which the sample covers 54. With writeLogits and normal bodies
added (2026-10-09), a run compares ~140 programs at ~1200 queries, of them
~50-80 writeLogits and a handful of normal queries (the `body kind` table),
and the corpus uses 62 constructs of which the sample covers 54; the two new
ones are the masked dead-arm draw. Of the first 15 runs, 5 found a
disagreement; the families are filed (see the task doc in the docs repo). With generate added
(2026-10-13), a run asks ~280-290 generate queries per backend, and in three
runs 99-100% of the samples were judged in support (the rest: the interpreter
raised at the sample); none disagreed. A generate query is only asked where
the interpreter's ten reference draws all succeeded, which a partial
destructor on a rarely taken arm slips past (a field of the other constructor on a
12% arm). A backend that raises there (Julia) or returns an undecodable
sample (Python's `None`) is excused when 1000 further interpreter draws
also fail (`BackendAgreement.interpreterGenerateFails`); an off-support
sample that decodes is still a disagreement.

## IR-level backend agreement (`prop_Fuzz_IRBackendsAgree`)

Design `ir-fuzz-generator`, milestones M1 to M4 (`nest-ir/testkit/SPLL/TestKit/IRFuzz.hs`).
The property itself is in the IR suite, `nest-ir/test/TestIRBackendsAgree.hs`
(`nest-ir-test`, group `Slow.Fuzz`, under `NEST_SLOW_TESTS=1`), with the
same budgets as `TestFuzz` (`SPLL.TestKit.FuzzBudget`). Select it with
`NEST_SLOW_TESTS=1 stack test nest-ir:test:nest-ir-test --ta '-p /prop_Fuzz_IRBackendsAgree/'`. Where
`prop_Fuzz_BackendsAgree` reaches the backends only through IR the compiler
emits, this property draws `IREnv`s directly, within the IR type contract
(`SPLL.IRTypeCheck`), so a construct is checked because it has a production.

- **A value case** (M1) is one group `main` whose normal or writeLogits body is a plain
  value expression over zero to three parameters and up to two top-level
  constants, with four argument vectors. Types: `Bool`, `Int`, `Float`, `()`,
  lists, tuples, `Either`, rank-1 tensors, the case's ADT, and theta trees as
  accessor operands only; inside bodies also function types. Values lean on
  boundaries: 0, -0, the infinities, NaN, 1e300, the smallest subnormal, the
  empty list. Ints stay small, and `OpIntDiv`/`OpMod` are drawn only in the
  guarded shape the compiler emits (the preconditions are listed at
  `IRTypeCheck.inferExpr`). Value preconditions of the builtins are kept the
  same way: a tensor or list index in range, a categorical index's uniform in
  [0, 1) and its weights finite and non-negative. No production:
  rank > 1 and axis > 0 (neither text backend emits them),
  symbol constants (no text backend renders one), function-typed parameters
  or results of `main`; `IRFuzz.noProduction` records why.
- **Builtins, ADTs and function groups** (M3). Every `Builtin` has a
  production at value level (`BZip` at every operator but `OpIntDiv`/`OpMod`),
  as do the standard library's `indexOf`, `listProd` and `listConcat`. A
  case may declare one ADT, built by its constructor functions, read by its
  accessors under its constructor tests, and passed and returned. Before its
  body a case draws up to three helper groups (`IRFuzz.Helper`), normal
  functions the body and later helpers call: plain ones, whose parameters
  and results may be function types (closures passed and returned, partial
  applications, a nullary helper referenced as a value), and recursive ones on
  a strictly decreasing measure (an `Int` countdown capped at both ends, a
  list's tail, a mutually recursive pair). Since `PResult` operands are value
  expressions, the builtins are drawn inside every semiring's bodies too.
- **A `PResult` case** (M2, half the draws) is a probability or integrate
  body returning a packed `PResult`. It is drawn as a plan, a tree of
  `SPLL.Semiring` combinator names (`density`, `indicatorP`, `prodP`, `mixP`,
  `mixSubP`, `guardP`, `scaleCoV`, `anySafeShared`, `closeResult`,
  `enumSumP`, `enumMixP`, `sumAllSR`, `measureDiffSR`, `complementWhen`, ...),
  whose leaves' operands are value expressions. The plan is built by those
  combinators in a drawn semiring: linear or log-space sum-product, or one of
  the max-product instances. So log space, max-product, dims and the
  impossibility flag are covered without compiling through those configs.
  Half the bodies have their branch count stripped by the compiler's own
  `stripBranchCount`, so both result layouts are drawn.
- **A generate case** (M4, a fifth of the draws) is a value body that may
  draw: `IRSample` is a float production everywhere in it, leaves included,
  a coin flip (`rand < p`) a boolean one, and a categorical index may take a
  drawn uniform. So draws are let-bound and read twice, sit in `if` arms, in
  lambdas a map applies, in recursion. Half its helpers are generate
  functions (`<name>_gen`, which may draw); a normal helper may not draw nor
  call one. **Judged by replay:** each case carries a stream of uniforms and
  normals (`icDraws`), the drivers replace the program's `rand()`/`randn()`
  by reads of it and report the sample with the number of draws taken, and
  the interpreter replays the same stream (`IRInterpreter.generateReplay`).
  The backend must answer the interpreter's sample and count: its own draws
  witness that the sample lies in the body's support, and a re-evaluated
  let-bound draw shows as a different count or value. This is stricter than
  support (an evaluation order that differs but samples the same
  distribution disagrees; two such orders are filed as decisions), and it
  makes a generate body comparable like a deterministic one.
- **The batched arm** (M4). A `PResult` case is put through
  `IRSelectPass.selectPassEnv` and `generateFunctionsBatched`, so the batched
  backend sees select-shaped IR (drawn selects and ones the pass made) without
  the compiler's batched admission, and called on a float64 batch of its
  first parameter, the others broadcast. A refusal is tabulated by reason. A
  genuine NaN result is returned and compared as a value (`check_result`
  raises only on an unmasked `poison()`, recognised by its NaN payload); when
  a whole batch raises, each point is called alone. A case with a drawn select whose arm may raise is skipped
  (both arms of a select are evaluated; the precondition is stated at
  `IRTypeCheck.inferExpr`). The arm runs in one long-lived torch process per
  test process, so torch is imported once. No torch fails the property
  unless `NEST_SKIP_TORCH=1`.
  No `julia` fails it too, unless `NEST_SKIP_JULIA=1`.
- **Oracle.** The interpreter answers each query with a value, a program
  raise (a partial destructor outside its domain, an `IRError`), or a
  refusal (anything else). A backend must answer the value (floats by
  `probAgrees` plus the sign of a zero; Python's int at a float slot is
  accepted numerically and tabulated) or raise where the interpreter raises.
  A refusal is not compared. It is tabulated by reason, and a reason not in
  `IRFuzz.knownRefusals` fails the property.
- **Filed families.** `IRFuzz.knownDisagreements` lists each known
  disagreement family with its docs-repo ticket. A family is recognised by
  the backend's answer, or, more exactly, *as if*: a rewrite of the case into
  the backend's semantics for the one construct (short-circuit `&&`/`||`,
  Python's or Julia's `max`, ...) under which the interpreter answers what the
  backend did. Each entry, and each filed refusal, carries a minimal repro,
  and the default-tier group `IR fuzz generator` checks that every repro
  still reproduces on exactly its backends. A fixed bug fails that check, so
  its entry cannot outlive it.
- **Shrinking** cuts a batch to single cases, then to one argument vector,
  then drops helpers, then replaces body nodes (of `main` and of each helper)
  by children, keeping only candidates the checker accepts at the drawn
  type.
- **Budget:** 20 batches of 60 cases, ~50 s (one `python3` and one `julia`
  process per batch, and the shared torch worker). `NEST_IRFUZZ_EXPLORE=<file>` appends every unfiled
  disagreement and refusal to the file and passes, for surveying a new
  production's findings in bulk.
- The default tier also checks that drawn cases and shrink candidates
  type-check, and that a fixed-seed sample reaches every `Operand`,
  `UnaryOperand`, `Accessor` and drawn `IRExpr` constructor, and every
  density and cumulative leaf; that a fixed-seed sample of plans reaches
  every combinator in every semiring; that both `PResult` bodies, both
  layouts and every semiring's reduction are drawn; that every `Builtin` (at
  every operator it is drawn with), every helper shape, closures passed and
  returned, and the ADT constructions are reached; that the list and
  tensor builtins are reached inside `PResult` bodies of every semiring;
  that both sampling primitives and the places draws sit in (let-bound and
  read twice, in a lambda, a map's function, an `if` arm, a recursive
  generate helper, a categorical index) are reached; and that drawn selects
  and select-pass selects reach the batched backend.
- **Census** (Slow, `Slow.IRGeneratorCoverage` in `test/BackendCoverage.hs`):
  the constructs every body of the corpus (generate included, since M4)
  compiles to under any corpus config (default, log space, budget 0 in both
  spaces, branch counts, topK in both spaces, `-O0`) that the generator's
  fixed-seed sample does not reach must be exactly
  `BackendCoverage.irGeneratorDeferred`, which is empty since M4 (the config list is `generatorGuardConfigs`, a guard only; the per-program census no longer takes it, M5). The same
  sweep holds `SPLL.TestKit.Census.certifiedConstructs`, which gated impact
  analysis's per-program Python and Julia checks until the live agreement sweep
  replaced them, exactly equal to the
  generator's reach, the sampling primitives included since M4.

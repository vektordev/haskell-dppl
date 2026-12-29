# Enumeration, materialization and tensors

Discrete enumeration in IRCompiler: what gets enumerated, how its cost is bounded, and the tensor IR it is built in.

## Enumerated branches are compiled forward, and that premise is checked

`toIREnumerate` compiles the condition and both arms of an enumerated
conditional with `toIRGenerate` and compares the result against the sample. That
is exact only while the operand is **deterministic given the enumerated
latents** — the premise its own fallback equation states. Where the premise
failed, the same code emitted a fresh random draw compared against the query
value: a "probability" returning a different number on every call with the same
argument, with no crash and no diagnostic on the Python and Julia backends.

The reachable shape is unbounded self-recursion with no decreasing argument
(`main = let a = genA in let b = genB in if a == b then a else main` — resample
and retry on disagreement), which spliced `main_gen()` into `main_prob`.
`dice.ppl`-style recursion is unaffected: it recurses on `x + (-1.0)`, which
statically decreases.

`requireDeterministicUnderEnum` checks each generated operand and refuses at
compile time, naming the generator it would have called — matching the sibling
witness-construction failures, which fail loudly. Since task
`enum-let-latent-gates-fresh-draw` it refuses **only a draw through a function
on a call cycle** (`CompilerMetadata.cyclicGenNames`, over-approximated like
`ModalityInfer.summaries`'s call graph, so any recursive callee counts, not just
one reaching back into the function being compiled). Every other fresh draw
under an enumeration — a primitive, a neural read, a call into a non-recursive
helper — is handed by `forwardOrInfer` to `toIRInference` with the enclosing
enumerated variables retyped `Deterministic` (`reinferRecovered` over
`recoveredVars`), the same step the over-budget nested application already
took. That fixed the false refusal of the canonical noisy observation of a
shared latent, `draw b = Uniform < 0.5 in (b, if b then Uniform < 0.9 else
Uniform < 0.1)` (`test/cases/let-bindings/enumLetGatesFreshDraw*`), plus three
fuzz-found known issues now in the corpus (`enumNeuralBoolGatesFreshDraw`,
`enumNeuralDeadBranchFreshDraw`, `enumDeadLetFreshDrawTuple`).

Delegation has one catch: a delegated body can be a density, and whether it is
one is a *runtime* fact (`(x, Uniform)` is a mass exactly when the query puts
`ANY` in the second slot; topK makes the dim a runtime choice too). So the
enumerated sums over a `draw` keep their terms' dims: where the body's dim is
not literally 0 they sum with `Semiring.enumMinDimP`, the enumerated form of
the mixture rule (impossible terms dropped, the lowest possible dim wins, only
terms at that dim summed; `docs/semiring-presult-internals.md`). `draw b =
Uniform < 0.5 in if b then Normal else 3.0` is then the mass 0.5 at 3.0 and the
density 0.5·φ(x) elsewhere (task `enumerated-sum-over-density-body`, corpus
`let-bindings/enumLetGatesFresh{Density,MixedDim,TupleDims}`). That needs a
static bound on the dims (`IRCompiler.Enumerate.floatLeafBound`); under a sum whose body
type has none (a list of reals), `CompilerMetadata.dimAwareEnum` is off and the
delegated probability keeps a run-time guard: a possible result with a non-zero
dim raises "met a continuous density" rather than being summed as a mass. The
guard is also omitted for a cumulative result and for a result type with no
`Float` leaf.

The refusal of a draw through a function on a call cycle stays. Solving the
fixed point algebraically (the marginal *is* closed-form for the resample-and-
retry program) was declined: it
would make "does my program infer?" unpredictable from the source. The refusal
is an absent probability/integrate variant with a recorded reason (see "A
static refusal is an absent variant" in `modality-and-admission.md`), so `generate` still works.

One shape on a call cycle is delegated after all: a recursive call that is a
constructor field, reached from the operand only through `if` arms, `let`
bodies and constructor fields (`draw z = Uniform > 0.5 in if z then [] else
Normal : main`; `IRCompiler.Enumerate.constructorGuardedRecursion`). Delegated,
the constructor is measured by its field inverses, so the call is measured at a
strict substructure of the query and the recursion ends with the value. It
needs the delegated result to be exact (no run-time density guard above), so a
list of reals stays refused until that guard goes (task
`enumerated-sum-over-list-of-reals-density-raises`; corpus
`data-structures/drawnCoinRecursive{IntList,AdtTree}`,
`enumeratedDrawBesideRecursiveCall`; known-issues `drawnCoinGaussList`).

The purity verdict is the optimizer's own `isPureGiven` (an `IRSample`, or a
`_gen` reference not proven deterministic), told which generators are
deterministic by `CompilerMetadata.detGenNames` — built once per compile from
`Typing/Determinism.functionSummaries`. `isEffectfulVar` alone is a name test
that calls *every* `_gen` reference random, and an enumerated inference body is
written almost entirely in terms of deterministic helper calls, so a name test
would refuse the whole corpus.

Two things this is **not**. It is the local guard for the enumeration path only;
the central "no `generate` call in any probability-mode body" invariant is the
docs-repo investigation `generate-backed-inference-sweep`. And it needed a
soundness fix in `Determinism` first: a *nullary* top-level function is
referenced as a bare `Var` with no `Apply` node, so `genA` in `let a = genA`
fell through to the unbound-name `True` default and a whole random draw was
reported as a known anchor. `detExpr`'s `Var` rule now consults the call-graph
summary, which can only move `True → False` and so under-approximates in the
direction the module already documents as safe.

The same premise decides how a nested `draw` is compiled. One whose value is
`Deterministic` once the enclosing loop variables read as points (`draw s = if
x > y then x else y` inside the loops over `x` and `y`) is bound to its forward
value in each cell (`IRCompiler.Enumerate.forwardBinding`), as its `define`
spelling is, rather than enumerated over its own domain against an indicator
measure: that loop multiplied every query's cells by `|dom(s)|` (task
`deterministic-draw-enumerated-over-its-domain`; corpus
`enumerability/drawOf{Deterministic,Random}IfOverEnumerated`). A draw whose
value still reads fresh randomness (`if x > y then readDigit c else y`) is
enumerated as before.

## Enumerability across a function call

`SPLL.Analysis.annotateEnumsProg` derives a node's `DiscreteValues` tag from
its shape (`Constant`, `InjF` via `propagateValues`, `IfThenElse` as the union
of its arms). An arrow-typed function cannot carry one fixed tag in the
environment -- what its result enumerates over depends on what its argument
enumerates over -- so `applyTags` computes the tag **per call site**: it
resolves the application's head to a lambda (a literal one, or a top-level
function looked up in the raw function environment), binds the argument's tags
to the parameter, and re-annotates the callee's body under that environment.
`f x ++ f y` then selects the same enumerate clause the hand-inlined body does.
The directly-applied-lambda (`let`) case likewise binds the parameter before
annotating the body, so a `let`-bound enumerable is visible inside it.

A **curried spine** `f a b` is tagged the same way, binding every argument to
its parameter (task `shared-enumerated-latent-loses-per-slot-factorization`).
It used to be refused, because **this pass runs before ModalityInfer, so every
`pType` still reads `NotSetYet` here** and it cannot tell which argument is
random. IRCompiler decides that instead: a conditional top-level function
applied to arguments that are all deterministic -- once the enclosing
enumerated latents are fixed (`reinferRecovered` over `recoveredVars`) -- except
a random enumerable *last* one is compiled by `enumerateCurriedArgument`, which
loops over that argument's domain exactly as `enumerateAppliedLambda` loops
over a `let`'s. A random enumerable *leading* argument, when it is the call's
only random argument, is enumerated the same way (`leadingEnumerableArgument`:
the loop body is the call with that position fixed) wherever the binding path
(`leadingArgBinding`) refuses. For the probability variant this makes the two
spellings agree on the values tested (`walk (trans fog) (n - 1)` and
`walk (n - 1) (trans fog)`, corpus `leadingRandomStateMarkovChain`,
`leadingRandomArgumentCurried`). The two spellings are **not** equivalent in
general:

- the cumulative variant has no leading-argument enumeration, so
  `g (Uniform < 0.3) 5` refuses a CDF that `g 5 (Uniform < 0.3)` answers;
- the leading enumeration is a last-resort retry outside the engine list, so
  for a leading argument enumeration is tried last, where for a last argument
  it is tried first. Nested leading calls retry at every level and compile in
  exponential time, while the trailing spelling compiles in linear time;
- batched mode refuses some trailing spellings that it compiles in the leading
  order.

Docs-repo tasks `leading-argument-enumeration-as-binding-engine` and
`nested-leading-random-argument-compile-exponential`. Several random
arguments, or one without a finite domain, have only the binding path
(`witness-inversion-engines.md`); and `enumerateAppliedLambda` measures its bound value with the enclosing
latents fixed, which is what `draw v = contrib u 1` (u enumerated outside,
`sharedLatentNestedLet`) needs once `contrib u 1` carries a tag. Before, even
`match Red (readC s)` had no probability path ("set-valued witness
construction failed"), while `match (readC s)` did. Corpus:
`curriedHelperEnumArg`, `sharedLatentPerSlot`.

Two refusals remain, each answering "no tag":

- **Recursion.** A function already being looked through is refused; unrolling
  has no termination story and the enclosing tag fixpoint would not converge.
  The exception is a call whose arguments are all **closed constants**
  (`rollout 3`, and inside it `rollout (3 - 1)`): `applyTags` substitutes the
  constants for the parameters and annotates the body without marking the
  function visited, and inside such an unrolled body a closed-constant
  condition selects its arm (`liveArm`), so the base case ends the unrolling.
  A `let` (`draw`) of a closed constant counts as the constant it binds: in
  an unrolled body it is substituted, and elsewhere its body is annotated
  with the constant substituted and the tags carried back onto the body as
  written (`carryDiscreteTags`), so `draw k = 3 in len (rollout k)` and
  `rollout (draw d = 1 in k - d)` unroll like their literal forms (task
  `draw-intro-around-recursive-callee-argument-floored`).
  `unrollFuel` (64) bounds the total number of unrolled calls. A callee with
  one call that can lead back into it unrolls as a chain, 64 calls deep; one
  with `r > 1` such calls (`recursiveCallCount`) unrolls as a tree whose
  calls each get `(fuel - 1) div r`, so a two-call recursion reaches about six
  levels and `fib 30` costs a few dozen annotations, not 2^30. Past the fuel a
  call falls back to the ordinary look-through. This is what gives
  `len (rollout 3)` an enumerable argument (task
  `recursive-consumer-of-recursive-random-list-refused`; corpus
  `data-structures/recursive{LengthOfRecursiveList,CountOfRecursiveBoolList}`)
  and `cnt 2 > cnt 1` two enumerable operands for a count that recurses in
  both arms of a random condition (task
  `comparison-of-two-recursive-counts-refused`; corpus
  `enumerability/recursive{,List}CountComparison`, known-issues
  `countVersusCountBeyondUnrollRefused` past the fuel).
- **An empty propagated domain.** No values at all is an *absence* of a domain,
  not an empty one; tagging it would make downstream inference sum over nothing
  and report probability zero.

The recursion refusal is decided **from shape before any value is forced**
(`definitelyUntagged`, task `plan-fold-mutual-recursion-blowup`). Knowing
whether an `InjF` is tagged otherwise costs its whole propagation, and a fold
written as mutual recursion (`evenSum`/`oddSum`) only meets its refused call
one look-through deeper, after `evenSum`'s body has propagated `rest` over the
entire `of` domain. That cost 2.5x the allocation and OOM-ed at barcode depth 7
for a verdict of "untagged". `InjF`/`IfThenElse` now check whether any operand
provably gets no tag, mirroring `discretesTags`/`applyTags` without reading
tags, and short-circuit to `Nothing`. The computed tags are unchanged, and all
425 corpus programs emit byte-identical Python. Pinned by `Internals`'
`enum annotation refutes a recursive fold without forcing its argument` (the
order, with a poisoned argument, plus corpus-wide soundness of the shape
check).

Enumerating an ADT domain through an **internal field read or constructor test** is
partial -- `b1!`, the read a `case` makes, has nothing to say about an `A`, and
`implicitFunctionImpl`
answers that with an `error`, not a `Left`. `propagateValues` asks
`implicitFunctionApplicable` first and drops the tuples the function is
undefined on, so such a read's enumerated domain is its own constructor's
values rather than a compiler crash. (The accessor `b1` is total and answers
`Nothing` there.) Before applied helpers were tagged, a
multi-constructor domain never reached an accessor at compile time.

Corpus: `applyEnum*` (the four shapes plus the no-application control) and
`clevrEqualLargeMetalSphereSplit` (one neural read per object, contributions
summed through a shared helper -- the split sibling of
`clevrEqualLargeMetalSphereNatural`, which reads the whole scene at once).

A **non-conditional** helper (`bump x = x ++ 1`, no `if`) now compiles where it
used to be rejected, but its emitted probability function is generate-backed
and therefore not a probability function at all -- a pre-existing defect
reachable at HEAD by `bump coin ++ 1`, tracked by the docs-repo investigation
`generate-backed-inference-sweep`, not by the tag.

### A function a higher-order builtin applies

`map f qs`, where `f` reads a draw (`draw h = .. in map (\q -> pickField q h)
qs`), is the one draw shared by every element. Three rules, each read off the
`map` node or the operands' modalities and never off how `f` is spelled (a
lambda literal, `add h`, a `define`-bound or parameter-bound function, an
`if` choosing one), make it enumerated (task
`map-lambda-over-shared-draw-refused`):

- **A higher-order `InjF` is a case split** (`Analysis.isConditionalWith`),
  as its recursive definition `case xs of { [] -> []; h : t -> f h : .. }`
  is, so the enclosing binding takes the enumeration engine.
- **ModalityInfer types the function operand as its application**
  (`appliedGround`): a closure's outer law is `Exact` even when its body
  reads a random local, and `map` over it was typed `Deterministic`.
- **Draw sinking does not move a binding into a function-valued operand**:
  it would become part of a closure, which no engine enumerates.

In each enumerated world `f` is then a point, and the `InjF` probability
clause compares the forward `map` against the query when every operand is
deterministic. Elementwise inversion through `f`'s inverse remains for a
deterministic `f` over a random list; a random `f` there, or an `f` forward
chaining cannot invert, is a refusal (`createHOInverse`), not a crash. A
deterministic `f` is a point where `map` is inverted, so every local its body
reads without binding it (a captured parameter or enumerated draw, a partial
application's bound argument) seeds forward chaining as known
(`toInvExprMaybeKnowing`) and is bound to its value at the call
(`materializeKnown`, as an anchor is). A partial application's body has no
per-call copy of its clauses, so it is read as written, its seeds resolved
under the call's tag. Forward chaining itself carries only a higher-order
`InjF`'s forward clause: its inverse reads `f^-1`, which only
`createHOInverse` builds. The spellings are checked against each other in
`RewriteInvariance.MapFunctionSpellings`.

## Stacked draws are sunk into their operands

IRCompiler enumerates a `draw`-bound discrete variable over the whole body of
its binding, so stacked draws enumerate as their **joint**, even where the body
factorizes. The CLEVR "exist with a predicate input" shape --
`draw c = readQ q in draw o1 = readAttrs s1 in ... in (match c o1) ++ ...` --
nested loops over `c` and every `o_i`, `8 * 97^N` terms, and did not finish one
call at three slots.

`SPLL.DrawSinking` (between enum annotation and forward chaining, since it needs
the `DiscreteValues` tags; a rewritten program is annotated again) moves each
enumerable, possibly-random `draw` down to the one `InjF` operand that reads
it: past directly nested bindings that don't read it, and into an operand when
some *other* operand may be random. Next to literal siblings only, it does not
stop there (that buys nothing) but keeps going if that reaches a deeper operand
where it does pay: `[True, (if x2 t then x3 t else False), ..]`, which is also
what a masked slot leaves behind in a per-mask variant (task
`compositional-answers-enumerate-heard-jointly`). That leaves `draw c` around
`(draw o1 = .. in match c o1) ++ ...`, which is the per-slot form. Sound for
eager draws: the binding is still evaluated at most once and every use of the
name stays under it; nothing is ever moved under a non-binding `Lambda`, into an
`if` arm, or into a function argument. A binding that ends up as `draw x = e in
x` is replaced by `e`. A binding read only by the *value* of a directly nested
binding (`draw x = e in draw y = v2 in b`, `b` not reading `x`) moves into `v2`.

**Product reads are split per field first** (task
`draw-product-read-enumerated-jointly`). `draw t = see img in Face (tells ..
(x0 t)) .. (tells .. (xJ t))` with `see` a neural read of a single-constructor
ADT is a product over its fields (AutoNeural's `ADTPlan`, one logit block per
field, no flag), so when the body reads `t` only through field accessors of
discrete fields, `splitProductDraw` rewrites it to `draw t_x0 = x0 (see img) in
.. draw t_xJ = xJ (see img) in ..` (a non-variable read argument is bound once
first) and the per-field draws then sink: `2J` terms instead of `2^J`, which
was refused past the dense budget at `J = 14`. A field read by several
operands keeps one shared draw above them. Not split: multi-constructor reads
(the constructor couples the fields), bodies using `t` whole (`isFace t`), and
reads none of whose per-field draws would then reach an operand of its own
and that read every field (nothing to gain, and the plan engine's accessor
descent handles the single draw: `planEnumInlineADT` at budget 0). A neural
read with a field the body never reads is split anyway, so the unread fields
are not enumerated: a per-class mask factor (`observation-masks.md`) prunes
every other class's slots and was walking the whole record, `2^(2N)` worlds
for two fields (task `any-slots-keep-fields-shared-in-answer-group`). Each field's read calls the network
again, as the `define` spelling always has: `J` calls per evaluation instead of
one (follow-up `repeated-neural-read-not-shared`). Pinned by
`Internals.drawProductReadFactorizesPerField` (cost),
`Internals.productReadSplitConditions` (each condition) and the
`neural/drawProductRead*` / `drawMultiConstructorReadStaysJoint` corpus pairs.
Fields read together are not split past the dense budget (task
`cross-slot-scene-edit-third-slot-query-enumerates-pair`): per-field draws
left stacked over one body once they have sunk (`jointGroups`, factorized only
by a constructor's operand groups) become nested loops, each within the budget
while their joint is not, where the read unsplit is over it and takes the plan
engine. So the fields of such a group of two or more, with a joint domain over
`materializationCardinality`, keep one draw of the whole read and only the
other fields are split off; with none left, the read is not split. A third, pass-through object beside a swapped pair
of CLEVR objects (`193^2` worlds a query) is the case
(`neural/crossSlotIntFieldSwapPassThroughSlot`).

**A drawn constructor application is split the same way** (task
`draw-bound-scene-intermediate-loses-probability`). An edit chain through a
draw-bound intermediate, `draw s1 = Scene (edit (o1 s0)) .. (edit (oN s0)) in
Scene (edit (o1 s1)) ..`, enumerated `s1` over its joint domain (`3^10` for a
two-colour object, `97^3` for a CLEVR one), was refused past the budget and
compiled generate only. A constructor application `C a1 .. an`, of any ADT, is
a product given what its arguments read: the constructor is fixed, and each
`a_i` is evaluated once either way. So when the body reads it only through
that constructor's field accessors, `splitProductDraw` binds `draw s1_oi = a_i`
per field read (no argument binding, no repeated read), and both chains sink
per slot: `3*3` terms a slot, the ten-slot CLEVR chain compiling in 2.5 s.
Not split: a body using the value whole, an accessor of another constructor,
and literal arguments (`mayBeRandom`; nothing is drawn). Binding nodes built by
the pass now carry their body's tags, so a binding sunk into an argument does
not make that argument look non-enumerable to the split or sink that follows.
Pinned by `neural/drawBoundSceneIntermediate` and the constructor cases of
`Internals.productReadSplitConditions`. The reservoir-sampled pick from the
same experiment is a Markov chain over a draw-bound count and pick, not a
product, and stays refused (`known-issues/reservoirPickOverProductReadRefused`,
docs task `reservoir-pick-over-product-read-refused`).

**Draws that stay above a constructor are summed per independent group**
(task `answer-record-shared-fields-enumerated-jointly`). A field read by two
operands sinks into neither, so a record of answers over one read, `Ans (a1 f)
(b1 f) (a1 f && b1 f) (a2 f) ..`, left every such field above the whole
constructor and enumerated them jointly (`2^(2N)` worlds at `N` groups; 380 KB
of Python at `N = 6`, past 6 GB at 7). IRCompiler's `drawStack` recognises a
stack of enumerable draws directly over a field constructor and partitions the
operands into groups linked by the draws they read (transitively through the
draws' values, and through any random enclosing local); with two groups or
more, `factoredDrawStack` takes the product over the groups of each group's own
nested sum (`enumerateBinding`, the body-parametric core of
`enumerateAppliedLambda`), in both the probability and the CDF variant. A draw
no operand reads declines it. DrawSinking takes the per-field split when the
body is such a constructor with two groups or more (`splitsIntoGroups`), even
though no field then sinks. Within a group the cost is still exponential in its
shared fields, and an `ANY` slot still keeps its fields in the group. Pinned by
`Internals.recordSharedFieldGroupsCodeSizePolynomial` and the
`neural/recordSharedFieldGroups{,Noisy}` corpus pairs.

**A conjunction of clauses that share draws in a cycle is summed by variable
elimination** (task `grid-constraint-network-enumerated-jointly`). A 3x3 grid
of 10-way reads whose rows and columns must each be all different puts every
read in two clauses, so sinking leaves most of them above the conjunction and
the loops nest nine deep: about `10^9` terms per call, more than ten minutes.
IRCompiler's `constraintNet` recognises a Boolean tree of `&&` whose inner
nodes carry enumerable draws (wherever sinking left them) and whose leaves are
clauses deterministic given the draws (re-inferred with the draws pinned); no
draw may read another or a random enclosing local, the binder names must be
unique and not captured, and the clauses must not be holes. It is taken only
when the clause/draw incidence graph has a cycle (acyclic networks are what
sinking already factorises) and the elimination costs under a quarter of the
joint enumeration, and declined under topK, branch counting and max-product
(below). `compileConstraintNet` then emits, per draw, its domain and its
measure as a rank-1 tensor; per elimination (greedy, smallest table first,
`eliminationOrder`), a table over the draws the eliminated one shares a factor
with, built as nested `BMap`s over `BIota` positions whose innermost body sums
the eliminated draw, its clauses guarding the product of its measure and the
tables read at those positions. The tables are tensors of tensors, read by
chained `BIndex`; the clauses read the draws by name, bound from their
positions. `P(True)` is the last table; `P(False)` is the product of the draws'
totals minus it (`measureDiffSR`, exact sums only, hence the declines), and
`ANY` is the total. Measured on the 3x3 grid (scalar Python): 0.3 s per call
with float probabilities; 9 s with `[128]` torch vectors, 24 s batched, whose
kernel per table entry is still one small torch op (a real `[10^k, B]` table
would be einsum speed). The batched backend reads a `BIota` binder and a
constant domain at it as structure, and `tensor_index`/`tensor_sum` take a
Python element as it stands rather than stacking the axis. Pinned by
`Internals.gridConstraintNetEliminated` (loop depth) and the
`neural/gridLatinNet` / `neural/gridSumNet` corpus pairs.

**A nested draw's measure is tabulated ahead of its loop** (task
`split-read-field-leaf-rebuilt-per-world`). Inside an enclosing enumeration,
`enumerateBinding` compiles the argument's measure once per domain value
(`drawMeasureTable`, through `pointQueryTable` and its size gates) instead of
inside the loop, and the loop body reads a cell (`lookupMarginal`). The cells
read the loop variable only as a constant key, so every enclosing loop they are
invariant in hoists them. A field read of a split neural record at depth `k`
then costs `2k` leaf reads instead of `2^(k+1) - 2` (126 against 12 per face on
the exact-EIG Guess-Who model). `factoredDrawStack` builds the tables of a
group's draws itself, outside its applicability guard, when it is nested: a
table built inside the guard could not leave it. The outermost loop is not
tabulated, since there the table would only reorder the same reads, and
neither is `--batched` mode, where `IRLeafTablePass` tabulates nested neural
leaves as one gathered table. Nor is a draw inside a materialized-marginal leaf
(`pointQueryTable`, `CompilerMetadata.inTabulatedLeaf`): the leaf's compiled
size decides whether its table is built at all, and with the scalar-only tables
in it the scalar and batched compiles would answer through different engines
and prune differently under topK (`Internals.tabulatedLeafBackendIndependent`,
`neural/noisyIfFoldOfReads`). Pinned by
`Internals.splitReadFieldLeafTabulated` and `neural/splitReadFieldChain`.

The per-slot chain is then tabulated by Tier 0 materialization *inside* the
loop over `c`, which needed its decomposability gate to be retaken given the
enclosing enumerated bindings (`sharesLatentGiven` over
`materializationScopes`, fed by `CompilerMetadata.fixedLatents`): the summands
share `c`, but not once `c` holds one value. Measured at ten CLEVR slots
(97-value reads, 8 colours, 256 rows, scalar emitted Python with a
feature-major oracle): an `exist` query costs 0.37s against the
fixed-predicate program's 0.055s, i.e. 8 colours at ~0.8x the per-predicate
cost each; the full count distribution 92s against 21s. Values agree with a
Poisson-binomial reference to 2e-15. Corpus: `sharedLatentPerSlotHoisted`;
structural test `Internals.sharedLatentFactorizesPerSlot` (loop-chain cost
against the fixed-predicate program at 3 and 6 slots).

The programs this moves in the corpus are `letTwoEnumerable`,
`sharedLatent{PlusFresh,OneSideOnly,NestedChain,NestedLet}`,
`enumLetGatesFreshDrawNested` and `listConsDeconstruction`; the
decomposability canaries still keep a shared latent around the operands that
share it, since a binding read by two operands never moves into either.

## Marginal Materialization

A point query on a nested enumerable `InjF` chain (`readMNist(a) ++
readMNist(b) ++ …`) re-descends into its left operand once per enumerated
value, and that descent is *eager* — so an n-term chain costs
`T(n) = |D(n-1)|·T(n-1)`, super-exponential. No optimizer pass recovers
it: the recomputation is a runtime loop re-entry, not duplicated IR.

**Tier 0 materialization** replaces it with a streaming convolution. When
an *operand* is itself such a chain, its marginal is tabulated once over
its finite domain — one let-bound scalar cell per value, each cell an
unrolled convolution over the operand grid — and the loop body reads a
cell instead of re-descending. Measured on n-term digit addition (emitted
Python): 14x faster at n=4, 87x at n=5, 626x at n=6, ~3900x at n=7
(52.8s → 0.014s), with neural-cell evaluations going from ×10 per added
term to exactly quadratic.

Three things make it cheap, and each is load-bearing:

- Cells are **let-bound scalars, not an IR table**. `IRExpr` has no dense
  array and `IRIndex` is an O(n) cons-cell walk, so a runtime table would
  turn the `O(n·range)` DP into `O(n·range²)` on the path the whole
  corpus runs on.
- Only an operand that is **itself** a nested enumerable `InjF` is
  tabulated; the queried node keeps the ordinary path. Tabulating the
  queried node would be a pessimization for an invertible op (its point
  query costs `O(|D_left|)`, its table `|D_left|·|D_node|`, and one cell
  is read). A two-term program's emitted IR is therefore unchanged.
- Tables are built by evaluating the InjF's **forward** function at
  compile time over the operand grid (`propagateValues`, the same
  evaluator Analysis uses for the domains), never by inverting — so
  forward-only ops (`and`/`or`/`max`) need no special case, and cell terms
  accumulate in the same order the enumeration loop does, making the
  result bit-identical to the path it replaces rather than merely close.

`topK` is preserved exactly: `accProb` is only modified at an
`IfThenElse`, so every level of a chain shares one `accProb` and the
per-term guard is the same test on the same value, dropping exactly the
terms the in-loop cutoff drops. `rImposs` is deliberately not tracked per
cell — the enumeration paths already discard a sub-result's dim, branch
count and flag, deriving the node's own flag from the summed mass via
`opaqueMass`.

Two preconditions gate it, and both refuse rather than analyse:

- **Decomposability** (`materializationVerdicts`): tabulating two
  operands separately is wrong if they share an enumerated latent
  (`test/cases/let-bindings/letThreadEnumerable` is the canary,
  `test/cases/let-bindings/sharedLatentNestedChain` the nested one). Unlike
  `injFLatentVerdicts`, this walk binds lambda parameters, each to a
  latent identity of its own.
- **Cardinality** (`materializationCardinality :: Int`, default 10000, in
  `CompilerConfig`): `Analysis.materializationDomain` is a total
  predicate over a node's tags returning the domain to tabulate or
  `Nothing`; anything unannotated, non-finite, or over budget answers
  `Nothing`, since over-refusing costs performance while under-refusing
  costs correctness silently. The same budget bounds the operand *grid* a
  convolution unrolls — "the domain is small" and "the unrolling is
  affordable" are one question, not two, and a change to either has to be
  made on both. Per-node, deliberately not cumulative across nesting
  levels. Set it to 0 to disable materialization entirely (the
  differential tests' off-switch). The CLI flag `--materializationBudget N`
  sets it per invocation -- the explicit opt-in to dense enumeration of an
  over-budget `of` domain; there is no automatic dense fallback. Pinned
  through the real binary by `test/TestCLI.hs`.

A leaf cell holds a whole compiled sub-inference rather than a few
references, so it is the one place materialization multiplies IR instead
of rearranging it. `pointQueryTable` compiles the first value as a probe,
measures it, and declines the table unless the copy is small
(`maxTabulatedLeafNodes`) and the total fits the budget — a `ReadNN`
digit read is 10 IR nodes, while an arbitrary enumerable if-tree can be
thousands, where copying per value cost 14x the IR and turned a 0.17s
compile into 16s. The per-copy size counts literal data (constants,
constructors, literal tensors) as one node (`irLogicNodeCount`): it is the
same in every copy and CSE binds it once, so an enumerated neural ADT
domain's tensor does not make its leaf look large. The total counts every
node.

## A noisy observation sums over its operand's draws

The mixed enumerate-and-shift/scale equation (`f + Normal * s`, `f * Normal`,
one operand enumerable, the other a continuous `Float`) loops over the
enumerable operand's **value domain** and asks `p(f = e)` per value. Without a
Tier 0 table for `f`, each of those is a full enumeration of the draws `f`
reads, so a query cost `|dom(f)| x 10^N` for `N` digit reads: 101 values x
1000 cells for a product of three digits (7 s of emitted Python), 1090 x 1000
for the operator-fold experiment (48 s). The draws were sunk into `f` by
`DrawSinking`, because the other operand is random.

When `f` is a function of enumerable draws -- a `draw` stack, `InjF`s over
such operands, the draws possibly sunk into them (`latentCellBinders`), and
leaves deterministic once the draws are fixed -- the equation instead sums
over the draws' joint **cells** (`latentCellSum`): one nested loop per draw,
weighted by its measure, and at each cell the continuous operand's density at
the inverted forward value. Terms keep their dims (`enumMixP`; `enumSumP` for
a CDF), a zero-weight cell is impossible, and `mult`'s atom at 0 is still
added from `p(f = 0)` afterwards. A query is now `10^N` cells: 7.4 s -> 0.02 s
for the product and 48 s -> 0.03 s for the fold at `N = 3`. A materialized
table for `f` keeps the value loop (a long sum chain is cheaper as a
convolution than per cell), and so does any other operand shape: a leaf that
draws fresh randomness (an `if` over a random condition, a random leaf with
no draw of its own) declines the attempt, which is built in a scope of
its own and discarded, as does a draw name the continuous operand also reads.

The leaf test is the generated IR's purity (`randomDrawSites`, as
`toIREnumerate` asks of an enumerated body), not a re-inference: each
`reinferRecovered` call re-runs the modality engine, about 0.1 s on the
operator fold whatever the size of its argument, and the first version, which
re-inferred every level, made that program's compile 5x slower. A draw's
value is re-inferred only over the recovered names it reads
(`reinferReading`; none for a neural read of an argument). The fold's
probability variant now compiles in 48 s against 114 s before.
Corpus: `neural/noisyProductOfReads`, `noisyIfFoldOfReads`,
`noisyScaleOfRead` (`mult`'s atom), `noisyReadPlusFreshCoin` (declines: a
fresh coin in the operand); cost pin: `Internals.noisyProductOfReadsPerCell`.

## The dense-enumeration budget gate

An enumerable application (`let x = <discrete draw> in body`, with a
`DiscreteValues` tag on the draw -- which every neural read with a wholly
discrete annotation carries, written or auto-derived) is enumerated densely by
`enumerateAppliedLambda`: the whole domain becomes one
`BTensor` literal. `enumerationWithinMaterializationBudget` refuses that above
`materializationCardinality`, at **both** sites that enumerate:
`toIRInference`'s enumerable-`Apply` equation (it declines and dispatch falls
through to `planWitnessApply`) and `toIREnumerate`'s nested twin (it hands the
inner application to `toIRInference`, since `toIREnumerate` has no plan path
of its own and its catch-all would refuse the random draw). Before the gate an
`of` annotation forced dense enumeration of a 21845-value scene (6-27MB
modules). Tasks `of-annotation-forces-dense-enumeration`,
`enumeration-budget-gate-misses-nested-application`.

The gate is a refusal to blow up and must be nothing else: its count,
`enumeratedCount`, is exactly the length of the list the loop would run over,
empty enumerations counting zero. (`multiValueCardinality` answers `Nothing` on
an empty enumeration, which made the gate decline and reroute a two-value
`right ..` domain.)

Inside an enumeration loop the bound variable holds one fixed value, so
`enumerateAppliedLambda` records it in `recoveredVars`, and `planWitnessApply`
re-types its re-fetched body with `reinferRecovered` (see "Recovered variables
are re-inferred" in `modality-and-admission.md`). Without that, an
over-budget inner application whose body reads the outer variable was refused
by the plan traversal as reading "an enclosing random binding".

**Dense first, everywhere.** Since every read is tagged, a neural domain
under the budget is enumerated densely whether or not an `of` was written,
and the plan engine is reached by default only above it. Measured on the 16
corpus programs this moved: 13 emit larger modules (up to 6.8x,
`planEnumRecWeightedCount` 44 KB -> 300 KB) and the 3 `planMultiReader*` smaller
(93 KB -> 35 KB); every value agrees. Accepted as a cost question, not a
correctness one. The plan engine keeps its small-domain coverage through
End2End's `PlanEngineMatchesDense` (budget 0 against the default compile at
every query point of every neural corpus program, its `slow` ones in the
`Slow` twin; `planEngineCorpus` lists the programs that must answer there) and through the `*Polynomial` growth tests in
`TestInternals`, which compile at budget 0. Its non-neural sibling,
`BudgetZeroMatchesDefault`, compares budget 0 against the default compile on
every other corpus program, where budget 0 routes discrete lets through point
inversion and the set-witness engine; `budgetZeroKnownDivergent` lists the
tracked exceptions. Two of the moved programs,
`planEnumRecWeightedCount`/`planEnumRecAlternatingWeightCount`, cost ~13 s each
densely under the `-O0` interpreter and are `slow` for it (docs task
`dense-enumeration-cost-on-accumulator-folds`). Known gap: dense enumeration
evaluates the body at *every* domain value, so a helper that is partial on part
of the domain (reads `tl s` before testing `isEmpty s`) crashes at run time
where the plan engine drops that value's mass (`Internals`'
`planEnumStructuralPartial`, pinned at budget 0; docs task
`dense-enumeration-crashes-on-partial-body`).

**List domains are bounded at tagging time.** No `MultiValue` shape factors a
list domain the way `MultiADT` factors a record's, so Analysis lists a `Cons`
cell's domain, the product of its head's and tail's. Past `listDomainBound`
(the *default* budget, 10^4, fixed: a raised `--materializationBudget` does not
raise it) the cell is left untagged. A list literal of N two-valued reads was
otherwise 2^N listed values per compile (task
`list-of-field-reads-compile-exponential`; `Internals`'
`listOfFieldReadsCompileFlat`, corpus `neural/listOfFieldReads`).

**Known cost**: over budget, the plan traversal is the only route, so a body
it does not cover is refused (an absent probability variant; `generate`
survives) where dense enumeration used to compile it. Dense fallback was
explicitly rejected; the fix is plan coverage, and `--materializationBudget N`
is the explicit per-invocation opt-in to dense enumeration. Task
`plan-path-coverage-for-over-budget-bodies` closed the gaps first found here:
built-in constructors (`TCons`/`Cons`/`left`/`right`) and arithmetic at the
observed position, and inner deterministic `draw`s / local lambdas, which the
traversal beta-reduces when the argument is deterministic given the plan
(`planBetaReduce`).

**Value-grouping clash rule** (task `plan-flat-sum-over-product-exponential`).
The milestone-4 grouping (`planGroupValues`) bakes a value group's residual
leaf constraints into one summed mass, which double-counts if anything else
constrains those leaves again. The gate used to be a syntactic reader count
(`planReaderCount <= 1`): too strict for readers of *disjoint* slices (a flat
`g (o1 sc) + ... + g (oN sc)` over a product scene enumerated 3^N worlds and
OOM-ed at N = 8) and too lax for a helper reading its parameter twice
(`planHelperReadsPlanParamTwice`, a silent wrong number). Now a merged world
records the leaves it baked (`wBaked`); `intersectPlanW`/`addSpecCons` set
`wClash` when a baked leaf meets any other constraint or baked set;
`planWitnessApply` traverses with grouping on and, if a surviving world
clashed, discards that attempt (bindings via `pass`, name supply rewound) and
reruns with grouping off -- for a body the reader count already kept
ungrouped, byte-identical to what it emitted before.
So readers of the same leaves (`(numRed scene, numRed scene)`,
`draw n = numRed scene in (n, n)`) still enumerate one world per scene path and
are as large as the dense module (`planOverBudgetTuplePair`, 8.2MB; follow-up
`plan-multi-reader-value-grouping`), while disjoint readers group
(`planFlatSumOfTenSlots`, ~50KB; `Internals.planFlatSumOverProductPolynomial`).
Corpus: `planEnumRecCountOfLazy*`, `planOverBudget*`; structural test
`Internals.nestedEnumerationHonoursBudget`.

Two clashes are settled locally before they reach that rerun (task
`count-fold-field-tested-in-two-branches-exponential`). One is a branch of a
plan-dependent `if` whose value group bakes a leaf the condition reads
(`if isBlue (color o) then .. else (if isRed (color o) then .. else 0)`). That
branch is retried with its own top level ungrouped (`planEnumValuesRaw`), so
the enclosing group forms after the condition is in. The other is an
arithmetic operand whose group bakes a leaf a sibling operand reads
(`planEnumOperands`, e.g. `isA o + isT o` over one `color`). Only that operand
is redone, under `planUngroupedLocally`. Either way the grouped attempt is
discarded without trace. A count fold testing one field under two branches of
another's test was ~6x per level and is now linear (corpus
`plan-enumeration/countFold*`; `Internals.countFoldFieldTestedInTwoBranchesPolynomial`).

**Field factoring of a constructed value** (task
`scene-float-passthrough-edit-exponential`). A constructed value observed at a
point (`Scene (f (o1 sc)) .. (f (oN sc))`, a tuple, a cons, an `Either`
injection) inverts field by field, and its worlds are the cross-intersection
of the fields' worlds. When the value DP cannot merge a field's worlds, for
example because they carry a point density on a Float leaf, that is c^N: 643 KB
at N = 5 for a per-slot recolour, and the 10-slot CLEVR scene ran out of 2 GB.
`planFieldProduct` collapses each multi-world field to one world when at least
two fields have several worlds. Constraints its worlds share stay live
(`planCommonDiscreteCons`). The rest is measured once: as a `WMass` when every
world is dim 0 and uncoupled, so an enclosing value DP can still merge it, and
otherwise as a whole `measureWorlds` `PResult` carried as a `WFactor`. By
distributivity, which the dimension-aware `mixP`/`prodP` pair also satisfies,
the measure is unchanged. The collapsed leaves go into `wBaked`, like a value
group's. `planWitnessApply` therefore tries three attempts in order:
factoring and grouping, then grouping alone (only if something factored), then
neither. A body whose fields read the same slot
(`planSceneFloatPassthroughSharedSlot`) clashes and emits byte-identically
what it did before. The per-slot recolour is now linear (~4.6 KB per slot),
and the 10-slot CLEVR scene compiles in 2.5 s (145 KB). Corpus:
`planSceneFloatPassthrough*`. Growth test:
`Internals.planSceneFloatPassthroughPolynomial`.

**Moved Float leaves and projected reads** (task
`scene-rebuild-with-float-leaf-loses-probability`). Two shapes of a scene
rebuild declined the plan traversal, and the function compiled generate only:

- A monotone transform of a continuous leaf *at the observed position*
  (`Obj c x -> Obj Red (x - 1.0)` in a `case` on `ob1 sc`, observed against a scene). The arithmetic case
  of `planInvertNode` enumerated the node's values, which only enum leaves
  have. It now first tries `planPeelSlice`, the chain transport the comparison
  and equality cases already use. A point target becomes a `PLeafPt` at the
  inverse-transformed value with the chain's change of variables and image
  guards (`peelPoint`). An up-to target becomes the half-line the chain's net
  direction selects (`peelBound`). Corpus: `planSceneRebuildShiftedFloatLeaf`,
  `planSceneRebuildHelperTwoReads`, `planPeeledLeafAtObservedPosition`
  (decreasing chain, cumulative rows).
- A binding of a field accessor chain over a read
  (`draw a = ob1 (readScene sym)`). The plan engine was only applicable to a
  bare read. `AutoNeural.planProjectedReadOf` peels `fst`/`snd`/ADT accessors
  down to a read. The modality engine's plan certificate and `planRoots`, the
  top-level entry (`planApplicable`) and a nested read (`planOpenBinding`) all
  read it. The bound variable is the slice (`planProjectedSlice`, which is
  `planEvalRef` with the read node bound to the whole plan). The accessors'
  constructor flags constrain every world (`addSliceCons`, a clash on a baked
  leaf, like `addSpecCons`). Of a type with several constructors only the internal
  reads are such a chain; `draw p = px (readObj s)`, a `Maybe`, is a draw of its
  own. Corpus:
  `planSceneRebuildPerFieldDraws`, `planProjectedReadCtorAccessor`.

## Agreement fusion: two categoricals multiply in O(V)

Combining two categorical variables by **agreement** — `let a = camNN i in
let b = depthNN d in if a == b then right a else left ()` — is the
product-of-experts shape: the kept mass is `P_a(k)·P_b(k)` per class and
`Z = Σ_k P_a(k)·P_b(k)` is the fusion evidence. It compiled to a *joint*
enumeration, O(V²), evaluating the second expert's marginal V times per
outer value. Correct, and unusable at the vocabulary scale it exists for.

`IRCompiler.Enumerate.enumerateAgreement` rewrites the double sum into dense vector
algebra over the shared domain. Writing `T`/`E` for the two arms' masses
against the query and `Sb = Σ_k pb(k)`:

```
Σ_j pa(j) · Σ_k pb(k) · ( [j==k]·T(j) + [j≠k]·E(j) )
  = Σ_j pa(j)·pb(j)·T(j)          -- the diagonal: the elementwise product
  + Σ_j pa(j)·(Sb − pb(j))·E(j)   -- everything off it
```

Four `BMap`s build the `[V]` vectors, `BZip` (with the semiring's *own*
multiply — `OpMult` linear, `OpPlus` in log space, which is why `Semiring`
gained `srTimesOp` alongside `srReduceOp`) is the elementwise product, and
`BReduce` sums. Measured on emitted Python over two decades of domain size,
against the same source compiled the old way: V=10 0.028ms vs 0.305ms,
V=100 0.229ms vs 25.5ms, V=1000 2.20ms vs 2551ms — fused time grows 78x
across a 100x domain, the joint path 8366x. Bit-identical on the diagonal,
within 9e-16 on the complement.

Each arm's sum `Σ_j w(j)·M(j)` (weights `w` = the product or `pa·(Sb−pb)`,
`M` the arm's mass against the query) takes the cheapest of three forms
(task `agreement-enumeration-point-collapse`):

- **the arm is a constructor of the loop variable** (`right a`), over a
  contiguous Int domain, for a point query: `M(j) = [sample == Right j]` is
  nonzero at one `j` at most, so the sum is a tag test on the sample and one
  `BIndex` at `payload − lo`. A payload outside the domain is zero, and a
  payload of ANY (or a top-level ANY) is `Σ w`. This takes a `Right k` query
  from O(V) after the network calls to O(1). A non-contiguous domain keeps
  the scan, because finding the position there is itself the O(V) search.
  The cumulative variant keeps it too, since a CDF over the payload is a
  range and not a point.
- **the arm does not read the loop variable** (`left ()`): its indicator
  factors out as `M · Σ w`.
- otherwise the scan, `BReduce (BZip w (BMap M dom))`.

Pinned by `TestInternals.agreementPointQueryIndexes`, which checks that no
loop body reads the query, and by the out-of-domain and top-level-ANY rows
of `categoricalProductFusion.tst`.

The off-diagonal subtraction is **forced, not chosen**: any O(V) form of
"sum over everything but the diagonal" is the total minus the diagonal,
because summing those terms directly is the O(V²) being removed. It is
spelled with `srMinus` (so log space gets `logSubExpIR`) and loses precision
only as agreement approaches certainty — the same cancellation the
`AnyExcept` site already accepts.

Six refusals, each falling back to the ordinary enumeration so behaviour is
exactly as before:

- **branch counting** (`-c`) and **topK**. The fused artifact traverses
  fewer leaves, so its `bc` is legitimately not the enumerated path's, and
  topK's per-branch cutoff has no per-branch site to hang on. Refusing keeps
  every existing `-c`/topK number intact — and turns the corpus's own
  "branch counting doesn't change the probability" property into a
  differential test of fused against unfused, which is how the fusion is
  covered at every corpus query point rather than only where a `.tst` says so.
- **the max-product semiring**, which has no `srMinus` (`Nothing`) for the
  same reason the algebra above is sum-product-only.
- **an arm that reads the inner variable**, where the off-diagonal sum does
  not factor and no O(V) form exists.
- **unequal domains**, a shape error for the product.
- **operands that may share an enumerated latent** — the correctness gate,
  and the only one whose failure would be a silent wrong number. Answered by
  `latentVerdicts`, the decomposability analysis (design
  `materialize-discrete-marginals`) which until now had *no consumer*: it is
  keyed by binary-`InjF` chain name and the agreement condition `a == b` is
  a binary `InjF`, so the scope-correct verdict for exactly these two
  operands is already computed. Canary: `test/cases/neural/agreementSharedLatent`.

Corpus: `categoricalProductFusion` (hand-derived posteriors, non-uniform on
both operands, including the zero-product impossibility rows),
`agreementSharedLatent` (the refusal), and the pre-existing
`showcase_poe_discrete`/`observeDiscretePoE`, whose pinned values are
unchanged by the rewrite. Structural coverage is
`TestInternals.agreementFusesToElementwiseProduct`, which asserts the fused
body has no reduction inside a loop body while the same source under `-c`
does — a shape assertion rather than a wall-clock one, since the timing
belongs in `benchmarks/stressAgreementProduct.ppl`.

**Not yet fused**: a *conjunction* of agreements, `if (v == c) && (v == d)`,
which is how `showcase_poe_with_prior` and `showcase_poe_three_sensors`
spell three-way fusion. Those stay O(V²)/O(V³).

### Agreement with a known value: two terms

The one-sided case is the per-value veto, `draw c = lmAnti ctx in if t == c
then False else G` with `t` known (a parameter, the per-value slot, or a
variable an enclosing loop fixed). The `if` makes the read enumerable, and the
sum over `c` cost one V-term loop per value of `t`. Where the body reads `c`
only as an operand of `x == c` (either order, every occurrence the same `x`,
deterministic in scope), it depends on `c` only through `[c == x]`, and
`enumerateBinding` takes two terms instead of the loop
(`Enumerate.pointAgreementShape`, task
`per-value-veto-guard-pair-exceeds-python-paren-depth`):

```
sum_c p(c) · B(c) = p(x) · B(x) + (1 − p(x)) · B(d)      d any domain value ≠ x
```

The body is compiled once as a function of `c` and called at `x` and `d`;
`p(x)` is the read's point query, zero outside the domain, and `1 − p(x)` is
`srComplement` of it, compiled unpruned. That complement is the mass off `x`
only for a normalised measure, so the argument must be a neural read (the
same complement the plan engine's `PLeafEq` takes for the bare `not (t ==
c)`). Declined as agreement fusion is, under branch counting, topK and
max-product, and for a dim-aware sum, a non-contiguous or non-Int domain, or
a body rebinding `c` or a variable `x` reads. Measured on the per-value
vector: 0.17 s / 2.7 s / 10.9 s at V = 200 / 800 / 1600 before, 3 / 10 /
23 ms after. Corpus `neural/perValueVetoGuardPair`; structure
`Internals.perValueVetoGuardPairTwoTerms`.

## Tensors in the IR

`IRBuiltin Builtin [IRExpr]` carries five operations over a **tensor** — a
statically-shaped, flat, homogeneous block of values (`VTensor Shape [Value]`,
row-major, outermost axis first), as against `VList`'s cons spine:

| builtin | shape | means |
|---|---|---|
| `BTensor sh` | variadic, `shapeNumel sh` args | build a tensor from its elements |
| `BMap` | `[IRLambda v body, t]` | elementwise map, shape-preserving |
| `BReduce op axis` | `[t]` | fold along `axis` with `op`, dropping it |
| `BIndex axis` | `[t, key]` | read along `axis` at a runtime key, dropping it |
| `BZip op` | `[a, b]` | elementwise binary `op` over two same-shaped tensors |

`Shape`/`Extent` live in `Typing/RType.hs`, because the typed surface tensor of
the `tensors-in-core-language` design is `TTensor Shape RType` over the same
type. `Extent` is a one-constructor sum (`EFixed Int`) deliberately: admitting
shape *variables* later is then a new constructor rather than an arity change
to every shape pattern.

**The map binds its variable by taking an `IRLambda` argument**, not by
carrying a `Varname` field. That keeps the flat argument list, and most generic
passes then need no new case at all — `freeVarsIR`, `binderOf`, CSE scoping and
`allNamesIR` already handle `IRLambda`. Three places *do* need to see through
it, because they would otherwise refuse or mis-scope a compile-time unroll:
`IRSelectPass.isTensorFragment`, `CodeGenPyTorchBatched`'s `batchedGuard`, and
`IROptimizer.loopBinder` (which is also the one place listing which forms
iterate, so the loop-invariance analyses stop re-matching a constructor set).

**An enumerated sum is built in this form and no other.**
`SPLL.Semiring`'s `enumSumNode` emits `reduce op (map (\v -> body) domain)`,
where `op` is `srReduceOp` — so a new reduction is a `ReduceOp` case, not a
constructor. `enumSumP`'s branch-counting and topK paths, and the mixtures
`enumMixP`/`enumMinDimP`, emit **one** let-bound map whose term is a tuple,
each component reduced on its own axis (`enumReduceNode`), which is the
loop-body sharing that needs no second traversal of the body. Every quantity
they read is one reduction of that loop.

**A wide product domain is reduced factor by factor.** A domain with more
than `factoredDomainThreshold` (256) values that is a cross product (one
constructor with fields, or a tuple) becomes one nested reduction per factor,
the value rebuilt from the factors' loop variables in the innermost term:
`reduce (map (\x0 -> reduce (map (\x1 -> let sc = Scene x0 x1 in body) d1)) d0)`.
The emitted domain is the factors' values, O(sum of their sizes), where the
literal cross product is O(product): a drawn 2-slot scene of 97-value CLEVR
objects was a list of 9409 `Scene(..)` constants, 2.6 MB of Python. Sum,
log-sum-exp and max are associative, so this is the same terms in the same
order, grouped per factor. Narrower domains keep the literal, so the folds that
recognise a reduction over a literal scalar domain are untouched. The
constraint net's domain tables (`compileConstraintNet`) are still literal:
they are indexed by position.

There used to be three `IRExpr` constructors here — `IREnumSum`,
`IRLogEnumSum`, `IREnumSumPaired` — plus a whole pipeline stage
(`SPLL.IRTensorPass`) lowering them into the above. Task `retire-irenumsum`
deleted all four: the producers build the tensor form directly, so there is
nothing left to lower. `IRExpr` went from 23 constructors to 20, and the
`-d` dump lost its "After Tensor Lowering" row because the stage is gone.
Emitted code is byte-identical for a default compile; a `-c` (branch-counting)
compile differs only in generated variable names, the loop axis now being named
by `mkVariable` rather than by the pass's own counter.

`IRIsPossible` is the deliberate **residue**: it also carries a `MultiValue`,
but it is a membership *test*, not a loop, emitted as a single
runtime-library call (`isPossible`) that walks the value against the domain
description. Putting it on the dense axis would mean materialising the domain
as a tensor and reducing an equality map with a boolean OR — a reduction
operator existing for no other purpose — so it stays as it is.

Only **rank 1 and axis 0** are emitted. The representation admits any rank and
the interpreter implements it (`fibres`/`rewrap` do the stride arithmetic, and
`Internals/tensor builtins` pins the layout); the three backends refuse higher
rank with a named diagnostic rather than emitting something plausible. Nothing
produces a rank > 1 tensor today. A table over several variables is a rank-1
tensor of rank-1 tensors instead (the constraint-network elimination above),
read one axis at a time.

One refusal this form does **not** preserve: `--batched --logSpace`.
`CodeGenPyTorchBatched`'s `emittable` used to have no `IRLogEnumSum` case (and
refused the log variant of `IREnumSumPaired` explicitly), so a log-space
batched compile was rejected at the guard. There is no such node to reject any
more — a log-space enumerated sum is a `BReduce ROpLogSumExp`, which
`emittable`'s blanket `IRBuiltin{} -> True` admits and which `tensor_logsumexp`
in `pythonLibBatched.py` implements. The combination compiles and gives correct
answers, so this reads as a capability gained for free rather than a hole; but
nothing in the suite covers it (no `.tst` carries a log-space token).

The non-scalar `MultiValue` gate those cases also carried is *not* lost. A
domain's values are now ordinary `IRConst` children of a `BTensor`, and
`batchedVal` refuses each composite one for the same reason
`scalarDiscreteMulti` did — so the refusal is per-constant rather than
per-node. `IRIsPossible` keeps its own `scalarDiscreteMulti` gate, and the
synthetic rows in `TestInternals.batchedRefusalUnitTests` (which had no corpus
trigger) now cover that node alone.

Measured when the lowering first landed, against the compiler before it:
emitted scalar Python is 0–4% *smaller* and 1.09x faster with bit-identical
results; batched Python is
byte-identical in size and 1.00–1.04x, bit-identical at two enumeration terms
and within 7.5e-9 at four (the reduce reassociates). The larger speedups the
design predicts belong to the `BIndex` consumer, which nothing wires up yet.

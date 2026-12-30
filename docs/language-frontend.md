# Surface language and front end

Binding forms, `case`, `observe`, type signatures, reserved names, type-error reporting and monomorphization.

## Binding forms: `draw` and `define`

There is no `let` in the surface language (design `let-binding-semantics`).
The two binding forms differ only when the right-hand side is random, and there
they give different distributions, so the author has to pick:

- `draw x = e in body` — **eager**: `x` is one sample of `e`, shared by every
  use. The parser desugars it to `(\x -> body) e` (`SPLL.Prelude.letIn`), which
  is the shape every downstream pass calls a "let". This is what `let` used to
  mean.
- `define x = e in body` — **lazy**: `x` stands for `e` itself, so every use is
  an independent draw. The parser eliminates it by capture-avoiding
  substitution (`SPLL.Lang.Lang.substituteVar`); no later pass ever sees it.
  One exception, decided per declaration once the enclosing binders are known
  (`SPLL.Parser.resolveDefines`): a **deterministic** `e`, built only from
  total arithmetic, comparison and boolean operators over constants and
  locally bound names (parameters, lambda and `draw` binders, all values), is
  bound like `draw` instead. Every draw of such an `e` is the same value, so
  the two readings agree, and the `draw` lets the compiler enumerate `x`'s law
  once rather than enumerating the reads under `e` jointly at every use
  (`test/cases/let-bindings/defineBoundSumsCompared`: three sums of two
  neural reads compared in a chain cost D^6 per query substituted, about D^3
  bound). A name not bound locally (a top-level declaration, `Uniform`) is a
  fresh draw at each read, and a function that is not such an operator (`head`,
  a call) might cost or raise where the substitution would not evaluate it, so
  either keeps the substitution, as does a bare alias.

Both accept a destructuring pattern that matches every value: a tuple, or the
constructor of a type that has just one, nested (`draw (Vec x _, b) = e in ..`).
A pattern that can fail (`h : t`, `Left x`, `[]`, a constructor among several) is
a parse error pointing to `case`, below. A destructuring `define` is lazy per
name. A destructuring `draw` is one sample: the RHS is bound to a generated
`p_d<n>` and every name is projected from it
(`test/cases/let-bindings/drawDestructured*`). `let` stays reserved and is refused
with a diagnostic naming both forms. Prose elsewhere in this file (and in
`docs/`) says "`let`" for the eager binding; read it as `draw`.

**A top-level declaration is lazy, like `define`.** A nullary declaration
`c = e` is a function of no arguments, and every reference to it is a call
of its own. If `e` is random, each reference draws afresh:

```
c = Uniform < 0.5
main = (c, c)          -- p((True, True)) = 0.25, not 0.5
```

Use `draw x = c in (x, x)` for one shared sample (`p((True, True)) = 0.5`).
This holds for any random top-level value, including a randomly selected
function (`pick = if Uniform < 0.5 then f else g`). `(pick 1.0, pick 2.0)`
selects twice, at the same type or at two types. Monomorphization (below)
changes nothing about this.
Inversion follows suit: forward chaining ties each reference of a random
declaration to a copy of its body's clauses (`ForwardChaining.declarationCopies`),
so what is recovered for one reference says nothing about another. The parts of
the body that draw nothing are the same value in every copy. A field read off a
declaration that draws nothing (`snd n` of `n = (Normal, 3.0)`) is replaced by
that field before inference (`CalleeNormalize.readKnownFields`).

**Only top-level declarations are polymorphic.** `draw x = e in body` is a
lambda application, and a lambda-bound name gets one type (Hindley-Milner).
So `draw f = pick in (f 1.0, f 2)` is a type error ("Couldn't match type
'Float' with 'Int'"), never two independent draws. A drawn value is always
one sample used at one type. To use a random function at two types, either
reference the top-level declaration at each use (independent draws) or
write two `draw`s. (A `draw` that binds a randomly selected function crashes
ForwardChaining today, even at one type: docs-repo task
`forward-chaining-named-function-returns-selected-lambda`.)

## `case`

```
recolor o = case o of { Obj Red x -> Obj Green x; other -> other }
count xs  = case xs of { [] -> 0; h : t -> (if h then 1 else 0) + count t }
```

The first arm whose pattern matches answers. Braces and semicolons delimit the
arms, so nothing depends on layout; a trailing `;` is allowed. The patterns are
names, `_`, `()`, `(p, q)`, `[p, ..]`, `p : q`, `True`, `False`, `Left p`,
`Right p`, `Nothing`, `Just p` and the constructors of `data` types. A constructor's fields are atoms,
as in an application: `Left (Obj c x)`. Numbers are not patterns.

Two mistakes are parse errors, found from the patterns and the `data`
declarations alone (`SPLL.Pattern.uncovered`, `unreachableRows`): a value no arm
matches, reported with an example (`` no arm matches `Obj Blue _` ``), and an arm
no value reaches, which is mostly a misspelled constructor read as a name.

**A `case` is its guarded spelling.** `SPLL.Pattern.caseTree` eliminates it in the
parser, into the constructor tests and field reads one would write by hand:
`count` above parses to the AST of `if isNull xs then 0 else (if headPartial xs ..)
+ count (tailPartial xs)`, the `Partial` reads being internal (below). So a `case` has that spelling's inference in every mode, and no
later pass knows about it. In particular:

- The scrutinee is tested in place if it is a local variable, and otherwise drawn
  once (`resolveDefines` decides, once the binders are known).
- A scrutinee written as a constructor application is matched field by field
  (`SPLL.Pattern.splitScrutinee`): `case (a, b) of { (Obj _ x, True) -> .. }` tests
  `a` and `b`, each under the rule above, not projections of one drawn pair. The
  same goes for a list literal, `left`/`right` and `data` constructors. An arm the
  written constructor rules out stays under a constant condition, so it is still
  type-checked. The fields are independent, so a field that is enumerable by its
  shape (`finiteShape`) or read by no arm is drawn before the others: an enumerated
  binding between a structured draw and its reads hides the draw from the engines.
- A pattern's name is replaced by the read of its place, and a `define` or a
  nested `case` on such a name is treated as on a parameter.
- Every arm's body is emitted once, so the program stays linear in the arms. If an
  arm needs several tests and a later arm is indifferent to them, the tests become
  one condition: `case p of { (Left a, Left b) -> x; _ -> y }` is
  `if (if isLeft (fst p) then isLeft (snd p) else False) then x else y`.

The field reads of a type with several constructors are partial, and a `case` is
where the surface reaches them, behind the constructor's test. Those of `Either`
and of lists, `fromLeftPartial`, `fromRightPartial`, `headPartial` and
`tailPartial`, are reserved names that source can't write. That of a field `px`
is `px!`, which is no identifier (`AlgebraicDataTypes.fieldRead`; the IR and the
runtimes call it `px`). A new constructor, or a name for an existing pattern, is an entry in
`SPLL.Pattern.lookupConstructor`.

Tests: `test/TestPattern.hs` (the guarded spellings, a random check against a
reference matcher, the refusals); corpus `test/cases/pattern-matching/`.

## `Maybe`

`Maybe a` is `Either () a`; there is no separate type, and type errors print the
`Either`. The vocabulary is parser sugar (`SPLL.Parser.maybeBuiltin`), and its
names are keywords:

| written | means |
|---|---|
| `Nothing`, `Just e` | `left ()`, `right e` |
| `Nothing`, `Just p` (patterns) | `Left ()`, `Right p`; they also hold the `Left` side to `()` |
| `isNothing m`, `isJust m` | `isLeft m`, `isRight m` |
| `fromMaybe d m` | `case m of { Nothing -> d; Just x -> x }` |
| `Nothing`, `Just v` (query values, CLI `-x` and `.tst`) | `Left ()`, `Right v` |

The functions that take a value of a type with several constructors apart answer a
`Maybe`, so none of them can fail:

| written | answers |
|---|---|
| `head xs`, `tail xs` | `Just` the first element, or the list without it; `Nothing` on `[]` |
| `fromLeft e`, `fromRight e` | `Just` the payload; `Nothing` on the other side |
| `px o`, for a field `px` of one constructor among several | `Just` the field; `Nothing` on a value of another constructor |

The accessors of a type with one constructor always find their field and answer it
bare:

```
data Vec = Vec x::Float, y::Float                  -- x :: Vec -> Float
data Object = Nil | Obj color::Color, px::Float    -- px :: Object -> Maybe Float
```

Each of these is one invertible function of its argument, not a `case`: `main = head
[Normal]` has the density of `Just x` and a CDF, and `px obj` that density too (an ADT
has no CDF). To read several fields, or recurse, match with `case xs of { [] -> ..; h :
t -> .. }`, `case o of { Obj c x -> ..; Nil -> .. }`. `(head xs, tail xs)` of a drawn
list and `(px o, color o)` of a drawn object are measured in every part, also where the
value is a field of the draw or read behind an alias or in a helper
(`test/cases/data-structures/headAndTailOf*`, `accessorsOf*`; "Total reads" in
`docs/witness-inversion-engines.md`).

The sugar has the inference of its `Either` spelling in every mode. There is no
`fromJust` (no partial functions).

`fromMaybe`'s default sits in the `Nothing` arm, so, like an arm of an `if`, it
is evaluated only where `m` is `Nothing`: a random default is drawn there and
nowhere else. It occurs once, so this is the law of a function call too. The
exception to the sugar is partial application, `fromMaybe d` passed as a value:
there `d` is drawn once per application and shared by every `Maybe` the
resulting function is applied to, as for any function's argument.

Chained deconstruction needs no bind operator: one `case` per step, or one
pattern for several values.

```
both a b = case (a, b) of { (Just x, Just y) -> Just (x + y); _ -> Nothing }
step m   = case m of { Just n -> half n; Nothing -> Nothing }
```

## No partial operations

An operation undefined on part of its input would make the output law a
sub-probability: `generate` fails on some of the mass, and there is no faithful
vector to write for `writeLogits`. So no expression can fail at run time
(principle `partial-operations-and-failure-mass`; `test/TestTotality.hs` applies
every predefined function that source can name to a grid of arguments):

- **Taking a value apart** answers a `Maybe`, or is a `case` (above). The partial
  reads are internal.
- **`error "..."`** is refused, pointing to `Nothing`. It used to raise.
- **Arithmetic** is IEEE 754 (principle `ir-floats-are-ieee-754`): `x / 0.0` is an
  infinity, `log` and `sqrt` of a negative number are NaN, `0.0 / 0.0` should be too (it
  answers `0.0` where the numerator is statically zero: known issue `zeroByZeroIsZero`), `log 0.0` is
  `-inf`, `exp` saturates. These are values of the output law like any other. `p(ANY)`
  counts them, and a comparison with NaN is `False`. `Int` has no division, and wraps
  around at 64 bits in the interpreter.
- **`==`** needs a type with equality: a function has none, nor has a theta tree or a
  type that holds one of them (`No instance for (Eq ..)`, `Lang.hasEquality`).
  `<` and `>` compare numbers only.
- **A network** answers at any output. Its sampler takes the last value or constructor
  if the weights are all 0. An `of` clause must list a value for every slot, none twice,
  a recursive output type needs a constructor that doesn't recurse, and a `data`
  declaration a constructor.

**What can still raise** is an argument that does not fit the program: a theta tree
without the entry that `theta t @ k` or `subtree t @ k` reads (a negative `k` is a parse
error), or a network whose output is shorter than its declared layout. The sampler and
every query, and `writeLogits`, raise on it where they read it. `writeLogits` also raises
where the output has a constructor that its layout has no slot for (`neural.md`,
"Constructors without a slot").

## `observe` (Maybe-valued conditioning)

`observe base pred` is parser sugar, not a dedicated `Expr` constructor —
it desugars to `let v = base in if pred v then right v else left ()`
(`Just x` and `Nothing`, above), giving
`p(Just v) = p(base = v) · p(pred v)` and, via structural `ANY`
marginalisation, a proper `Maybe`-valued distribution for free
(`p(Just ANY) + p(Nothing) = 1`). Conditioning is
`p(Just v) / p(Just ANY)`.

The base must be let-bound, not spliced in twice (else a probabilistic
base becomes two independent draws), and a literal lambda predicate is
beta-reduced at parse time — otherwise the bound variable is invisible to
inversion and compilation fails.

On a **continuous** observation the denominator `p(Just ANY)` is answered by
the set-witness engine: a wildcard in a constructor slot leaves the tag pinned
but the payload unconstrained, so the point constraint is dropped and the
observation's interval kept, measured as a CDF difference (dim 0) rather than
a density. `intersectSet` spells that as `WChoice`, a *runtime* choice of
constraint set — the wildcard is a property of the query sample and has no
static trace in the witness template.

`invertToWorlds` has cases for the boolean connectives (`and`/`or`/`not`), so
`(v > lo) && (v < hi)` compiles the same as the nested-if spelling: each leaf
is inverted at both canonical polarities (`invertBoolToWorlds`, reusing
`invertToWorlds` itself the same way the `IfThenElse` condition case already
does), then recombined. `and`/`or` at their "natural" polarity (and+True,
or+False) intersect directly; the other polarity needs a disjoint
decomposition (`not(a&&b) = not(a) or (a&&not(b))`, `a||b = a or
(not(a)&&b)`) so the two possibly-overlapping sets of worlds are never both
measured — getting that wrong double-counts the overlap. `not` just swaps
which list is which. Mirrors the plan-guided engine's analogous
`planInvert`/`planInvertBool` fold over (True-worlds, False-worlds) pairs.
Corpus: `observeTwoSidedIntervalAnd` (the `&&` twin of `observeTwoSidedInterval`)
and `observeDisjointTails` (`||`, the double-counting canary).

## Type signatures

A top-level definition may carry a signature, `f :: T` (`SPLL.Parser.pSignature`,
`Program.signatures`). It is optional: a definition without one is typed by
inference alone. The type grammar is the ordinary one, plus arrows without
parentheses at the top (`Symbol -> [Symbol] -> (Int, Face)`), tuples of any
width (right-nested, `(a, b, c)` is `(a, (b, c))`), list types `[t]`, and the
per-value marker `Enumerated t` (see `per-value-queries.md`). Only `name ::` is
tentative, so a broken signature is reported where it breaks.

A signature *constrains* inference: RInfer adds `type(f) ~ T` after every
other constraint, in the generalising pass (and again when the clones are typed), so a
definition that disagrees is reported "In the type signature of 'f'". A
signature naming no definition, two signatures for one name, and more than one
`Enumerated` slot are refused by `SPLL.PerValue.validateSignatures`. A
`NotSetYet` in a signature is a hole (a fresh variable); only the compiler's
own helper signatures use it.

## Reserved names: `SPLL.ReservedNames` is the one registry

Every name the pipeline claims for itself lives in `SPLL.ReservedNames`: the
surface keywords, the distribution primitives, the binders generated code
declares (`sample`, `acc_prob`, `top_k_cutoff`, `TOP_K_CUTOFF`, `ACC_PROB_INIT`), the temporary
prefixes (`l_`, `cse_`, a leading `_`), chain names (`ast<n>`), the parser's
own desugaring binders (`p_d<n>`, `p_ob<n>`, and CalleeNormalize's
`p_eta<n>` for an eta-expanded alias), the per-function variant
suffixes (`_gen`, `_prob`, ...), the group suffixes (`_auto`, and the semiring
tags `map`/`count`/`sumprod`), and the target-language keyword lists. A user
identifier landing on a compiler name used to be accepted and misbehave: a
parameter called `sample` was captured by every probability function's query
binder (a wrong density in the interpreter, a duplicate-argument module in
Python and Julia), a local `b_gen` was read as a generator call by
`isEffectfulVar`, and a function `n_auto` beside a network `n` emitted two
Python classes of which the second won.

Two checks consume it. `Parser.pIdentifier` refuses a reserved name in the
value namespace, reported through `registerParseError` at the name's own
position (a plain `fail` is swallowed by the top-level backtracking and
reports only column 1). `Validator.validateReservedNames` repeats the check on
the AST (`internalNameReason`, which exempts the frontend's `p_d`/`p_ob`/`p_eta`
binders) for programs built without the parser, and is the only place the
*derived-group* collisions are visible (`groupNameCollisions`: `n_auto` beside
neural `n`, `f_map`/`f_count` beside `f`) -- checked as collisions rather than
blanket suffix bans, since `word_count` alone is an ordinary name. Adding a
generated name anywhere means adding it to the registry and a representative
to `TestInternals`' `reserved names` group.

Target-language names are the exception: those are **mangled** at emission,
never rejected, so a program's legality never depends on its backend.
`renameADTIdentifiers` covers ADT names and `mangleUserIdentifiers` everything
else (definition names, and every parameter/`draw` binder by scope-aware
alpha-renaming, so free names such as runtime functions are never touched),
both with the backend's `pyMangle`/`juliaMangle`. The escaped set is every
name the emitted code already uses. For Python (`pythonReservedIdentifiers`)
that is the keywords, `self` (every method's receiver), the runtime's classes
(`pythonRuntimeClassNames`: `T`, `Left`, `InferenceList`, ...), everything else
`from pythonLib* import *` brings in (`pythonRuntimeValueNames`: `randn`, `eq`,
and `math`'s re-exports `exp`, `pi`, `e`, `factorial`, ...), and **all** of
Python's builtins (`pythonBuiltinNames`). For Julia (`juliaReservedIdentifiers`)
it is the keywords, `juliaLib`'s export list, and the `Base` names codegen
emits (`juliaBaseNames`: `randn`, `rand`, `sum`, `string`, `collect`, ...; a curated
subset, since all of `Base` is too big). A parameter `randn` used to capture the
body's `Normal` draw in both backends, and a definition `randn` replaced the
Python runtime's at module scope (task `python-runtime-name-shadowing`).

The lists are hand-maintained, so emitted code never depends on the build
machine's Python, and three tests keep them honest. `TestInternals` asks
`python3` for the runtimes' real star-import surface plus `dir(builtins)`, and
checks `juliaLib.jl`'s `export` line. The End2End property `Julia free names
are escaped` scans the corpus's emitted Julia for any called name the module
does not define. **Adding a runtime function or a new `Base` call in
CodeGenJulia means adding it to the list**, and the tests name what is
missing. Consequences worth knowing: a definition named like a builtin changes
its Python API name (`factorial` is `module.factorial_`), and a Julia
definition so named gets `name__gen`.

A function group's class is its capitalised name made unique by
`groupClassName` against all of those and the ADT classes: capitalising landed
`t` on the runtime's tuple class `T` (every tuple broke) and `foo` on
constructor `Foo`'s class (a silently wrong `p(Foo) = 0`).

## Type errors carry the source they came from

A unification failure is reported the way GHC reports one -- a position, the two
types in the vocabulary the *user* writes, and a context chain naming what they
wrote:

```
prog.spll:1:29:
    Couldn't match type '[n]' with '(q, r)'
      In the function 'isNull'
      In the patterns: h : t; []
```

`RInfer`'s `Constraint` carries a `Maybe Provenance` (the originating
expression's `srcPos` plus a description from `describeExpr`). It used to carry
a `Maybe String` holding only the *phase* that emitted the constraint
(`"Apply"`, `"inferResultingType"`), and `solver` discarded even that before
throwing, so `addRTypeInfo` could only print
`UnificationFail (TADT "Scene") (ListOf (TADT "Object"))` followed by 88 lines
of program and constraint dump. That dump still exists and is still useful for
work on `RInfer`; it is behind `-v`.

**There is deliberately no table keyed on pairs of types.** A rule that
recognised, say, an ADT meeting a list and emitted bespoke prose about cons
patterns would improve one program shape and have to be re-derived at the next
site; naming the source improves every unification failure at once. New
diagnostics here should follow that: make the mechanism carry more, do not add
a case. `TestRejection.TypeErrorDiagnostic` includes a case on an unrelated
ill-typed program precisely so this cannot silently degenerate.

Three things keep positions available, and each is load-bearing:

- `TypeInfo.srcPos :: Maybe SourceSpan`, defaulted by `makeTypeInfo`, so adding
  it changed no construction site. It is `Nothing` on everything the parser did
  not build (the prelude, `SPLL.Examples`, anything a later pass synthesizes),
  and every diagnostic degrades gracefully rather than requiring it.
- `Parser.withSpan` wraps `term` and `expr` -- **and the atoms inside
  `application`**, which calls `atom` directly and so would otherwise leave
  every argument position-less. Cross-function type errors had no position at
  all until that was fixed.
- Nodes that are *built* rather than parsed inherit a span through
  `fillMissingSpans`, which only fills where `srcPos` is `Nothing`:
  `stampSynthesized` gives the constructor tests and field reads a pattern
  turns into the span of the pattern it came from (plus
  `spanDesugaredFrom`, the `In the patterns: h : t; []` line), and `keepSpanOf`
  gives `normalizeExpr`'s rebuilt `ReadNN`/`InjF`/projector nodes the span of
  the application they replaced. Without these a message could point at, or
  print, the generated `p_d0` binder -- pinned against by
  `TestRejection.TypeErrorDiagnostic`.

A pattern also states a type for the value it meets
(`TypeInfo.ascription`, set by `Parser.ascribePatterns`), which `RInfer.infer`
adds as a constraint and then clears. The tests and reads imply most of it, but
`case 3.0 of { () -> 1.0 }` has neither and would otherwise pass.

`Eq` on `TypeInfo`/`Expr`/`Program` stays **derived and structural**: two values
from different source positions really are different. The position-blind
comparison is a separate `Equiv`/`(~=)` class in `SPLL.Lang.Types`, identical to
the derived `Eq` on spanless values, used by the parser tests that compare a
parse against a constructed value or two parses of different source strings.
`TestParser`'s `prop_EquivAgreesWithEqWithoutSpans`/`prop_EquivIgnoresSpans` pin
both halves, so the switch neither weakened those tests nor made them vacuous.

**Both sides of a failure.** A failure has two sides, and the failing
constraint names only the side written in it. The other side often arrived
through a type variable an earlier constraint bound: in the CLEVR repro
(`case extractCLEVR s of { h : t -> ..; [] -> .. }` with `Scene` an ADT) the
pattern's constraints bind the variable to `[Object]` without failing, and the
contradiction surfaces later at the `readNN` constraint. So `solver` keeps
each constraint as emitted beside its substituted form, and records which
constraint bound each variable (`BindingOrigins`). On failure,
`explainFailure` finds the emitted subterm at each failing side's position;
for a variable it follows variable-to-variable bindings to the constraint that
gave the type its shape and renders that as a second site:

```
prog.spll:5:15:
    Couldn't match type 'Scene' with '[Object]'
      In the neural network read 'readNN extractCLEVR'
    The type '[Object]' arises from prog.spll:5:35:
      In the function 'isNull'
      In the patterns: h : t; []
```

This is provenance on bindings, not on types: a side that was never a
variable (written in the constraint, or built by a substitution inside the
same constraint's own unification) gets no second site. The broader triage of
every other user-facing error site is the docs-repo investigation
`user-facing-error-site-inventory`.

## Polymorphic top-level functions are monomorphized

RInfer is Hindley-Milner with let-generalisation of top-level declarations,
always (`inferGeneralized`): declarations are typed one strongly connected
component of the call graph at a time, dependencies first, each component
generalised over its free type variables once solved, and class constraints on
a generalised variable carried in the scheme and re-checked at each
instantiation. `add x y = x + y` can therefore be used at both `Float` and
`Int`. `SPLL.Typing.Monomorphize` then clones each polymorphic declaration once
per type it is used at, and the cloned program goes through the monomorphic
inference (`addRTypeInfoMono`, one type per declaration) that annotates every
node. Every later pass sees an ordinary program with more declarations. A
program that types with one shared type per declaration comes out of the clone
step unchanged. Every diagnostic is the generalising pass's, so a helper used
at two types is never blamed for an error elsewhere.

There is no monomorphism restriction: a nullary declaration
(`empty = []`) is generalised and cloned per use type like any other. Every
reference to a nullary declaration is already a call of its own (a random one
draws afresh; see "A top-level declaration is lazy" above), so cloning changes
no law. A Haskell-style restriction would make no difference to sharing:
`pick` used twice at one type draws twice too. It would only turn the
two-type use into a type error. Local `draw` bindings are never generalised.

Naming: a declaration used at one type keeps its name; one used at several
becomes `add__int`/`add__float` (`mangleName`, a fixed-arity prefix encoding of
the type arguments, so `__`-separated and unambiguous) and no longer exists
under its own name; an uninstantiated polymorphic declaration stays as it was
(its free type variables default to the float variant). A mangled name that
collides with a user declaration gets `_` appended.

The monomorphization happens at the RInfer seam, not in IRCompiler,
because ForwardChaining, ModalityInfer, Determinism and Analysis all key off
declaration names and `rType`s and would otherwise each need to see through a
polymorphic body. Out of scope: passing a polymorphic function as a value
(higher-order polymorphism) -- it is instantiated at the one type its use
forces, like any reference. Tests:
`test/TestMonomorphize.hs`; corpus `arithmetic/polyTwoTypes`,
`polyNestedTwoTypes`.

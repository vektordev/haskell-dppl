# Callee normalization and function-valued mixtures

How a function value in callee position is made visible to inference.

## Callee Normalization

Probability mode compiles `Apply l v` by inverting the observation through
`l`'s body, which presupposes `l` names a lambda the compiler can see:
`ForwardChaining.findEquivalentExpression` has to resolve `l`'s chain name to a
`LambdaInfo`. That holds for a lambda literal and for a bare name (a top-level
function, or a `let`-bound one -- FC's equivalence classes walk through a
variable). It fails for every *other* way a program can produce a function
value, and the failures were not graceful: a lambda projected out of a tuple or
taken from a list hit an internal "should resolve to a lambda" `error`, and one
chosen by an `if` compiled a mixture that multiplied a branch weight by a
closure and died in the interpreter with a type error at run time.

`SPLL.CalleeNormalize` removes the selection rather than teaching each engine to
see through it. Two purely syntactic rewrites, run by `Prelude.compile` on the
freshly parsed program (before RInfer, so every node it builds is annotated by
the rest of the pipeline like any other, needing no re-chain-naming round of its
own):

- **An `if` in callee position is distributed into its arms**:
  `(if c then f else g) v` becomes `if c then f v else g v`. The arms are
  alternatives, so no draw in `v` is duplicated -- only one arm is ever realised
  -- and the result is the ordinary mixture the `IfThenElse` rules already
  compile, over the two applications' *probabilities* rather than over closures.
  This is what makes a probabilistic function value a real capability
  (`test/cases/higher-order/arrowApplyRandomFunction`) instead of a runtime crash.
- **A callee denoting a lambda literal is replaced by it**: `fst`/`snd` of a
  tuple literal, `head`/`tail` of a list literal, and `let`-bound names standing
  for either, reduced until a `Lambda` falls out. Only a reduction that bottoms
  out at a lambda is taken, so nothing else is ever moved.

Three more rewrites came with task `fuzz-admission-oracle-bugs`, all found by
the admission oracle:

- **A redex in callee position has the application pushed into its body**:
  `((\x -> b) a) v` becomes `(\x -> b v) a` (binder renamed on capture), and
  likewise a projection chain of a redex or of an `if`: `fst ((\x -> (f, ..))
  a) v` becomes `(\x -> fst (f, ..) v) a`. A `draw` stays where it is. Left
  alone, FC met a callee that is neither a lambda nor a name, and IRCompiler
  compiled the returned lambda's body outside the scope binding its free
  variables (`curriedLambdaUnusedRandomArg`, `arrowApplyRedexCallee*`).
- **An `if` arm projecting a lambda literal out of a literal constructor is
  that lambda**, so the pointwise-lifted arrow mixture sees lambda arms
  (`arrowApplyIfSelectedProjected`).
- **A bare name standing for a lambda only through a projection** (`draw f =
  snd (Normal, \x -> Uniform) in f c`) is substituted at the call: FC cannot
  see through `snd` of a tuple with a random sibling. The binding is then
  dead, and a dead function-valued binding is compiled as its body
  (`arrowApplyTupleProjectedRandomSibling`).

One more, from task `symbol-chosen-by-inline-coin-refused`:

- **A neural read of a selected input is distributed the same way**:
  `see (if c then a else b)` becomes `if c then see a else see b`, and a read
  of a redex is pushed into its body, so `see (draw s = .. in if s then a else
  b)` reaches the arms too. A read names no variable, so nothing is captured.
  Left alone, the read's input is not a point, and ModalityInfer's `ReadNN`
  rule must type a read of a non-point input sample-only, since a continuous
  input would make it a mixture with no closed form. In the arms, each read
  gets the point input it really receives, and the selection is the ordinary
  `IfThenElse` mixture. This covers both the inline coin and the `draw`-bound
  one, which had silently lost its probability variant when that rule was
  introduced (`test/cases/neural/symbolChosen*`). A read whose input is
  random in any other way (`see h` for a drawn `h`, a continuous input) is
  untouched and stays sample-only.

One declaration-level rewrite runs before all of these, from task
`point-free-alias-called-with-argument-crashes-forward-chaining`:

- **A point-free alias of a top-level function is eta-expanded**: `alias =
  coin` becomes `alias = \p_eta0 -> coin p_eta0`, one reserved binder
  (`p_eta<n>`) per leading lambda of the target (`etaExpandAliases`, resolving
  aliases of aliases, with a cycle guard; no types exist yet, so the arity is
  syntactic). Every engine compiles a declaration from its parameters, and an
  alias has none: called with an argument it crashed forward chaining
  (`constructTopLevelEquivalenceClauses'` found no lambda to bind the call
  to), and past that, its probability variant compiled `coin` as a closure
  value that the call site then applied. The declaration changes, never a call
  site, into the `alias x = coin x` shape that already worked
  (`test/cases/higher-order/pointFreeAlias*`).

A second declaration-level rewrite runs *after* RInfer, from task
`arrow-result-main-entry-points`, because it needs types:

- **A declaration whose result is still a function past its parameters is
  eta-expanded**: `main = if Uniform < 0.5 then f else g` becomes `main =
  \p_eta0 -> (if Uniform < 0.5 then f else g) p_eta0`, one binder per arrow
  of the result type (`etaExpandArrowResults`), which is the source program
  `main x = (if ..) x` exactly. `Prelude.frontEnd` then normalises callees
  again (the `if` is now in callee position) and infers again; the stage
  shows as "After Arrow-Result Eta Expansion". Left alone, `generate` applied
  the sampled closure to the query's extra argument (`p(a | x)`) while
  probability and integrate compiled a density *over closures* with no
  parameter for `x`, admitted and crashing at run time. Since a declaration
  is queried once per call, drawing the function once and applying it once
  is the same distribution, so all three variants now answer `p(a | x)`
  (`higher-order/arrowResultMain*`). `draw` and `define` inside the body
  need no special case: the expanded tree is the hand-expanded one, and the
  stage diff of the two is empty (`TestRewrites`, "eta expansion").
  The rewrite is taken only where **every use of the name in the program is
  a call with all the new arguments at once**. A use applied to fewer
  (`draw h = pick in (h 1.0, h 2.0)`) binds one drawn function and applies
  it twice; expanding `pick` would draw twice, so such a declaration stays as
  it is (and still crashes forward chaining,
  `known-issues/sharedFunctionValueFromHelper`). An expansion can complete another declaration's calls (`main =
  pick` becomes `main p_eta0 = pick p_eta0`), so the check repeats to a
  fixpoint. This also covers a helper returning a selected lambda,
  `mk b = if b then (\x -> ..) else (\x -> ..)` called as `(mk True) v`
  (`higher-order/namedHelperReturnsSelectedLambda*`, formerly known-issues
  pins of a forward-chaining crash).

One more runs last, over the rewritten declarations, from task
`map-lambda-over-shared-draw-refused`:

- **A `map` over a lambda closing over a local is lifted into a recursive
  helper**: `draw h = .. in map (\q -> pickField q h) qs` becomes `draw h =
  .. in p_map0 h qs`, with a new declaration `p_map0 h p_ml1 = if isNull
  p_ml1 then [] else pickField (head p_ml1) h : p_map0 h (tail p_ml1)`, one
  parameter per captured local (a `draw` binder, an enclosing parameter or
  lambda binder; `liftMapClosures`). The `map` builtin is an InjF inverted
  elementwise through its function's inverse, which presupposes a
  deterministic, closed function: forward chaining found no inversion path
  through the lambda's parameter and crashed the compile, for a
  deterministic capture (`main c = map (\x -> x + c) ..`) as much as for a
  random one. The helper is the explicit recursion a user writes instead,
  and passing the captured values as arguments keeps a shared draw one draw
  read by every element (`higher-order/mapLambda*`). A closed lambda and
  any other function argument stay with the builtin, which answers them
  (`data-structures/map`). Inner `map`s are lifted first, so a nested one is
  already a helper call when its enclosing lambda is lifted. The helper and
  list names are reserved (`p_map<n>`, `p_ml<n>`).

Whatever the pass does not reach is refused by IRCompiler's point-inversion
`Apply` arm ("does not resolve to a lambda the compiler can see"), an absent
variant rather than the `error` it used to be.

A function value outside callee position that no rewrite reaches is refused
the same way when an InjF with no probabilistic operand computes it --
`head ((\v3 -> [\v4 -> Uniform]) 1.0)` as an `if` arm passed as an argument,
or `left (\r1 -> ..)` as a helper's result. Those leaves were compiled by
generating the value and comparing it with the sample: an integrate variant
reached `compareValueExpr`'s arrow invariant, and a probability variant
handed an equality indicator to a consumer expecting a probability closure
(the lifted mixture, the arrow-typed argument arm). Any result type with a
function anywhere inside it (`containsArrow`) now refuses there, an absent
variant naming the InjF. A function in a tuple or `Either` component that
reaches `compareValueExpr` some other way (a deterministic call's result) is
an `IRError` at run time unless the query slot is a wildcard, which bounds
nothing as for a scalar -- the `TADT`/`TSymbol` convention
(`higher-order/functionInTupleCdfWildcardSlot`; task
`function-value-compared-in-probability-mode`).

The one selection it deliberately leaves alone is a **bare name** in callee
position (other than the projected one above), precisely because that is the
one FC already resolves. An earlier
draft substituted those too and moved two working programs onto a different
path: `hoProbValueLambda` (`(\x -> x 1.0) (\y -> Uniform + y)`) became a dead
binding whose arrow-typed probabilistic argument arm generates rather than
infers, tripping the central generate-backed-body guard, and `twiceApplication`
stopped being refused by batched mode. It also would not terminate on a
recursive function. Descending under a binder drops every environment entry
whose value mentions that name, so a lambda is never moved into a scope where
one of its free variables means something else.

Corpus: `arrowApply*` (the probe table of investigation
`modality-function-space-test-coverage`, rows 1-8). Row 7,
`(\x -> x + x) Normal`, was a refusal -- the set-witness engine cannot
propagate an observation onto a variable occurring on both sides of its own
sum -- until affine Gaussian marginalisation (`witness-inversion-engines.md`) answered it without a
witness: `arrowApplySelfSum`, `N(0, 2)`.

A second, independent half of the same task: the `PNormal`/`PLogNormal`
catch-alls in `IRCompiler` decline a **local `Var`** and an
**`IfThenElse`**, neither of which has any `(mu, sigma)` to read off.
A local `Var` is reached by a nested `let` (`let x = Normal in let y = x + 1.0
in y`: with `x` recovered, `y`'s value is in scope), and the `Var` equation
compiles it as the leaf it is. An `IfThenElse` is a mixture -- of two
Gaussians it is not a Gaussian -- and its own equation measures the arms and
mixes them, which is right whether the condition is deterministic
(`ifSelectNormalDet`, which `TestModalityInfer` already typed `PNormal` while
the pipeline crashed on it) or probabilistic (`ifSelectNormalMixture`, an
even mixture of `N(1,1)` and `N(0,2)` that answers exactly).
`isNormalExtractable`, the predicate gating whether a top-level function gets
a `normalFun` at all, excludes `IfThenElse` for the same reason. Corpus:
`letChainNormalVar`, `letChainNormalVarTuple`, `ifSelectNormalDet`,
`ifSelectNormalMixture`. Today the Gaussian catch-all is gated on the node's
law (`modality-and-admission.md`, "The Gaussian catch-all reads the codegen
law"): a conditional's law is unjustified, so it is declined by the law, and
a variable in scope is declined as a node kind.

## An arrow-typed `if`-mixture is lifted pointwise, not multiplied

`CalleeNormalize`'s `if`-distribution rule only reaches a selection *syntactically
in callee position*; a probabilistic function value reached any other way --
notably `let f = if Uniform < 0.5 then g else h in f v`, where `f` is a bare
name applied elsewhere -- still compiled a mixture that multiplied a branch
weight by a `VClosure` (`Mult can only multiply numbers ...: VClosure`), since
`toIRInference`'s `IfThenElse` equation treated each arm's `rProb` (itself a
closure, `detP (IRLambda ...)`, for an arrow-typed arm) as a scalar to
`prodP`/`mixP`.

Before that arithmetic is ever reached, `ForwardChaining.constructEquivalenceClauses`
builds a certificate for *every* `Apply` node unconditionally, and its `TArrow`
branch (the per-invocation tagging machinery for a function-valued binding)
assumed the bound value always resolves to exactly one lambda body via
`getEquivCN` -- an if-selected mixture has no such single body, so this crashed
first, one layer earlier than the arithmetic bug ("Found no equivalent chain
name to: ..."). `getEquivCNMaybe` makes that lookup recoverable; when it fails,
the branch degrades to just the Apply-is-equivalent-to-its-body clause (no
tagging) rather than erroring -- sound because nothing on the mixture's own
compilation path below ever consults that tagging for this shape.

`toIRInference`'s `IfThenElse` equation dispatches on the arms' `rType`: for
`TArrow`, it builds a **new closure** over one fresh argument per arrow of
the arms' type, whose body applies each arm's own closure to all of them
(`unpackResult (IRApply (IRApply armClosure z1) z2 ..)`, let-bound once each
to avoid `unpackResult`'s four-way destructuring duplicating a
possibly-expensive call) and runs the *ordinary* scalar `weighByCond`/`mixP`
combinators on the opened, scalar results --
`mix(p_c, t, g) == \z -> mix(p_c, unpack(t z), unpack(g z))`. An arm is
opened only once fully applied, so a curried selection works too.
`closeResult`'s dead-arm guard carries over unchanged, so an arm whose
condition cannot hold is still never evaluated. topK pruning is not
implemented on this path (it always computes the exact, unpruned mixture).
Corpus: `arrowApplyLetBoundRandomFunction`,
`arrowApplyLetBoundCurriedRandomFunction`.

The closure answers only a **deterministic argument**: it maps an argument to
the selected arm's packed result *at that point*. `toIRInference`'s
probabilistic-bound-expression arm runs the binder's body forward with the
closure in place of the function, which is the answer exactly when the body is
one call of the bound function with deterministic arguments
(`forwardOneCall`). Any other body is refused by name: a random argument
(`draw f = if .. in f Normal`, pinned as
`known-issues/drawBoundRandomFunctionRandomArg`) needs the observation
inverted through each arm's lambda, which forward chaining cannot reach
through the selection, and a second use (`(f 1.0, f 2.0)`) needs the
selection mixed once over the whole body. Both need the same mechanism,
mixing the selection over the body with each arm's lambda visible.

That is also why the `if`-distribution rule above stays: in callee position
it is what answers a random argument (`arrowApplyIfSelected`,
`arrowApplyRandomFunctionNormalArg`, and through the arrow-result eta
expansion `namedHelperReturnsSelectedLambda`). With the rule disabled those
three are refused, while the deterministic-argument
`arrowApplyRandomFunction` still answers through the lifted mixture.

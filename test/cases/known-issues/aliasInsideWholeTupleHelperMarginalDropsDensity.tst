-- A tuple-valued draw passed whole to a helper that re-binds its parameter
-- by an alias and reads both fields. The marginal (0.3, ANY) answers 1.0 at
-- dim 0; correct is the Normal's density N(0.3) = 0.3814 at dim 1, as inline
-- (`(fst e, snd e)`). Without the alias in the helper
-- (data-structures/structuredDrawHelperReadsWholeTuple) the same query is
-- refused ("the argument of 'h' is unobserved"; task
-- structured-draw-reread-through-helper-still-drops-field, shape 3). With
-- the alias, ForwardChaining.witnessOccurrences gives the helper's
-- parameter a point inverse, the named-call arm of IRCompiler.Dispatch
-- takes the sink route for the binding of e, tests only e's first slot for
-- ANY, and answers with h's own factor at (0.3, ANY), dropping e's density.
-- Found by investigation forward-chaining-two-alias-value-recovery-mechanisms
-- (disabling either mechanism turns this into a refusal or the right answer);
-- verified at 9fc6b25 (claude/upbeat-tesla-qq905p). Task
-- alias-inside-whole-tuple-helper-marginal-drops-density.
expect-failure: wrong-result
p((0.3, ANY))=(1.0, 0.0)

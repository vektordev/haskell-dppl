-- recursiveLengthOfRecursiveList with the generator's constant argument
-- bound by a `draw` in main (`draw k = 3 in len (rollout k)`), the DrawIntro
-- rewrite at that site: the same answer. Analysis unrolls `rollout 3` because
-- its argument is a closed constant; a let-bound closed constant at top level
-- is now substituted for the tag computation too (the tree keeps the `let`),
-- so `rollout k` unrolls as well. It was refused ("no inference engine
-- applies to the parameter bound by the call of 'len'"). Task
-- draw-intro-around-recursive-callee-argument-floored.
p(True)=(0.75, 0.0)
p(False)=(0.25, 0.0)

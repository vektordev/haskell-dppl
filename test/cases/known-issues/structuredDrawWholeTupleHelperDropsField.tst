-- A tuple-valued draw passed whole to a helper that reads it back field by
-- field. Inline (`(fst e, snd e)`) p((0.3, 0.7)) is the Normal's density at
-- dim 2 and p((0.0, -0.5)) is impossible (-0.5 is off the Uniform's
-- support); through the helper, verified at c9ab933 on dev (with the alias
-- spelling fixed, task
-- alias-of-tuple-component-before-helper-call-plus-vany-type-error), they
-- answer 0.381388 and 0.398942 at dim 1, the Uniform's constraint dropped.
-- Pins the helper-extraction entries of TestRewrites.knownDivergences. Task
-- structured-draw-reread-through-binder-drops-field.
expect-failure: broken
p((0.3, 0.7))=(0.38138781546052414, 2.0)
p((0.0, -0.5)) is impossible

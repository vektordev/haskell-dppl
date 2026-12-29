-- A constructor test of a field and a field of that one: the test knows the
-- constructor only, and merged first it dropped the density of the field a. With
-- fst r unobserved the same (1.0 at dim 0). Tasks
-- alias-inside-whole-tuple-helper-marginal-drops-density,
-- no-partial-functions-total-head-tail.
p((0.5, (True, 0.5)))=(0.3520653267642995, 2.0)
p((1.5, (True, 0.5))) is impossible
p((ANY, (True, 0.5)))=(0.3520653267642995, 1.0)

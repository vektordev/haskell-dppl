-- A count over a neural cons-list scene whose per-object body tests ONE leaf
-- (`c1 o`) twice, each time through a branching helper (`same x y` ladders
-- over x, then tests y). On the plan path the compile allocates 136 MB / 903 MB
-- at depth 1 / 2 and does not finish depth 3 in 45 s (2.6 GB resident);
-- the emitted Python at depth 2 is 49 KB. Controls at depth 4, all ~0.1 s:
-- the same two tests written inline (`isRed (c1 o)` .. `isGreen (c1 o)`);
-- the two helper tests on two different leaves (`c1 o`, `c2 o`). A Bool
-- mask ladder per test (`ok r g b c = if isRed c then r else ...`) on a
-- product scene is also linear. Default budget: the 10-slot product-scene
-- form OOMs at 3 GB from 3 slots (CLEVR rule interpreter with predicate
-- arguments, experiments_nest clevr-rule-induction probes/). Verified at
-- 6d535f0 on dev. Docs task plan-fold-body-tests-one-leaf-twice-through-helper-exponential.
expect-failure: growth above polynomial 3
knob: N = 1, 2, 3
metric: alloc
cap: 4000 MB
flags: --materializationBudget 0

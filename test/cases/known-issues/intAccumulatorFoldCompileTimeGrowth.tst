-- A count over a neural cons-list scene threaded as an Int accumulator
-- (`numLarge (n + 1) (tl scene)`) and compared at the end. Compile time grows
-- ~4-9x per level while the emitted Python stays linear: 1.2 / 5.0 / 46 s,
-- 46 / 52 / 58 KB at depth 5 / 6 / 7 (budget 0); depth 8 is killed at 60 s.
-- The time is in probability compilation (generate only: 0.2 s). Controls,
-- all ~0.1 s at depth 6: the sum spelling `(numLarge scene) > 2`, the
-- accumulator passed unchanged, a Bool flag accumulator. The external
-- thesis numLarge (Float accumulator, `n + 1.0`, same shape) is the same:
-- 0.5 / 1.5 / 6.8 / 55 s at depth 4..7. Verified at 4c242ad on dev. Docs task
-- int-accumulator-fold-compile-time-exponential.
expect-failure: growth above polynomial 3
knob: N = 3, 4, 5, 6
metric: alloc
cap: 30 s, 8000 MB
flags: --materializationBudget 0

-- An identity walk returning the neural cons-list scene, whose Object has one
-- Float field. The emitted Python grows ~8x and the compile ~18x per level:
-- 25 KB / 134 KB / 1.0 MB, 0.07 / 0.47 / 8.6 s at depth 1 / 2 / 3; depth 4
-- does not finish in 120 s (5 GB cap). Without the Float field it is 22 / 35 /
-- 57 KB in under 0.1 s; with two or three Float fields depth 3 does not finish
-- in 40 s. --pruneAnyChecks cuts depth 3 to 46 KB but still 1.2 s (0.15 s at
-- depth 2), so the size is the partial-ANY split and the compile time is not
-- only that. Reduced from an external thesis's modifiers (filterGreen,
-- classifier+modifier), whose Object carries a Position of three Floats: they
-- do not compile within 240 s at depth 5, and the bare `main = ... in scene`
-- with that Object takes 52 s at depth 1. Verified at 4c242ad on dev. Docs
-- task scene-valued-cons-walk-exponential-in-depth.
expect-failure: growth above polynomial 2
knob: N = 1, 2, 3
metric: code-size
cap: 30 s, 8000 MB

-- Two different Bool folds (existsRed, existsMetal) over the same neural
-- cons-list scene, chained in main's if. The emitted Python roughly doubles
-- per level: 74 / 112 / 208 / 455 / 1072 KB at depth 3..7, budget 0. One fold
-- alone is linear (61 / 67 / 74 / 80 KB at depth 3..6), and so is the same
-- fold read twice. With the CLEVR object (position included, default budget)
-- the identical-walk pair is 139 / 218 / 390 / 774 / 1635 KB at depth 4..8
-- and is killed at 30 s / 4 GB at depth 10. Found re-probing the external
-- thesis programs (unfused_two_rules: existsRed then exactlyOneMetal, depth 10
-- does not compile in 240 s; nest_ari, depth 10 OOM at 4 GB). Verified at
-- 4c242ad on dev. Docs task plan-multi-reader-value-grouping.
expect-failure: growth above polynomial 2
knob: N = 4, 5, 6
metric: code-size
flags: --materializationBudget 0

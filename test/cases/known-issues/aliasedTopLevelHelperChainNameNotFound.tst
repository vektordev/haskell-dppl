-- Verified at commit 26070ad on dev: a top-level helper aliased by a draw
-- (draw h = g) and applied to a draw-bound variable crashes forward chaining
-- in every inference mode ("Expression with given chain name not found
-- ast0_t0", ForwardChaining.hs). Without the alias (g x) it compiles. Found
-- in review of task recip-comparison-ignores-sign-change; docs-repo task
-- aliased-top-level-helper-over-draw-chain-name-not-found.
-- Idealized: p(1.5) = (0.3520653267642995, 1.0), cdf(1.0) = (0.5, 0.0).
expect-failure: diagnostic "Expression with given chain name not found"

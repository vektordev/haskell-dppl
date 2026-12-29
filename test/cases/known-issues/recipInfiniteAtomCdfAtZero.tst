-- Verified at commit 549695e5 on dev: the inner recip is infinite with
-- probability 0.4, and 1 / inf = 0 <= 0, so cdf(0.0) = 0.4; the CDF of recip at
-- 0 is taken to be P(v < 0). Docs-repo task
-- cdf-of-recip-at-zero-drops-an-atom-at-infinity.
expect-failure: wrong-result
cdf(0.0)=(0.0, 0.0)

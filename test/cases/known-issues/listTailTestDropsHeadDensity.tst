-- A length test on the tail of a drawn list, beside a read of its head. Correct
-- is phi(0) = 0.3989 at dim 1 and phi(2) = 0.0540 at dim 1; the density is
-- dropped and every point answers 1.0. `isNull p` alone is right. Docs-repo task
-- test-of-drawn-list-tail-drops-head-density.
expect-failure: wrong-result
p(0.0)=(1.0, 0.0)
p(2.0)=(1.0, 0.0)

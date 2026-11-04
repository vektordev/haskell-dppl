p(True, (2, [0.3, 0.7, 0.6, 0.4]))=(1.0, 0.0)
-- The other side of Plan.coupleEq's boundary (task
-- helper-on-two-inline-neural-reads-no-probability): both sides of the
-- equality are the same constructor-flag region of one read, so pinning the
-- left side and restricting the right one intersect a single region, and the
-- equality holds in every world: p(True) = 1.

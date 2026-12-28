-- The CDF at -0.2 is P(x <= 0.6 / 0.7) = 0.8571429. x is recovered by the inverse
-- chain and the body factor then asks whether u, recomputed from it, is <= the
-- bound; that recomputation overshoots by a rounding error, and the exact <=
-- turns the whole CDF into 0. At other bounds (-0.3) the same program is right.
-- Docs task cdf-body-factor-rounding-zeroes-the-cdf.
expect-failure: wrong-result
cdf(-0.2)=(0.0, 0.0)

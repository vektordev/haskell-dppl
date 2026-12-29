-- The derivative of sqrt's inverse, 2x, is 0 at the bound 0, and the CDF's
-- change of variables takes any derivative that is not positive for a
-- decreasing transform and complements. Correct: P(sqrt Uniform <= 0) = 0; the
-- answer is 1. Docs task sqrt-cdf-at-zero-is-complemented.
expect-failure: wrong-result
cdf(0.0)=(1.0, 0)

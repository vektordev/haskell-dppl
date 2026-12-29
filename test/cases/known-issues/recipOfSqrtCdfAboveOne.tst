-- recip's CDF reads P(v >= 0) of its operand, and sqrt's CDF at 0 is
-- complemented (sqrtCdfAtZero), so every bound above 0 answers 1 too much.
-- Correct at 1.7: 1.0 (the value is at most 1); the answer is 2.0.
-- Docs task sqrt-cdf-at-zero-is-complemented.
expect-failure: wrong-result
cdf(1.7)=(2.0, 0)

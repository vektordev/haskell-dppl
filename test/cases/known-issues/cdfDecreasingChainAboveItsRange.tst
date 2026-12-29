-- 2.0 - exp x is below 2.5 whatever x is: the CDF there is 1, as `main = 2.0 - exp Normal`
-- answers. The bound carried back is r >= -0.5, outside exp's range; the inverse does not
-- apply, and the chain answers an impossible 0 also where it is decreasing.
-- Docs task cdf-of-decreasing-chain-above-its-range-is-zero.
expect-failure: wrong-result
cdf(2.5) is impossible

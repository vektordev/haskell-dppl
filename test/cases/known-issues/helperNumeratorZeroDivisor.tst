-- A literal zero divisor whose numerator is a helper's parameter: generate
-- draws Uniform / 0.0 = Infinity, so the CDF is 0 at every finite point, but
-- the call's binding is point-inverted through the infinite factor
-- (c / inf = 0) and answers 1. Bound by a lambda in place the same product is
-- right (arithmetic/zeroDivisorBoundNumeratorCdf); docs task
-- runtime-zero-divisor-probability-disagrees-with-generate.
expect-failure: wrong-result
cdf(-0.5)=(1.0, 0.0)
cdf(0.3)=(1.0, 0.0)

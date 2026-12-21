-- A divisor that is zero only at run time (a helper's parameter): generate
-- draws Uniform / 0.0 = Infinity, so the CDF is 0 at every finite point, but
-- the product inverts through the infinite factor and answers 1. The literal
-- zero is fixed (arithmetic/zeroDivisorCdf); docs task
-- runtime-zero-divisor-probability-disagrees-with-generate.
expect-failure: wrong-result
cdf(0.3)=(1.0, 0.0)

-- A random divisor with a zero in its domain: half the draws are Infinity,
-- the other half Uniform / 2, so CDF(0.3) = 0.5 * 0 + 0.5 * 0.6 = 0.3, but the
-- enumerated product answers 0.8. Docs task
-- runtime-zero-divisor-probability-disagrees-with-generate.
expect-failure: wrong-result
cdf(0.3)=(0.8, 0.0)

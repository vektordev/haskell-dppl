-- phi(0.1) / 0.5 = 0.793905 at dim 2, and the CDF P(x <= 0.1) * 0.3 = 0.161948.
-- g's own parameter is no known value inside its call of f, so fst p is
-- recovered as a hole and the body multiplies it.
-- Docs task helper-coefficient-from-caller-parameter-crashes.
expect-failure: broken
p((0.05, 1.3))=(0.793905, 2.0)
cdf((0.05, 1.3))=(0.161948, 0.0)

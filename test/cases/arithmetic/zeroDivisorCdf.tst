-- Uniform / 0.0 is a point mass at +Infinity: its CDF is 0 at every finite
-- point, and no finite value is possible (task
-- zero-divisor-probability-disagrees-with-generate).
cdf(-0.5)=(0.0, 0.0)
cdf(1e308)=(0.0, 0.0)
p(0.5) is impossible

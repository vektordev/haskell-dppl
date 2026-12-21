-- zeroDivisorCdf with the numerator bound by a draw: still a point mass at
-- +Infinity, so the CDF is 0 at every finite point (task
-- zero-divisor-probability-disagrees-with-generate).
cdf(-0.5)=(0.0, 0.0)
cdf(1e308)=(0.0, 0.0)
p(0.5) is impossible

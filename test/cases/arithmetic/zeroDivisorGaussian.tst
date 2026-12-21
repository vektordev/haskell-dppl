-- A Gaussian divided by zero is no Gaussian: it is -Infinity with
-- P(Normal + 1 < 0) and +Infinity otherwise, so its CDF at every finite point
-- is P(Normal < -1) (task zero-divisor-probability-disagrees-with-generate).
cdf(0.3)=(0.15865525393145707, 0.0)
cdf(-1e308)=(0.15865525393145707, 0.0)

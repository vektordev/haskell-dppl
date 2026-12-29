-- The arms of the drawn pair, x >= -0.25 and y <= 0.3 in each:
-- 0.5 * 0.5987063 * 0.3 + 0.5 * 1.0 * 0.6179114. The two fields are not one
-- product, so the turned bound is a difference of CDFs, P(y) - P(x <= .., y).
cdf((0.5, 1.3))=(0.3987617, 0.0)
cdf((-1.0, 1.3))=(0.2007585, 0.0)
cdf((-2.5, 1.3))=(0.0158475, 0.0)

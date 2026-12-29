cdf(12.0) = (1.0, 0, False)
cdf(9.0) = (0.5, 0, False)
p(9.0) = (0.3989423, 1)
p(12.0) is impossible
-- A decreasing transform complements its operand's CDF: where the operand cannot lie at
-- or below the bound (exp Normal <= -2 at 12.0) the answer is 1, and not impossible
-- (task impossible-branch-dimension-semantics).

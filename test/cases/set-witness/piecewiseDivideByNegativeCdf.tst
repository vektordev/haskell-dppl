-- x / -2.0 parses to x * recip -2.0: the interval transport's direction is
-- the sign of the folded recip (ForwardChaining.staticFloat), here decreasing.
-- cdf(1.0) = P(-2 <= x < 0) = Phi(0) - Phi(-2). The sibling is
-- piecewiseFoldingTransformCdf (task piecewise-nonmonotone-transform-no-cdf).
cdf(1.0)=(0.47724987, 0.0)
cdf(-1.0) is impossible

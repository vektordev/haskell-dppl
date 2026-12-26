-- P(1/x <= s) for x ~ Normal: x < 0 or x >= 1/s for s > 0, 1/s <= x < 0 for
-- s < 0, x < 0 at s = 0. Task recip-comparison-ignores-sign-change.
cdf(0.5)=(0.5227501319481792, 0.0)
cdf(2.0)=(0.8085375387259869, 0.0)
cdf(-0.5)=(0.4772498680518208, 0.0)
cdf(0.0)=(0.5, 0.0)
p(0.5)=(0.21596386605275225, 1.0)

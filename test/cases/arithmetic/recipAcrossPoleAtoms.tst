-- recip of two atoms on either side of its pole: 1/x is -1.0 or 0.5. The CDF
-- splits at the pole and keeps each atom's mass at its own bound. Task
-- recip-comparison-ignores-sign-change.
cdf(-2.0)=(0.0, 0.0)
cdf(-1.0)=(0.5, 0.0)
cdf(0.0)=(0.5, 0.0)
cdf(0.25)=(0.5, 0.0)
cdf(0.5)=(1.0, 0.0)
p(-1.0)=(0.5, 0.0)
p(0.5)=(0.5, 0.0)

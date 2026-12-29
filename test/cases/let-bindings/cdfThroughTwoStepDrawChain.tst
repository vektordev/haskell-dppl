-- The bound is recovered through the steps of the chain. Recomputing u + (-1.3) from
-- the recovered x overshoots -0.2 by a rounding error, which an exact <= turned into a CDF of 0:
-- the slot x was recovered from is not tested again. At -0.3 there is no overshoot.
cdf(-0.9)=(0.0, 0.0)
cdf(-0.3)=(0.714285714, 0.0)
cdf(-0.2)=(0.857142857, 0.0)
cdf(-0.071)=(1.0, 0.0)
cdf(0.1)=(1.0, 0.0)

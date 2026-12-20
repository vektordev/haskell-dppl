-- A point mass drawn in main and passed to a helper keeps its law at the
-- helper's parameter: the closure binds the parameter to the argument's law,
-- value included, so (0.0 * z) + rwv0 is the point 0.0 as it is inline
-- (zeroFactorPlusZero). It answered p(0.0) impossible: the parameter was
-- bound at a bare law, the sum had no known value, and the plus inversion
-- measured the product with the density machinery. Found by the
-- rewrite-invariance net (draw-intro twice, helper-extract); formerly the
-- known-issues pin helperParameterLosesPointMassLaw (task
-- helper-parameter-loses-point-mass-law).
p(0.0)=(1.0, 0.0)
p(0.5) is impossible
cdf(-0.5)=(0.0, 0.0)
cdf(0.0)=(1.0, 0.0)

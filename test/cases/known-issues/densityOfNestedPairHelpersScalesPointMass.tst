-- The Uniform's density, 1.0 at dim 1: the first field is a point mass and has
-- no Jacobian. h takes the drawn pair apart, so f's factor is applied to the
-- value as a whole.
-- Docs task cdf-of-nested-pair-helpers-with-negative-factor-refused.
expect-failure: wrong-result
p((4.0, 2.3))=(0.5, 1.0)

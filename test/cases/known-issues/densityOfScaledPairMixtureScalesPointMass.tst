-- The mass 0.5 of the first arm times the Uniform's density, 0.5 at dim 1. The
-- factor 1/2 of the first slot is applied although that field is a point mass.
-- Docs task density-of-scaled-pair-mixture-scales-point-mass.
expect-failure: wrong-result
p((-2.0, 1.3))=(0.25, 1.0)

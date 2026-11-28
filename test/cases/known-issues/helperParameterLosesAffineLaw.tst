-- A Gaussian argument read twice by a named helper. `draw a = Normal in
-- a + a` answers p(0.5) = (0.19333, dim 1), the density of N(0, 2). Through
-- the helper, main has no probability variant: the affine law of the
-- argument does not reach the helper's parameter. stagediff against the draw
-- spelling diverges first at Modality Inference (pType Bottom vs PNormal).
-- The affine twin of helperParameterLosesPointMassLaw. Verified on dev at
-- compiler fe674c5. Docs-repo task helper-parameter-loses-point-mass-law.
-- Idealized: p(0.5) = (0.19333405840142462, 1.0).
expect-failure: refused "no inference engine applies to the parameter bound by the call of 'twice'"

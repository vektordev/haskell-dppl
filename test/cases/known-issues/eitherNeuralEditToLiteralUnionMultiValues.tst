-- Verified at commit ff75ee7 on dev: an Either-valued neural read, one arm of
-- an if replaced by the literal Right True, crashes discrete-value
-- propagation: unionMultiValues cannot join the literal's
-- MultiDiscretes [VEither (Right (VBool True))] with the read's MultiEither
-- (task either-literal-union-multivalues-shape-mismatch). The same edit over
-- a non-neural Either draw compiles.
-- Idealized: p(Right True) = P(Left) + P(Right True); p(Left 0) = 0.
expect-failure: diagnostic "unionMultiValues: mismatched value-set shapes"

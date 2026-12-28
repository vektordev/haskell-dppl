-- The parameter's one read is computed with: refused at run time, where the
-- inline `draw x = Uniform in (x + 1.0, Uniform)` answers.
-- Docs task marginal-of-param-computed-with-in-one-slot-refused.
expect-failure: broken
p((ANY, 0.5))=(1.0, 1.0)

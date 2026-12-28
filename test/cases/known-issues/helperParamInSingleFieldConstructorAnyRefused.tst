-- A constructor of one field around the parameter: refused at run time, where
-- the inline `draw x = Uniform in (left x, Uniform)` answers.
-- Docs task marginal-of-param-handed-on-refused-in-two-spellings.
expect-failure: broken
p((Left ANY, 0.5))=(1.0, 1.0)

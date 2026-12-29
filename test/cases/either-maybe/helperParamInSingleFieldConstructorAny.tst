-- A constructor of one field around the parameter hands it on to one slot, as
-- the inline `draw x = Uniform in (left x, Uniform)` does.
-- Docs task marginal-of-param-handed-on-refused-in-two-spellings.
p((Left ANY, 0.5))=(1.0, 1.0)
cdf((Left ANY, 0.5))=(0.5, 0.0)
p((Right ANY, 0.5)) is impossible

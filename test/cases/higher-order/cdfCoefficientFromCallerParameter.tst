-- The coefficient is 2.0, whatever the bound of its own slot is: dividing the
-- first bound by the second one answered 0.6 at (1.5, 2.5).
-- Docs task cdf-of-call-with-trailing-argument-drops-other-slots.
cdf((1.5, 2.5))=(0.75, 0.0)
cdf((1.5, 2.0))=(0.75, 0.0)
cdf((1.5, 1.9))=(0.0, 0.0)
p((1.5, 2.0))=(0.5, 1.0)

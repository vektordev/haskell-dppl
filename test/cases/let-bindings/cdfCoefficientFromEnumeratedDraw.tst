-- The coefficient is known in each world, whatever the bound of its slot is.
-- 0.4 * 0.75 at (1.5, 2.5), and 0.4 * 0.75 + 0.6 * 0.5 at (1.5, 3.5).
-- Docs task cdf-of-call-with-trailing-argument-drops-other-slots.
cdf((1.5, 2.5))=(0.3, 0.0)
cdf((1.5, 3.5))=(0.6, 0.0)
cdf((1.5, 1.5))=(0.0, 0.0)

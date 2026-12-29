-- The leading argument of a drawn function is bound around its body.
-- Docs task cdf-of-call-with-trailing-argument-drops-other-slots.
p(((0.8, 0.3), 2.0))=(0.3813878, 2.0)
p(((0.8, 0.3), 2.5)) is impossible
cdf(((0.8, 0.3), 2.0))=(0.1853734, 0.0)
cdf(((0.8, 0.3), 1.0))=(0.0, 0.0)

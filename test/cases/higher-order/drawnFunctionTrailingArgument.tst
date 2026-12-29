-- A function drawn in place, called with an argument after the random one. Its
-- density measured the first slot alone too: 0.5 at (-0.5, 5.0).
-- Docs task cdf-of-call-with-trailing-argument-drops-other-slots.
p((-0.5, -2.0))=(0.5, 1.0)
p((-0.5, 5.0)) is impossible
p((-0.5, ANY))=(0.5, 1.0)
cdf((-0.5, -2.0))=(0.75, 0.0)
cdf((-0.5, -2.1))=(0.0, 0.0)
cdf((-0.5, 5.0))=(0.75, 0.0)

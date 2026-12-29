-- f never reads its last argument, and its parameter a is the caller's a.
-- Docs task cdf-of-call-with-trailing-argument-drops-other-slots.
p((0.0, True))=(0.0797885, 1.0)
p((ANY, True))=(0.4, 0.0)
cdf((0.0, False))=(0.3, 0.0)
cdf((0.0, True))=(0.5, 0.0)

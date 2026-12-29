-- Only an argument f never reads reads v and w, so nothing does.
-- Docs task cdf-of-call-with-trailing-argument-drops-other-slots.
p((2.0, 1.0))=(1.0, 0.0)
p((1.9, 1.0)) is impossible
cdf((2.0, 1.0))=(1.0, 0.0)
cdf((1.9, 1.0))=(0.0, 0.0)

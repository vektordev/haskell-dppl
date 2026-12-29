-- pb n is 3.0 whatever else the reference draws: phi(2 / 3) / 3.
-- Docs task cdf-of-call-with-trailing-argument-drops-other-slots.
p((2.0, 1.5))=(0.1064827, 2.0)
p((2.0, ANY))=(0.1064827, 1.0)
p((2.0, 2.5)) is impossible

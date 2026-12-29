-- P(-0.6 x <= 0.3) * P(y <= 0.7) = Phi(0.5) * 0.7: each field of the pair is
-- read once, and the first bound turns around alone.
-- Docs task cdf-of-call-with-trailing-argument-drops-other-slots.
cdf((0.3, 0.1))=(0.4840237, 0.0)
cdf((0.3, 2.0))=(0.6914625, 0.0)
cdf((0.3, -0.7))=(0.0, 0.0)
p((0.3, 0.1))=(0.5867755, 2.0)

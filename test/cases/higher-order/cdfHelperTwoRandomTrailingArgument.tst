-- P(x >= 0.25) * Phi(0.3) where the third slot, -2.0, is within its bound.
-- Docs task cdf-of-call-with-trailing-argument-drops-other-slots.
cdf((-0.5, (0.3, -2.0)))=(0.4634336, 0.0)
cdf((-0.5, (0.3, -1.0)))=(0.4634336, 0.0)
cdf((-0.5, (0.3, -2.1)))=(0.0, 0.0)
cdf((-0.5, (ANY, -1.5)))=(0.75, 0.0)
p((-0.5, (0.3, -2.0)))=(0.1906939, 2.0)

-- The unread y integrates out to one: phi(0.5) * phi(0.5) / 2. Compiled in g,
-- f's body took g's x, 2.0, for its own, and answered 0.
-- Docs task cdf-of-call-with-trailing-argument-drops-other-slots.
p(((2.5, 2.0), 1.0))=(0.0619750, 2.0)
cdf(((2.5, 2.0), 1.0))=(0.4781203, 0.0)
cdf(((2.5, 1.9), 1.0))=(0.0, 0.0)

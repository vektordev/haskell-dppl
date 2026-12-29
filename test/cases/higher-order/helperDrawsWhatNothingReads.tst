-- The call of g is a known value, but computing it draws a Normal that nothing
-- reads. Its inference function answers; generating it failed the compile.
-- Docs task cdf-of-call-with-trailing-argument-drops-other-slots.
p(((1.5, 1.5), 0.5))=(1.0, 1.0)
p(((1.6, 1.5), 0.5)) is impossible
cdf(((1.6, 1.5), 0.5))=(0.5, 0.0)
cdf(((1.4, 1.5), 0.5))=(0.0, 0.0)

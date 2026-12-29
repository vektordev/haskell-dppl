-- The coefficient is an argument that is 0 where the function is called: the
-- slots are 0.0, 1.0 and b, in both modes. Task
-- zero-coefficient-of-a-draw-makes-support-points-impossible.
p((0.0, (1.0, 0.3))) = (1.0, 1.0)
p((0.0, (1.1, 0.3))) is impossible
p((0.0, (1.0, 1.3))) is impossible
cdf((0.0, (1.0, 0.3))) = (0.3, 0.0)
cdf((0.7, (1.5, 0.3))) = (0.3, 0.0)
cdf((0.7, (0.9, 0.3))) is impossible
cdf((-0.1, (1.5, 0.3))) is impossible

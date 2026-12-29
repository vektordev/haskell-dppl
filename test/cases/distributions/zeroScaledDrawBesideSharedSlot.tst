-- A draw read through a zero coefficient alone is not constrained by its slot:
-- it integrates out, and both slots are x. Recovering y divides by the
-- coefficient, and every point was reported impossible.
-- Task zero-coefficient-of-a-draw-makes-support-points-impossible.
p((0.4, 0.4)) = (0.3682701, 1.0)
p((-1.0, -1.0)) = (0.2419707, 1.0)
p((0.4, 0.5)) is impossible

-- Both slots are x, so (0.4, 0.4) is on the support: `main = draw x = Normal in
-- (x, x)` answers phi(0.4) = 0.3682701 at dim 1. Recovering y divides by the
-- zero coefficient, and the point is reported impossible.
-- Docs task zero-coefficient-of-a-draw-makes-support-points-impossible.
expect-failure: wrong-result
p((0.4, 0.4)) is impossible

-- The factor 1/2 of recovering snd e from either slot is missing. Correct:
-- phi(0.3) / 2 = 0.190694 at dim 2, as without the inner draw.
-- Docs task field-read-twice-in-a-nested-draw-loses-the-jacobian.
expect-failure: wrong-result
p((0.6, (0.5, 0.6)))=(0.381388, 2.0)

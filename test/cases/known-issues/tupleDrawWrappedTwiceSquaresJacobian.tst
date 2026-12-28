-- The factor 1/2 of fst (snd p) * 2.0 is applied twice. Correct: phi(0.4) / 2 =
-- 0.184135 at dim 2.
-- Docs task structured-draw-wrapped-twice-in-one-argument-squares-the-jacobian.
expect-failure: wrong-result
p((0.3, 0.8))=(0.0920675, 2.0)

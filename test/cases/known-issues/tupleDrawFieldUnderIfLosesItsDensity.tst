-- The Normal behind snd e is never measured. Correct: phi(0.7) = 0.31225 at dim 2.
-- Docs task structured-draw-field-read-under-an-if-loses-its-density.
expect-failure: wrong-result
p((0.5, 0.7))=(1.0, 1.0)

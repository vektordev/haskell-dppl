-- The Normal behind snd (snd e) is never measured. Correct: 0.4 phi(0.3) phi(0.9)
-- = 0.040593 at dim 2.
-- Docs task three-field-draw-with-an-equality-test-loses-a-field.
expect-failure: wrong-result
p((True, (0.3, 0.9)))=(0.152555, 1.0)

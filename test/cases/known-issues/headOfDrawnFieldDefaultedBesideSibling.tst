-- The Normal is never measured. Correct: 0.6 phi(0.5) = 0.211239 at dim 1, which
-- `(head [fst p], snd p)` answers at (Just 0.5, True).
-- Docs task structured-draw-field-read-under-an-if-loses-its-density.
expect-failure: wrong-result
p((0.5, True))=(0.6, 0.0)

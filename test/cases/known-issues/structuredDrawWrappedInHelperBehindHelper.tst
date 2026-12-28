-- g is called from k, so its reads have no clauses in k's copy, and the factor
-- 1/2 of the second slot is lost. Correct: 0.7 / 2 = 0.35, as with g called in main.
-- Docs task structured-draw-reread-through-helper-still-drops-field.
expect-failure: wrong-result
p((False, 0.4))=(0.7, 1.0)

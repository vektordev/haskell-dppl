-- The test of snd r has no weight. Correct: 0.4 phi(1.2) = 0.07767 and
-- 0.6 phi(1.2) = 0.11651, both at dim 1, as without the alias.
-- Docs task aliased-structured-draw-equality-test-of-a-field-is-dropped.
expect-failure: wrong-result
p((1.2, True)) is impossible
p((1.2, False))=(0.194186, 1.0)

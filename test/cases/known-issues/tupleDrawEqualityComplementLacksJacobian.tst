-- The False row subtracts the True row without the factor 1/2 of fst e * 2.0.
-- Correct: 0.6 phi(1.2) / 2 = 0.058256.
-- Docs task structured-draw-equality-complement-lacks-the-jacobian.
expect-failure: wrong-result
p((2.4, False))=(0.0194186, 1.0)

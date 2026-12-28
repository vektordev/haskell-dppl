-- The bound on `not r` is carried back to r as if `not` were increasing.
-- Correct: P(r = True) = 0.35 at False and 1.0 at True.
-- Docs task cdf-of-not-through-point-inversion-is-not-flipped.
expect-failure: wrong-result
cdf((1.0, False))=(1.0, 0.0)
cdf((1.0, True))=(0.65, 0.0)

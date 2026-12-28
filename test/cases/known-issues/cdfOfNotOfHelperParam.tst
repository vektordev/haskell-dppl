-- cdfOfNotOfDrawBesideConstant through a helper, where the inline spelling is
-- right. Correct: 0.21 at False and 0.6 at True.
-- Docs task cdf-of-not-through-point-inversion-is-not-flipped.
expect-failure: wrong-result
cdf((0.6, False))=(0.6, 0.0)
cdf((0.6, True))=(0.39, 0.0)

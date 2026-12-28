-- The CDF at (0.5, 1.0) is 0: the second slot is 2.0. The call at `pair Uniform`
-- still awaits an argument, and its CDF is the witnessed slot's alone. The
-- spellings `draw x = Uniform in pair x 2.0` and `(Uniform, 2.0)` answer 0.
-- Docs task cdf-of-call-with-trailing-argument-drops-other-slots.
expect-failure: wrong-result
cdf((0.5, 1.0))=(0.5, 0.0)

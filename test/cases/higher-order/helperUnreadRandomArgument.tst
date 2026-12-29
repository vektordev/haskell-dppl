-- An argument the function never reads integrates out to one, between read
-- arguments and in a call that is a known value otherwise. The compile stopped
-- on it: the call was generated, which draws the argument.
-- Docs task cdf-of-call-with-trailing-argument-drops-other-slots.
p(((2.0, 0.3), 1.5))=(1.0, 1.0)
p(((2.0, 0.3), 1.0)) is impossible
cdf(((2.0, 0.3), 1.5))=(0.3, 0.0)
cdf(((1.9, 0.3), 1.5))=(0.0, 0.0)
p(((ANY, 0.3), ANY))=(1.0, 1.0)

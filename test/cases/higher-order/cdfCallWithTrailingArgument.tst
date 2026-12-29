-- The call at `pair Uniform` still awaits an argument. Its CDF measures the slot
-- the parameter is recovered from and the others: the second one is 2.0.
-- Docs task cdf-of-call-with-trailing-argument-drops-other-slots.
cdf((0.5, 1.0))=(0.0, 0.0)
cdf((0.5, 2.0))=(0.5, 0.0)
cdf((0.5, 3.0))=(0.5, 0.0)
cdf((ANY, 1.0))=(0.0, 0.0)
cdf((ANY, 2.0))=(1.0, 0.0)
cdf((0.5, ANY))=(0.5, 0.0)
p((0.5, 2.0))=(1.0, 1.0)

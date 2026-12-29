-- The slot of the total read is met by construction where it holds a payload.
-- Observed Nothing it has none, and is compared as it is.
-- Docs task cdf-of-call-with-trailing-argument-drops-other-slots.
cdf((Nothing, 1.0))=(0.6, 0.0)
cdf((Just 0.5, 1.0))=(0.2, 0.0)
cdf((Just 0.5, 0.9))=(0.0, 0.0)
p((Just 0.5, 1.0))=(0.4, 1.0)

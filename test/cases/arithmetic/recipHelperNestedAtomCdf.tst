-- A helper of a recip of a recip, of a value that may be exactly 0. There the
-- inner recip is infinite and the result 0, so cdf(0.0) = 0.4 is refused at run
-- time (TestRejection); the other bounds are answered.
-- Task recip-helper-cdf-over-refused-on-one-signed-support.
cdf(-0.5)=(0.0, 0.0)
cdf(0.5)=(0.8, 0.0)
cdf(2.0)=(1.0, 0.0)

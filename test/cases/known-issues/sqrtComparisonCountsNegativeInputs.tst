-- sqrt of a negative number is NaN, and NaN < 1.0 is False: P(True) = P(0 <= Normal < 1)
-- = 0.3413447, P(False) = 0.6586553. The comparison reads P(Normal < 1). The other
-- direction, sqrt Normal > 1.0, is right. Docs task
-- cdf-through-log-and-sqrt-counts-inputs-outside-their-domain.
expect-failure: wrong-result
p(True)=(0.8413447, 0)
p(False)=(0.1586553, 0)

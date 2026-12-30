-- log of a negative number is NaN, which is <= nothing, so P(log Normal <= 0) =
-- P(0 <= Normal <= 1) = 0.3413447. The CDF is read at the inverse's point alone,
-- P(Normal <= 1), and counts the draws that gave NaN. sqrt does the same. Docs task
-- cdf-through-log-and-sqrt-counts-inputs-outside-their-domain.
expect-failure: wrong-result
cdf(0.0)=(0.8413447, 0)

-- data-structures/cdfHeadOfListHelper with a `case` in the helper: the density answers,
-- the CDF is refused. Correct is 0.3 / 0.7. Inline, on the list literal, both answer.
-- Task drawn-either-continuous-payload-cdf-and-sum-refused.
expect-failure: refused "no set-valued inverse in cumulative mode"
cdf(0.3)=(0.428571429, 0.0)

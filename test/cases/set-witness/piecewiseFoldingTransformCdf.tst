-- A piecewise transform whose two arms are each monotone but fold onto the
-- same range [0, inf). The CDF is one interval per arm, {x : f(x) <= c} =
-- [-c/2, 0) u [0, c]. The left arm multiplies by the closed constant
-- expression 0.0 - 2.0, not a literal, so its interval transport's direction
-- comes from folding that expression (ForwardChaining.staticFloat). Was the
-- known-issues pin piecewiseNonMonotoneTransformNoCdf ("has no set-valued
-- inverse in cumulative mode") until task piecewise-nonmonotone-transform-no-cdf.
p(1.0)=(0.41800339, 1.0, False)
p(-1.0) is impossible
cdf(1.0)=(0.53280721, 0.0)
cdf(0.5)=(0.29016879, 0.0)

-- aliasInLambdaPassedToNestedLambda with a computed let value (x + 1.0) read
-- by the inner lambda, plus an alias of its own parameter: the inner
-- application's copy needs the let's value under the outer copy's tag. It
-- crashed the same way at 438832e. Density of 3 * Uniform: 1/3 on [0, 3].
p(1.5)=(0.3333333333333333, 1.0)
p(2.5)=(0.3333333333333333, 1.0)
p(4.0) is impossible
cdf(1.5)=(0.5, 0.0)

-- hoNestedLambdas with an alias (draw x2 = x) between the curried lambdas of
-- the function argument, the AliasIntro rewrite at x. At 6ce80d3 and 438832e
-- forward chaining crashed: "constructEquivalenceClauses: expected chain name
-- ast8 to be a Lambda" (the applied callee f 2.0 is equivalent to the let,
-- not to a lambda). Docs task
-- alias-in-lambda-passed-to-nested-lambda-application-crashes-constructEquivalenceClauses.
p(1.5)=(0.5, 1.0)
p(3.0) is impossible
p(-1.0) is impossible
cdf(1.5)=(0.75, 0.0)

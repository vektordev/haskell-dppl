-- ouChainRecursive with an alias of the time parameter between step's curried
-- lambdas, the AliasIntro rewrite at \t. At 6ce80d3 the rewrite sweep timed
-- out on it (20 s) when AliasIntro was promoted to a hard failure; the values
-- are ouChainRecursive's. Docs task
-- alias-of-recursive-helper-time-parameter-times-out-in-ou-chain.
p([0.0, 0.0, 0.0])=(0.25397454, 3.0)
p([0.5, 0.2, -0.1])=(0.16909049, 3.0)
p([1.0, 0.9, 0.81])=(0.15404335, 3.0)
p([1.0, 0.9]) is impossible
p([1.0, 0.9, 0.81, 0.5]) is impossible

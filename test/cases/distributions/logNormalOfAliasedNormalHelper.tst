-- exp of a call whose callee aliases its parameter through a draw: main is
-- LogNormal(1, 1). The lognormal extractor reads the exponent with the
-- scalar Normal extractor, which enters a call with constant arguments and
-- the draw inside it as the bindings they are; it read a call only through
-- the helper's normal function, which a body with a draw has none of, and
-- refused (task alias-of-lognormal-scale-parameter-refuses-extract-params,
-- the Normal-operand twin of logNormalThroughFunctionAliased).
p(1.0)=(0.2419707, 1.0)
p(2.0)=(0.1902978, 1.0)
p(-1.0) is impossible
cdf(1.0)=(0.1586553, 0.0)
cdf(2.718281828459045)=(0.5, 0.0)

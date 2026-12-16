-- logNormalThroughFunction with the callee's parameter aliased through a
-- draw (the alias-introduction rewrite): main is LogNormal(0, sqrt 13). The
-- lognormal catch-all reads the product's factors with the lognormal
-- extractor, which enters a call with constant arguments, and the draw
-- inside it, as the bindings they are; it read a call only through the
-- helper's normal function, which a body with a draw has none of, and
-- refused (task alias-of-lognormal-scale-parameter-refuses-extract-params).
p(1.0)=(0.1106467, 1.0, False)
p(2.0)=(0.0543104, 1.0)
p(-1.0) is impossible
cdf(1.0)=(0.5, 0.0)
cdf(2.0)=(0.5762246, 0.0)

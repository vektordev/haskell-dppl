-- Verified at commit 26070ad on dev: a CDF through recip in a named helper is
-- refused (task recip-comparison-ignores-sign-change refuses every cumulative
-- point-inversion chain through recip's inverse), even where the operand's
-- support never crosses the pole. Uniform is positive, so the one-sided answer
-- was right: cdf(2.0) = P(x >= 0.5) = 0.5. The inline spelling recip Uniform
-- answers. Docs-repo task recip-helper-cdf-over-refused-on-one-signed-support.
-- Idealized: cdf(2.0) = (0.5, 0.0), cdf(-1.0) = (0.0, 0.0).
expect-failure: refused "read through recip"

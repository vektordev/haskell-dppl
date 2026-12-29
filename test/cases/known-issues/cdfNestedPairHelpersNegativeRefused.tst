-- P(x <= 0.25) * P(y <= 0.3): the two negative factors cancel. h takes the
-- drawn pair apart, so the value f reads does not show its fields.
-- Docs task cdf-of-nested-pair-helpers-with-negative-factor-refused.
expect-failure: refused "the value is made where its fields do not show"
cdf((0.5, 2.3))=(0.1796119, 0.0)

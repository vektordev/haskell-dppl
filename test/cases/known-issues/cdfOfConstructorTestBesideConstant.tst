-- True is the top of the Bool order, so the bound holds always: 1.0, as
-- `draw e = .. in isLeft e` answers. The probability of the point is measured.
-- Docs task cdf-of-constructor-test-beside-a-slot-is-its-probability.
expect-failure: wrong-result
cdf((True, 1.0))=(0.4, 0.0)

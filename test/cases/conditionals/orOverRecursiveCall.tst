-- `||` whose right operand is the recursive call. Was refused ("found no way
-- to convert to IR in probability mode (pType Integrate)" plus a raw Expr
-- dump): the `or` grid needs both operands tagged, and the call carries no
-- tag. Compiled as its `if A then True else ex (n - 1)` spelling since docs
-- task connective-over-record-with-continuous-field-refused. 1 - 0.7^3.
-- Docs tasks enumerable-operand-beside-independent-random-call (the `||` row),
-- fuzz-admission-over-promises (item 2).
p(True)=(0.657, 0.0)
p(False)=(0.343, 0.0)
cdf(False)=(0.343, 0.0)
cdf(True)=(1.0, 0.0)

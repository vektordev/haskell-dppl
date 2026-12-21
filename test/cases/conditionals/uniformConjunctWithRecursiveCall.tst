-- A Bool conjunction of a fresh `Uniform < cut` with a call of a recursive
-- Bool helper, `(Uniform < cut) && (cf n k)`, got no probability function:
-- "found no way to convert to IR in probability mode (pType Integrate)" at
-- the `and` node. The `and` grid needs both operands tagged DiscreteValues;
-- `Uniform < cut` is ({True, False}), the application `cf n k` carries no
-- tag. A non-recursive Bool helper in the same place compiles. The nested-if
-- spelling `if cf n k then Uniform < cut else False` answers 0.105 (the
-- idealized value below), so it is a cost-free workaround. Same family as
-- uniform-conjunct-with-param-equality-refused, whose fix (0ac32d0) tagged
-- `eq` only. Verified at haskell-dppl dev ea44c4fe (interpreter; Python
-- emits no forward). Found by experiments_nest llm-decoding-operator-stack
-- (compile-table row 7: soft guard && lookahead, per-value refused); docs
-- task uniform-conjunct-with-recursive-call-refused. Compiled as its `if`
-- spelling since docs task
-- connective-over-record-with-continuous-field-refused.
-- cf 0 2 = 0.3 * cf 1 1 = 0.3 * 0.7 = 0.21; P(True | cut 0.5) = 0.105.
-- cf 1 1 = 0.7, P(True | cut 0.2) = 0.14.
p(True, 0.5, 0, 2)=(0.105, 0.0)
p(True, 0.2, 1, 1)=(0.14, 0.0)
p(False, 0.5, 0, 2)=(0.895, 0.0)

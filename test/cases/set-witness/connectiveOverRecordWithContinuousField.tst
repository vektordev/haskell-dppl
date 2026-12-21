-- `&&` over two tests of one draw of a record whose type has a Float field
-- (never read). Was refused ("the call of 'both' ... has no inference rule
-- for its arguments h (random)", generate-only code): the accessor reads had
-- no {True, False} tag, so the conjunction marginalised two infinite-support
-- operands. Reduced from an external thesis's CLEVR classifiers. Its `||`,
-- inline, `if` and sum-type spellings are the sibling
-- connectiveOverRecordWithContinuousField* pairs, which must agree with it.
-- Docs task connective-over-record-with-continuous-field-refused.
p(True)=(0.15, 0.0)
p(False)=(0.85, 0.0)
cdf(False)=(0.85, 0.0)
cdf(True)=(1.0, 0.0)

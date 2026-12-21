-- The sum-type form of connectiveOverRecordWithContinuousField, as in the
-- CLEVR cons scenes: `||` over two constructor tests of one draw of a sum
-- whose other constructor has a Float field. Was refused like the record
-- form. Docs task connective-over-record-with-continuous-field-refused.
p(True)=(0.3, 0.0)
p(False)=(0.7, 0.0)
cdf(False)=(0.7, 0.0)
cdf(True)=(1.0, 0.0)

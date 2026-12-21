-- `&&` of two independent random Bools neither of which has an enumerable
-- domain (constructor tests of sums with a Float payload): compiled as
-- `if a then b else False`, 0.5 * 0.3. Was Bottom (the floor needs a finite
-- side). Docs task connective-over-record-with-continuous-field-refused.
p(True)=(0.15, 0.0)
p(False)=(0.85, 0.0)
cdf(False)=(0.85, 0.0)
cdf(True)=(1.0, 0.0)

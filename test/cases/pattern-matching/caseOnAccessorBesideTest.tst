-- caseOnAccessor beside other reads of the draw.
-- Task no-partial-functions-total-adt-accessors.
p((True, (False, 0.5)))=(0.0985783, 1.0, False)
p((False, (False, 0.5)))=(0.1478674, 1.0, False)
p((False, (True, 7.0)))=(0.3000000, 0.0, False)
p((True, (True, 7.0))) is impossible
p((True, (ANY, ANY)))=(0.2800000, 0.0, False)

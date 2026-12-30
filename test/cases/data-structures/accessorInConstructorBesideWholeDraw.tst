-- accessorInMaybeBesideWholeDraw with a user constructor for the Maybe: the tested object's
-- witness and the whole object's meet field by field below Cel.
-- Task no-partial-functions-total-adt-accessors.
p((True, Just (O Green 0.542)))=(0.04133341, 1.0, False)
p((True, Just (O ANY 0.542)))=(0.06888902, 1.0, False)
p((True, Just ANY))=(0.2, 0.0, False)
p((False, Just Nil))=(0.2, 0.0, False)
p((False, Nothing))=(0.6, 0.0, False)
p((False, Just (O Green 0.542))) is impossible

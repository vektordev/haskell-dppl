-- accessorInMaybeBesideWholeDraw with the tested value behind a pair. Its witness is
-- bound step by step, and each step passes a wildcard on: that none is one is read off
-- what it is bound to.
-- Task no-partial-functions-total-adt-accessors.
p((Just True, Just (Obj 0.5)))=(0.1267435, 1.0, False)
p((Just False, Just Nil))=(0.24, 0.0, False)
p((Nothing, Nothing))=(0.4, 0.0, False)
p((Just False, Just (Obj 0.5))) is impossible

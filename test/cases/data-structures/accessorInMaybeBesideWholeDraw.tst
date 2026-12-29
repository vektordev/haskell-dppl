-- A test inside a Maybe beside the whole of it, over an outer draw: the two witnesses
-- merge field by field below the Just. Taken whole, the first dropped the density.
-- Task no-partial-functions-total-adt-accessors.
p((Just True, Just (Obj Red 0.5)))=(0.0506970, 1.0, False)
p((Just False, Just Nil))=(0.2400000, 0.0, False)
p((Nothing,Nothing))=(0.4000000, 0.0, False)
p((Just True, Just (Obj Green 0.5)))=(0.0760455, 1.0, False)
p((ANY, Just (Obj Red 0.5)))=(0.0506970, 1.0, False)
p((Just True,ANY))=(0.3600000, 0.0, False)
p((Just False, Just (Obj Red 0.5))) is impossible

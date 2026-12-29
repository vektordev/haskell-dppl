-- A field of a record slot read twice, one of the reads left open: the other still
-- constrains it.
-- Task no-partial-functions-total-adt-accessors.
p((Green, (Just 0.134, Just ANY)))=(0.525, 1.0, False)
p((Red, (Just 0.134, Just ANY)))=(0.175, 1.0, False)
p((Red, (Nothing, Nothing)))=(0.3, 0.0, False)
p((Green, (Just 0.134, Just Red))) is impossible

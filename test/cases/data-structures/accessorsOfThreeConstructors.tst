-- Reads of the fields of different constructors: at most one is a Just.
-- Task no-partial-functions-total-adt-accessors.
p((Just 0.5, (Nothing, (Nothing, False))))=(0.1056196, 1.0, False)
p((Nothing, (Just 0.25, (Just True, False))))=(0.0700000, 1.0, False)
p((Nothing, (Nothing, (Nothing, True))))=(0.3500000, 0.0, False)
p((Nothing, (Just ANY, (Just False, ANY))))=(0.2800000, 0.0, False)
p((Nothing, (Nothing, (Nothing, False)))) is impossible
p((Just 0.5, (Just 0.25, (Nothing, False)))) is impossible

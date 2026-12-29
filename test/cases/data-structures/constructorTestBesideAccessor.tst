-- A constructor test beside a total read of one draw: the test knows the constructor
-- only, and taken for the whole it dropped the density.
-- Task no-partial-functions-total-adt-accessors.
p((True, (Just 0.5, False)))=(0.2464457, 1.0, False)
p((False, (Nothing, True)))=(0.3000000, 0.0, False)
p((ANY, (Just 0.5, ANY)))=(0.2464457, 1.0, False)
p((True, (ANY, ANY)))=(0.7000000, 0.0, False)
p((True, (Nothing, False))) is impossible
p((False, (Just 0.5, True))) is impossible

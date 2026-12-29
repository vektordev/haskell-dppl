-- The same of the slots of a record.
-- Task no-partial-functions-total-adt-accessors.
p((Just 0.5, (Just (-1.0), True)))=(0.0238531, 2.0, False)
p((Just 0.5, (Nothing, True)))=(0.1478674, 1.0, False)
p((Nothing, (Just 0.2, False)))=(0.0469251, 1.0, False)
p((Nothing, (Nothing, ANY)))=(0.1800000, 0.0, False)
p((ANY, (Just 0.2, True)))=(0.1094920, 1.0, False)

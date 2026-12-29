-- Two tests that leave only a constructor the draw never makes: the arm is impossible,
-- and the other one's density stands.
-- Task no-partial-functions-total-adt-accessors.
p((False, (Nothing, 0.0)))=(0.1994711, 1.0, False)
p((True, (Nothing, 0.0)))=(0.3, 0.0, False)
p((False, (Just True, 0.0)))=(0.14, 0.0, False)

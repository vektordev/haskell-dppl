-- A field read off the observation may be open: Con 0.62 ANY equals the Con ANY End that
-- a failed test takes away, and is yet not all of it.
-- Task no-partial-functions-total-adt-accessors.
p((Just ANY, (0.62, False)))=(0.24, 1.0, False)
p((Just ANY, (0.62, True)))=(0.36, 1.0, False)
p((Just (Con ANY ANY), (0.62, False)))=(0.24, 1.0, False)
p((ANY, (0.62, False)))=(0.24, 1.0, False)
p((Just End, (0.62, False))) is impossible
p((Nothing, (7.0, False)))=(0.4, 0.0, False)

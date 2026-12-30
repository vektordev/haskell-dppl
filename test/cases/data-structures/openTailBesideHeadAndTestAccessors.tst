-- openTailBesideHeadAndTest spelled with the accessors.
-- Task no-partial-functions-total-adt-accessors.
p((Just ANY, (0.62, False)))=(0.24, 1.0, False)
p((Just ANY, (0.62, True)))=(0.36, 1.0, False)
p((Just (Con ANY ANY), (0.62, False)))=(0.24, 1.0, False)
p((Just End, (0.62, False))) is impossible

-- Two total reads in a helper that is also handed a coin it never reads.
-- Task no-partial-functions-total-adt-accessors.
p((Just Red, Just Red))=(0.12, 0.0, False)
p((Nothing, Nothing))=(0.7, 0.0, False)
p((Nothing, Just Red)) is impossible

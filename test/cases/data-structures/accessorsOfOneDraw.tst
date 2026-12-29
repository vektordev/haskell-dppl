-- Two total reads of one draw, each keeping what it knows.
-- Task no-partial-functions-total-adt-accessors.
p((Just 0.5, Just Red))=(0.0985783, 1.0, False)
p((Just 0.5, Just ANY))=(0.2464457, 1.0, False)
p((Just ANY, Just Green))=(0.4200000, 0.0, False)
p((Nothing, Nothing))=(0.3000000, 0.0, False)
p((ANY, Just Red))=(0.2800000, 0.0, False)
p((Just 0.5, Nothing)) is impossible
p((ANY, ANY))=(1.0000000, 0.0, False)

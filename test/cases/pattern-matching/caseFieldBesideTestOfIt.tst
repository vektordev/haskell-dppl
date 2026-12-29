-- A field handed on by one case and tested by another. Whether the observed field is
-- the one the test takes away is asked under the bindings of its witness.
-- Task no-partial-functions-total-adt-accessors.
p((Just 2, False))=(0.75, 0.0, False)
p((Just 1, True))=(0.25, 0.0, False)
p((Just 1, False)) is impossible
p((ANY, True))=(0.25, 0.0, False)

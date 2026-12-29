-- The False row subtracts the True row, whose factor 1/2 of fst e * 2.0 was left out
-- (0.0194186). 0.6 phi(1.2) / 2 and 0.4 phi(1.2) / 2. Fixed with task
-- no-partial-functions-total-adt-accessors.
p((2.4, False))=(0.0582558, 1.0)
p((2.4, True))=(0.0388372, 1.0)

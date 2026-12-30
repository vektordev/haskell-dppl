-- A density guarded by a bound on its slot, where the slot is open: batched code evaluates
-- the bound whatever the wildcard test before it says.
-- Task no-partial-functions-total-adt-accessors.
p((ANY, True), (2, [0.3, 0.7, 0.4, 0.6, 0.5, 1.0, 0.2, 0.8, 0.25, 0.75, -1.0, 0.5]))=(0.2945182, 0.0, False)
p((ANY, False), (2, [0.3, 0.7, 0.4, 0.6, 0.5, 1.0, 0.2, 0.8, 0.25, 0.75, -1.0, 0.5]))=(0.7054818, 0.0, False)
p((Just 0.2, True), (2, [0.3, 0.7, 0.4, 0.6, 0.5, 1.0, 0.2, 0.8, 0.25, 0.75, -1.0, 0.5]))=(0.1067886, 1.0, False)
p((Just ANY, True), (2, [0.3, 0.7, 0.4, 0.6, 0.5, 1.0, 0.2, 0.8, 0.25, 0.75, -1.0, 0.5]))=(0.1178073, 0.0, False)
p((Just ANY, ANY), (2, [0.3, 0.7, 0.4, 0.6, 0.5, 1.0, 0.2, 0.8, 0.25, 0.75, -1.0, 0.5]))=(0.28, 0.0, False)
p((Nothing, True), (2, [0.3, 0.7, 0.4, 0.6, 0.5, 1.0, 0.2, 0.8, 0.25, 0.75, -1.0, 0.5]))=(0.1767109, 0.0, False)
p((Just 0.5, True), (2, [0.3, 0.7, 0.4, 0.6, 0.5, 1.0, 0.2, 0.8, 0.25, 0.75, -1.0, 0.5])) is impossible

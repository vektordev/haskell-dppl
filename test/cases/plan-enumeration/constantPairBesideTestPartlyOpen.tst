-- A constant pair of which the query leaves a part open.
-- Task no-partial-functions-total-adt-accessors.
p((True, (ANY, 2)), (2, [0.3, 0.7, 0.4, 0.6, 0.5, 1.0, 0.2, 0.8, 0.25, 0.75, -1.0, 0.5]))=(0.7, 0.0, False)
p((True, (ANY, ANY)), (2, [0.3, 0.7, 0.4, 0.6, 0.5, 1.0, 0.2, 0.8, 0.25, 0.75, -1.0, 0.5]))=(0.7, 0.0, False)
p((False, (True, ANY)), (2, [0.3, 0.7, 0.4, 0.6, 0.5, 1.0, 0.2, 0.8, 0.25, 0.75, -1.0, 0.5]))=(0.3, 0.0, False)
p((True, (False, ANY)), (2, [0.3, 0.7, 0.4, 0.6, 0.5, 1.0, 0.2, 0.8, 0.25, 0.75, -1.0, 0.5])) is impossible

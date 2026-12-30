-- A nested pair left open as a whole.
-- Task no-partial-functions-total-adt-accessors.
p((False, ANY), (2, [0.3, 0.7, 0.4, 0.6, 0.5, 1.0, 0.2, 0.8, 0.25, 0.75, -1.0, 0.5]))=(0.7200000, 0.0, False)
p((ANY, (ANY, True)), (2, [0.3, 0.7, 0.4, 0.6, 0.5, 1.0, 0.2, 0.8, 0.25, 0.75, -1.0, 0.5]))=(0.4200000, 0.0, False)
p((True,(ANY,True)), (2, [0.3, 0.7, 0.4, 0.6, 0.5, 1.0, 0.2, 0.8, 0.25, 0.75, -1.0, 0.5])) is impossible

-- A Maybe slot left open as a whole: its tests and payload are read off nothing.
-- Task no-partial-functions-total-adt-accessors.
p((False, ANY), (2, [0.3, 0.7, 0.4, 0.6, 0.5, 1.0, 0.2, 0.8, 0.25, 0.75, -1.0, 0.5]))=(0.72, 0.0, False)
p((True, ANY), (2, [0.3, 0.7, 0.4, 0.6, 0.5, 1.0, 0.2, 0.8, 0.25, 0.75, -1.0, 0.5]))=(0.28, 0.0, False)
p((ANY, ANY), (2, [0.3, 0.7, 0.4, 0.6, 0.5, 1.0, 0.2, 0.8, 0.25, 0.75, -1.0, 0.5]))=(1, 0.0, False)
p((ANY, Nothing), (2, [0.3, 0.7, 0.4, 0.6, 0.5, 1.0, 0.2, 0.8, 0.25, 0.75, -1.0, 0.5]))=(0.2, 0.0, False)
p((ANY,Just ANY), (2, [0.3, 0.7, 0.4, 0.6, 0.5, 1.0, 0.2, 0.8, 0.25, 0.75, -1.0, 0.5]))=(0.8, 0.0, False)

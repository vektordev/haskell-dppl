-- One Gaussian leaf observed twice. A query that leaves the first open raised on the
-- comparison of the two points ("Approx can only evaluate on two floats").
-- Task no-partial-functions-total-adt-accessors.
p((Just ANY, 0.787), (2, [0.784, 0.216, 0.25, 0.75, -1.0, 1.0]))=(0.0174555, 1.0, False)
p((Just 0.787, ANY), (2, [0.784, 0.216, 0.25, 0.75, -1.0, 1.0]))=(0.0174555, 1.0, False)
p((Just 0.787, 0.8), (2, [0.784, 0.216, 0.25, 0.75, -1.0, 1.0])) is impossible
p((Nothing, 7.0), (2, [0.784, 0.216, 0.25, 0.75, -1.0, 1.0]))=(0.784, 0.0, False)

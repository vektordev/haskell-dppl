-- Two reads that both answer Nothing exclude one constructor of each component; the
-- pairs that both exclude were taken away twice, or the second read was ignored.
-- Task no-partial-functions-total-adt-accessors.
p((Nothing, Nothing))=(0.4550000, 0.0, False)
p((Just 0.5, Nothing))=(0.0686527, 1.0, False)
p((Nothing, Just 0.25))=(0.2450000, 1.0, False)
p((ANY, Nothing))=(0.6500000, 0.0, False)

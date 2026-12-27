-- A tuple-valued draw read back by projection, with fresh noise added to one
-- projection. Every query stops at run time with "Minus can only subtract two
-- numbers (of the same type): (VFloat 0.0,VAny)" (-O 0: the same on Plus),
-- although the query holds no ANY. With two scalar draws the program answers.
-- The row is the idealized value, N(0; 0, var 2) * N(0; 0, 1). Verified on dev
-- at compiler 20f459ab. Docs-repo task
-- tuple-draw-projection-plus-noise-crashes-on-any.
expect-failure: broken
p((0.0, 0.0))=(0.11253953951963828, 2.0)

-- A list-valued draw read back at two positions. Every query stops at run
-- time with "head must be called on a list: VAny" (at -O 0 too), although
-- the query holds no ANY. One read alone (`head (tail xs)`) answers. The row
-- is the idealized value, the product of the two fields' densities. Verified
-- on dev at compiler fe674c5. Docs-repo task
-- list-draw-read-at-two-positions-crashes-on-any.
expect-failure: broken
p((0.1, 0.2))=(0.15522539354583076, 2.0)

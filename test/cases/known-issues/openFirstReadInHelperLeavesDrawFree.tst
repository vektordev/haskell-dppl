-- Idealized (0.3682701, 1.0), as at (0.4, ANY) and as main = draw y = Normal in
-- (y, y) answers: the read in the open slot is the one taken.
-- Docs task open-first-read-in-a-helper-leaves-the-draw-unconstrained.
expect-failure: wrong-result
p((ANY, 0.4)) = (1.0, 0.0)

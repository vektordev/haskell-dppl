expect-failure: diagnostic "Forward chaining failed to find a solution"
p([[0, 1], [1, 2]], [0, 1])=(0.3, 0.0)
p([[0, 0], [1, 1]], [0, 1])=(0.42, 0.0)
p([[0, 1], [0, 1]], [0, 1])=(0.28, 0.0)
p([[0, 1], [1, 1]], [0, 1])=(0.0, 0.0)
-- Idealized rows. a: every row q + r; not a, b: every row q; neither: every
-- row r. Task map-lambda-over-shared-draw-refused.

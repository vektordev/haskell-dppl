expect-failure: diagnostic "no inversion path could be constructed for variable"
p([2, 3], [1, 2])=(0.3, 0.0)
p([3, 4], [1, 2])=(0.7, 0.0)
p([2, 4], [1, 2])=(0.0, 0.0)
-- Idealized rows: h is one draw shared by every element. Task
-- map-lambda-over-shared-draw-refused.

expect-failure: diagnostic "Forward chaining failed to find a solution"
p([True, True], [0, 1])=(0.18, 0.0)
p([True, True], [0, 0])=(0.3, 0.0)
p([True, False], [0, 0])=(0.0, 0.0)
-- Idealized rows: h is one draw shared by every element. Task
-- map-lambda-over-shared-draw-refused.

expect-failure: refused "has no inverse in its parameter"
p([1.5])=(0.3, 1.0)
p([2.5])=(0.7, 1.0)
-- Idealized: h = 1 puts x = 0.5 (density 1) at weight 0.3; h = 2 puts
-- x = -0.5 outside Uniform's support. Task
-- map-closure-over-local-random-list-refused.

-- A coin drawn between a Uniform and its reads. With the two draws swapped both
-- queries answer the rows below. Docs-repo task
-- enumerable-draw-between-a-draw-and-its-reads-refuses-it.
expect-failure: broken
p((0.2, True))=(0.3, 1.0)
p((0.2, False))=(0.7, 1.0)

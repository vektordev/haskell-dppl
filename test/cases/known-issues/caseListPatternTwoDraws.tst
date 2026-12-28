-- A list pattern over drawn elements: known-issues/listTailTestDropsHeadDensity
-- through the two length tests of `[a, b]`. The list has exactly two elements,
-- so the second arm has mass 0 and the correct answers are (1.0, 1.0) at 0.5
-- and impossible at 1.5. Before `draw` refused patterns that can fail, `draw
-- [a, b] = [Uniform, Normal] in a` was refused for want of an engine (task
-- list-pattern-draw-has-no-density). Docs-repo task
-- test-of-drawn-list-tail-drops-head-density.
expect-failure: wrong-result
p(0.5)=(1.0, 0.0)
p(1.5)=(1.0, 0.0)

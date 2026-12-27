-- A list pattern on a draw. `draw xs = [Uniform, Normal] in head xs` answers,
-- and so does the tuple pattern. The pattern's closing [] desugars to a
-- run-time length test, a further reader of the drawn list. Verified on dev at
-- compiler 20f459ab. Docs-repo task list-pattern-draw-has-no-density.
expect-failure: broken
p(0.5)=(1.0, 1.0)

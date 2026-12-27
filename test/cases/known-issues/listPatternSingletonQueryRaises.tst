-- The one-element twin of listPatternDrawRefused. It compiles, and the query
-- then stops with "RHS of letin is longer than LHS", although the lengths
-- match. Verified on dev at compiler 20f459ab. Docs-repo task
-- list-pattern-draw-has-no-density.
expect-failure: broken
p(0.0)=(0.3989422804014327, 1.0)

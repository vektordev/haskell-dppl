-- constructorTestOfTupleComponentDropsDensity with a list for the tuple. Correct
-- is 0.2793 at dim 1 and 0.3 at 5.0. Docs-repo task
-- constructor-test-on-component-of-drawn-tuple-drops-density.
expect-failure: wrong-result
p(0.0)=(0.7, 0.0)
p(5.0)=(1.0, 0.0)

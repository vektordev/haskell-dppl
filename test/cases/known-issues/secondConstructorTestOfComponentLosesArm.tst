-- Two constructor tests of one component of a drawn tuple: the arm of the second has no
-- mass. Correct is 0.7 at 3.0. Docs task
-- constructor-test-on-component-of-drawn-tuple-drops-density.
expect-failure: wrong-result
p(3.0)=(0.0, 0.0)

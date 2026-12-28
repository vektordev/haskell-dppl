-- A constructor test on a component of a drawn tuple, beside a read of the
-- constructor's continuous field. Correct is 0.7 * phi(0) = 0.2793 at dim 1 and
-- 0.3 at 5.0; the density is dropped. `draw a = obj in if isObj a ..` is right.
-- Docs-repo task constructor-test-on-component-of-drawn-tuple-drops-density.
expect-failure: wrong-result
p(0.0)=(0.7, 0.0)
p(5.0)=(1.0, 0.0)

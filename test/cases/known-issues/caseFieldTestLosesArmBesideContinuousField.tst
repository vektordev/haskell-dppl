-- constructorTestThenFieldTestBesideContinuousField as a `case`, the field read
-- in both arms. The Green arm's mass is lost: correct is 0.42 * phi(1) = 0.1016
-- at 11.0. The Red arm (0.0) and Nil (20.0) are right. Docs-repo task
-- constructor-test-then-field-test-beside-continuous-field-loses-mass.
expect-failure: wrong-result
p(11.0)=(0.0, 1.0)
p(0.0)=(0.1117038, 1.0)
p(20.0)=(0.3, 0.0)

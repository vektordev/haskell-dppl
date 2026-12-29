-- constructorTestThenFieldTestBesideContinuousField as a `case`, the field read
-- in both arms. The Green arm's mass was lost (0.0 at 11.0). Fixed with task
-- no-partial-functions-total-adt-accessors.
p(11.0)=(0.1016277, 1.0)
p(0.0)=(0.1117038, 1.0)
p(20.0)=(0.3, 0.0)

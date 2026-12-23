-- One draw of a sum type with a continuous field, tested for its constructor and then for
-- a discrete field. Correct is P(0) = 0.3 + 0.7 * 0.2 = 0.44 and P(1) = 0.7 * 0.8 = 0.56.
-- The Obj arm answers 0. With a constant for the Normal both are right, and so is the
-- record without the Nil constructor. Task
-- constructor-test-then-field-test-beside-continuous-field-loses-mass.
expect-failure: wrong-result
p(0)=(0.3, 0.0)
p(1)=(0.0, 0.0)

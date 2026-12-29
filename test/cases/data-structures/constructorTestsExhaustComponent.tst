-- Failing the tests of both constructors of a drawn pair's component leaves nothing:
-- impossible, not the zero that the subtraction leaves (or misses by a rounding).
-- Task no-partial-functions-total-adt-accessors.
p(5.0)=(0.3, 0.0, False)
p(3.0)=(0.7, 0.0, False)
p(2.0) is impossible

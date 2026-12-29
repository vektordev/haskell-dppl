-- Two Bool field tests of one draw of a record with a Float field, one read as
-- `b (fst (h, 0.0))`: the set-witness engine dropped its constraint (0.3 for True).
-- Fixed with task
-- no-partial-functions-total-head-tail.
p(True)=(0.15, 0.0, False)
p(False)=(0.85, 0.0, False)

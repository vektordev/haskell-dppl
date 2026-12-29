-- Two Bool field tests of one draw of a record with a Float field, one read through a
-- helper: the set-witness engine took the draw for read once and dropped the other test
-- (0.3 for True). Fixed with task
-- no-partial-functions-total-head-tail.
p(True)=(0.15, 0.0, False)
p(False)=(0.85, 0.0, False)

-- A constructor test beside `fromLeft`, of an Either in a drawn tuple. Task
-- no-partial-functions-total-head-tail.
p((True, Just 0.1))=(0.1587810, 1.0, False)
p((False, Nothing))=(0.6, 0.0, False)
p((False, Just 0.1)) is impossible

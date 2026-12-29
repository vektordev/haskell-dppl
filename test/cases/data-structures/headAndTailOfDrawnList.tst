-- `head` and `tail` are Maybe-valued, so each read of a drawn list says whether
-- it is empty as well as what one part of it is: the two witnesses, `Just h` as
-- `h : ANY` and `Just t` as `ANY : t`, are merged cell by cell. Task
-- no-partial-functions-total-head-tail.
p((Just 0.1, Just [0.2]))=(0.3969525474770118, 2.0, False)
p((Just 0.1, Just [1.2])) is impossible
p((Just 0.1, ANY))=(0.3969525474770118, 1.0, False)
p((ANY, Just [0.2]))=(1.0, 1.0, False)
p((Nothing, ANY)) is impossible
p((Nothing, Just [0.2])) is impossible

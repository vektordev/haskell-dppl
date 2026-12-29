-- The drawn list is a field of a drawn tuple. The two witnesses used to be taken for
-- one that knows everything, and the tail's density was dropped. Task
-- no-partial-functions-total-head-tail.
p((Just 0.1, Just [0.2]))=(0.1552254, 2.0, False)
p((Just 0.1, Just [0.2, 0.3])) is impossible
p((Just 0.1, ANY))=(0.3969525, 1.0, False)
p((ANY, Just [0.2]))=(0.3910427, 1.0, False)
p((Nothing, ANY)) is impossible

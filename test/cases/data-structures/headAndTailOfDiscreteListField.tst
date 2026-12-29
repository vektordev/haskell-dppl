-- A discrete list as a field: the tail `[9]` used to have the head's mass. Task
-- no-partial-functions-total-head-tail.
p((Just 1, Just [5]))=(0.3, 0.0, False)
p((Just 2, Just [5]))=(0.7, 0.0, False)
p((Just 1, Just [9])) is impossible
p((ANY, Just [9])) is impossible

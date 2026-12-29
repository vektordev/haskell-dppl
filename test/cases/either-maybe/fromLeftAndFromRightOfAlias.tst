-- Both reads of a drawn Either behind an alias. Task
-- no-partial-functions-total-head-tail.
p((Just 0.1, Nothing))=(0.1984763, 1.0, False)
p((Nothing, Just 0.2))=(0.5, 1.0, False)
p((Nothing, Just 1.2)) is impossible
p((Just 0.1, Just 0.2)) is impossible

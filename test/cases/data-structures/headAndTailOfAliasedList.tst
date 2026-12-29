-- Both reads of a drawn list behind an alias. Task
-- no-partial-functions-total-head-tail.
p((Just 0.1, Just [0.2]))=(0.3969525, 2.0, False)
p((Just 0.1, Just [1.2])) is impossible
p((Just 0.1, ANY))=(0.3969525, 1.0, False)

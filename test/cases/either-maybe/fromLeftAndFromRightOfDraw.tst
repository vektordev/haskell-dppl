-- Both Maybe-valued reads of one drawn Either. The observation tree took them
-- for constructors, since their inverses take a value apart, and every query
-- crashed ("projectIR: constructor fromLeft has no field 0"). Fixed with task
-- no-partial-functions-total-head-tail, whose `head` and `tail` have the shape.
p((Just 0.1, Nothing))=(0.1984762737385059, 1.0, False)
p((Nothing, Just 0.2))=(0.5, 1.0, False)
p((Nothing, Just 1.2)) is impossible
p((Just 0.1, Just 0.2)) is impossible
p((Nothing, Nothing)) is impossible
p((Nothing, ANY))=(0.5, 0.0, False)

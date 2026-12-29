-- A test for the empty list beside `head`: one knows the constructor only. Task
-- no-partial-functions-total-head-tail.
p((False, Just 0.1))=(0.2381715, 1.0, False)
p((True, Nothing))=(0.4, 0.0, False)
p((True, Just 0.1)) is impossible
p((False, Nothing)) is impossible
p((False, ANY))=(0.6, 0.0, False)

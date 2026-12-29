-- The CDF of the constant list [1.0, 2.0] at [1.5, 2.0] is 1, componentwise, as
-- `main = [1.0, 2.0]` answers. Under a draw, or as a helper's result, the list's spine is
-- not static to `listSpine`, and the whole list is compared by equality.
-- Docs task cdf-of-list-under-draw-compared-by-equality.
expect-failure: wrong-result
cdf([1.5, 2.0])=(0.0, 0.0)

-- Phi(0.5) componentwise, as `main = draw v = Normal in f v 2.0` answers. The
-- list is drawn from a call, so its spine shows neither to `listSpine` nor to
-- `listFromCall`, and it is compared by equality.
-- Docs task cdf-of-list-under-draw-compared-by-equality.
expect-failure: wrong-result
cdf([0.5, 2.5])=(0.0, 0.0)

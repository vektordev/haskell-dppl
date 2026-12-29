-- `tail` of a `case` that rebuilds two drawn elements: the unread one's density is
-- taken at a wildcard ("Expression must be the density of a valid distributionVAny").
-- `tail (draw a = Normal in draw b = Uniform in [a, b])` answers. The row is the
-- idealized value. Docs task tail-of-case-on-draws-crashes-at-wildcard.
expect-failure: broken
p(Just [0.5])=(1.0, 1.0)

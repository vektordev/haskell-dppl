-- Verified at commit 549695e5 on dev: the CDF through map takes every element
-- the way the product of the inverse's derivatives points, not each its own. A
-- decreasing function over two elements has a positive product, so the answer is
-- P(x <= -0.25)^2 = 0.1610 where P(x >= -0.25)^2 = 0.3584 is right. Docs-repo
-- task cdf-through-map-of-a-decreasing-function.
expect-failure: wrong-result
cdf([0.5, 0.5])=(0.1610366, 0.0)

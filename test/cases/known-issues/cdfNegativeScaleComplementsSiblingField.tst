-- The CDF at (0.5, 1.3) is P(x >= -0.25) * P(y <= 0.3) = 0.5987063 * 0.3 =
-- 0.1796119, as the inlined body answers. The decreasing first slot complements
-- the second one's factor as well: 0.5987063 * 0.7.
-- Docs task cdf-of-negatively-scaled-field-complements-the-sibling.
expect-failure: wrong-result
cdf((0.5, 1.3))=(0.4190944, 0.0)

-- P(x >= -0.25) * P(y <= 0.3) = 0.5987063 * 0.3: the decreasing first slot
-- turns its own bound around and not the second one's (0.4190944). The density
-- is phi(-0.25) / 2, each draw with its own Jacobian only.
-- Docs task cdf-of-negatively-scaled-field-complements-the-sibling.
cdf((0.5, 1.3))=(0.1796119, 0.0)
cdf((-1.0, 1.3))=(0.0925613, 0.0)
cdf((0.5, 0.9))=(0.0, 0.0)
p((0.5, 1.3))=(0.1933341, 2.0)

-- `not` is decreasing in the order False < True: P(not r <= False) = P(r) = 0.35.
-- Docs task cdf-of-not-through-point-inversion-is-not-flipped.
cdf((1.0, False))=(0.35, 0.0)
cdf((1.0, True))=(1.0, 0.0)
cdf((0.4, True))=(0.0, 0.0)

-- The draw is enumerated over [NaN, 1.0] and each value is weighed by
-- isclose(x, v), which NaN never matches, so the NaN half's mass is lost.
-- NaN < 2.0 is False: idealized p(False) = 0.5 (dim 0), as generate draws it.
-- Docs task nan-value-of-an-enumerated-draw-loses-its-mass.
expect-failure: wrong-result
p(True) = (0.5, 0.0)
p(False) is impossible

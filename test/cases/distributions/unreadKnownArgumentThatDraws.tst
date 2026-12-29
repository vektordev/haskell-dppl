-- The first arguments have a known value, though generating them would draw a
-- field that is projected away, and f never reads them. Refused before; seed
-- 495345 of prop_Fuzz_AdmissionTotality.
p(((1.0, False), (0.4, False))) = (1.0, 1.0)
p(((2.0, False), (0.4, False))) is impossible
cdf(((1.0, False), (0.4, False))) = (0.4, 0.0)

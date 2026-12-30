-- "isL: constructor test on an unobserved value (ANY)": fst r is the only read outside
-- the case, so e is recovered without its record. The accessor `a (snd r)` answers (corpus
-- constructorTestBesideFieldOfPairedRecord), and so does the case at (0.5, (True, 0.5)).
-- Docs task structured-draw-field-read-under-an-if-loses-its-density.
expect-failure: broken
p((0.5, (ANY, 0.5)))=(0.3520653267642995, 2.0)

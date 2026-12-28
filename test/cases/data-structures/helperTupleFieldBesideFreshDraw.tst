-- helperParamBesideFreshDraw's shape with a tuple argument of which one field
-- is handed on, through an alias, into a nested slot. With that slot or the
-- pair around it ANY, the argument integrates out to 1 and the fixed slot is
-- still compared. The density and cdf are the standard Normal's.
p(((ANY, 0.5), 0.3))=(0.38138782, 1.0)
p(((ANY, 0.6), 0.3)) is impossible
p((ANY, 0.3))=(0.38138782, 1.0)
p(((0.3, 0.5), ANY))=(0.38138782, 1.0)
p(((0.3, 0.5), 0.7))=(0.11908985, 2.0)
p(ANY)=(1.0, 0.0)
cdf(((ANY, 0.5), 0.3))=(0.61791142, 0.0)
cdf((ANY, 0.3))=(0.61791142, 0.0)
cdf(((ANY, 0.4), 0.3))=(0.0, 0.0)
cdf(((0.3, 0.5), 0.7))=(0.46839932, 0.0)

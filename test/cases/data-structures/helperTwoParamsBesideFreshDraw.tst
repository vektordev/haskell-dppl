-- helperParamBesideFreshDraw with two random arguments, each handed on to one
-- slot: either or both integrate out to 1. (The cdf of a call with two random
-- arguments is refused.)
p((ANY, (0.4, 0.5)))=(1.0, 2.0)
p((ANY, (1.4, 0.5))) is impossible
p((0.3, (ANY, 0.5)))=(0.38138782, 2.0)
p((ANY, (ANY, 0.5)))=(1.0, 1.0)
p((ANY, (ANY, 1.5))) is impossible
p((0.3, (ANY, ANY)))=(0.38138782, 1.0)
p((ANY, ANY))=(1.0, 0.0)
p((0.3, (0.4, 0.5)))=(0.38138782, 3.0)

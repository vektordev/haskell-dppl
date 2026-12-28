-- One field read alone and again in a sum with the other: `snd e` is
-- recovered by subtracting the sibling read, so solving each read without
-- its siblings must not drop it.
-- Task alias-inside-whole-tuple-helper-marginal-drops-density.
p((0.3, 1.0))=(0.38138781546052414, 2.0)
p((0.3, 1.5)) is impossible

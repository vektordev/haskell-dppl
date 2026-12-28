-- A random tuple given straight to a helper that reads its parameter's fields
-- through aliases. In the per-invocation copy of h's body both reads were
-- recovered through the same field, so the Uniform was never measured: 0.3814
-- at dim 1 at every second slot, 1.7 included. Same with one alias read twice
-- (`(fst r, snd r)`). Task
-- alias-inside-whole-tuple-helper-marginal-drops-density.
p((0.3, 0.7))=(0.38138781546052414, 2.0)
p((0.3, 1.7)) is impossible
p((0.3, -0.5)) is impossible

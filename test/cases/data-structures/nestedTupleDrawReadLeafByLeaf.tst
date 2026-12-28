-- The leaves of a nested tuple draw read one by one. The merge of the reads
-- compared only the outer fields, kept the first and measured the Normal
-- alone: 0.3814 at dim 1, also off either Uniform.
-- Task alias-inside-whole-tuple-helper-marginal-drops-density.
p((0.3, (0.7, 0.5)))=(0.38138781546052414, 3.0)
p((0.3, (1.7, 0.5))) is impossible
p((0.3, (0.7, 1.5))) is impossible
p((0.3, (ANY, 0.5)))=(0.38138781546052414, 2.0)

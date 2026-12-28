-- nestedTupleDrawReadLeafByLeaf with four leaves: the witness is a tuple of
-- the shape of a packed inference result, which stripBranchCount took it for
-- and cut its third leaf (an internal compiler error; IR.PResult's
-- 'hidePackedShape').
-- Task alias-inside-whole-tuple-helper-marginal-drops-density.
p((0.1, (0.2, (0.3, 0.4))))=(0.0592011, 4.0)
p((0.1, (0.2, (0.3, 1.4)))) is impossible
p((0.1, (0.2, (ANY, 0.4))))=(0.1552254, 3.0)

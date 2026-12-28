-- A tuple-valued draw passed whole to a helper that re-binds its parameter
-- by an alias and reads both fields. The marginal (0.3, ANY) answered 1.0 at
-- dim 0 (correct: N(0.3) = 0.3814 at dim 1): the inverse of h alone recovered
-- q from `fst r` only. It is now refused at run time, as without the alias
-- (structuredDrawHelperReadsWholeTuple); TestInternals' "witnessed-inference
-- ANY refusal" pins that. Task
-- alias-inside-whole-tuple-helper-marginal-drops-density.
p((0.3, 0.7))=(0.38138781546052414, 2.0)
p((0.3, 1.7)) is impossible

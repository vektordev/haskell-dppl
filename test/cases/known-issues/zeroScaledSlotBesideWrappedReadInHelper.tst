-- Idealized 0.1841351 at dim 1. The rewrite sweep reaches it from
-- distributions/zeroScaledSlotInHelperArm.
-- Docs task zero-scaled-read-beside-a-computed-read-in-a-helper-impossible.
expect-failure: wrong-result
p((1.0, (0.0, 0.4))) is impossible

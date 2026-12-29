-- Three fields of one draw, one through an equality test: the Normal behind
-- snd (snd e) used to be dropped (0.152555, dim 1). The False arm of the test read in
-- place is known-issues/tupleDrawThreeFieldsEqualityTestLosesField. Task
-- no-partial-functions-total-head-tail.
p((True, (0.3, 0.9)))=(0.0405927, 2.0, False)
p((True, (0.3, ANY)))=(0.1525551, 1.0, False)
p((False, (7.0, 8.0)))=(0.6, 0.0, False)

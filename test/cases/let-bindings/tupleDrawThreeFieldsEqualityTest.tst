-- Two fields of a tuple draw read beside an `==` test of the third. Point
-- inversion merged the reads into a witness that lost one, so the Normal behind
-- snd (snd e) was never measured (0.152555 at dim 1). It declines now, and the
-- set-witness engine answers 0.4 phi(0.3) phi(0.9). Task
-- three-field-draw-with-an-equality-test-loses-a-field, fixed with
-- no-partial-functions-total-head-tail.
p((True, (0.3, 0.9)))=(0.0405927, 2.0)
p((False, (0.3, 0.9)))=(0.0608890, 2.0)
p((True, (0.3, ANY)))=(0.1525551, 1.0)
p((ANY, (0.3, 0.9)))=(0.1014817, 2.0)

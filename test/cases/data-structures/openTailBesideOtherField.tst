-- Drawn as two draws, one per field, the open tail answered impossible in Python and
-- raised in the interpreter. The query (Just ANY, (False, 2)) is in TestInternals
-- (openTailBesideOtherFieldAnswers): batched it is known issue openTailBesideLength.
-- Task total-reads-compile-time.
p((ANY, (False, 2)))=(0.7, 0.0, False)
p((Just [0.5], (False, 2)))=(0.7, 1.0, False)
p((Just [0.5], (True, 2)))=(0.3, 1.0, False)

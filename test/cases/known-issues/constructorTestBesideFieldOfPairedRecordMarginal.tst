-- constructorTestOfTupleComponentDropsDensity at a marginal: with fst r
-- unobserved, the slots left are a constructor test on snd e and a read of that
-- constructor's field. Correct is phi(0.5) = 0.35207 at dim 1, as at
-- (ANY, (ANY, 0.5)). The point (0.5, (True, 0.5)) is right, which TestInternals'
-- "constructor test beside a field of a paired record" checks. The program
-- belongs in the corpus once this row is right.
-- Docs task constructor-test-on-component-of-drawn-tuple-drops-density.
expect-failure: wrong-result
p((ANY, (True, 0.5)))=(1.0, 0.0)

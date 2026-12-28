-- q is recovered from both calls and the two values, equal up to rounding, are
-- compared exactly, so a support point answers impossible. Correct:
-- phi(0.658153212558) = 0.32125459 at dim 3, as with the calls inline in a draw
-- (and as at -0.65 and 0.35, which happen to agree to the bit).
-- Docs task set-witness-points-compared-exactly.
expect-failure: wrong-result
p(((0.4, -0.658153212558), (0.3, 0.341846787442))) is impossible

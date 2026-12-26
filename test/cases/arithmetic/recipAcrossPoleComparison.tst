-- A comparison on recip of a random value whose support crosses zero.
-- 1/x > 0.5 holds exactly for 0 < x < 2, so P = Phi(2) - 0.5. The compiler
-- used to answer Phi(2) = 0.9772498681, measuring x < 2 as if recip were
-- decreasing on the whole line. Docs-repo task
-- recip-comparison-ignores-sign-change.
p(True)=(0.4772498680518208, 0.0)
p(False)=(0.5227501319481792, 0.0)

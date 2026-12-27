-- An invertible linear map of two uniform draws in which every slot reads
-- both. The triangular (x + v, x) answers, and with Normal this one does too.
-- The idealized value is 1/|det| = 0.5. Verified on dev at compiler 20f459ab.
-- Docs-repo task coupled-linear-observation-of-non-gaussian-draws-refused.
expect-failure: broken
p((1.0, 0.0))=(0.5, 2.0)

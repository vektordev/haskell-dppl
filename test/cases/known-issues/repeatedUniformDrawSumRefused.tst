-- One uniform draw read twice in a sum. `2.0 * v` answers p(1.0) = (0.5, 1),
-- and with Normal both spellings answer. Verified on dev at compiler 20f459ab.
-- Docs-repo task repeated-non-gaussian-draw-in-sum-refused.
expect-failure: broken
p(1.0)=(0.5, 1.0)

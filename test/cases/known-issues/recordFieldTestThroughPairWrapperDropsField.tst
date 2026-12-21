-- As recordFieldTestThroughHelperDropsField, with the second read wrapped as
-- `b (fst (h, 0.0))` (the tuple-law rewrite) instead of a helper: the
-- set-witness engine drops a field constraint, P(True) 0.3 for 0.15. Reached
-- by the tuple-law rewrite on set-witness/connectiveOverRecordWithContinuousField*.
-- Task structured-draw-reread-through-helper-still-drops-field. Verified at
-- e1203a3 (claude/upbeat-tesla-qq905p).
-- Idealized: p(True) = 0.15, p(False) = 0.85.
expect-failure: wrong-result
p(True)=(0.3, 0.0)
p(False)=(1.0, 0.0)

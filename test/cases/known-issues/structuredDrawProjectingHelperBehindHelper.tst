-- A tuple-valued draw whose first field is read by a projecting helper
-- behind a second helper. Inline (`(fst e, snd e)`) and with one helper
-- (data-structures/structuredDrawHelperProjectsField) the answer is
-- N(0.3) * U(0.7) = 0.3814 at dim 2; here it is 1.0 at dim 1, the Normal's
-- density missing: g's per-invocation copy stops at the call to h, so only
-- `snd e` witnesses `e`. Verified at 1cc728e plus the fix of task
-- structured-draw-reread-through-binder-drops-field (same answer before it).
-- Task structured-draw-reread-through-helper-still-drops-field.
expect-failure: broken
p((0.3, 0.7))=(0.38138781546052414, 2.0)

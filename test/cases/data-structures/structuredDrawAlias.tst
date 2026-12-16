-- A tuple-valued draw re-bound by an alias (`draw s = t`) and read back field
-- by field. Without the alias (`(fst t, snd t)`) the answer is 0.25; at
-- 2d50350 the alias gave 0.5, one field's constraint only
-- (known-issues/structuredDrawAliasDropsField, task
-- structured-draw-reread-through-binder-drops-field). The witness of t is now
-- recovered from both reads of s and merged (task
-- alias-of-tuple-component-before-helper-call-plus-vany-type-error).
p((True, False))=(0.25, 0.0)
p((True, ANY))=(0.5, 0.0)

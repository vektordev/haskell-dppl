-- A tuple-valued draw re-bound by an alias (`draw s = t`) and read back field
-- by field. Without the alias (`(fst t, snd t)`) the answer is 0.25 at every
-- point; at 2d50350 the alias gave 0.5, one field's constraint only
-- (known-issues/structuredDrawAliasDropsField, task
-- structured-draw-reread-through-binder-drops-field). The witness of t is now
-- recovered from both reads of s and merged (tasks
-- alias-of-tuple-component-before-helper-call-plus-vany-type-error,
-- structured-draw-reread-through-binder-drops-field; the latter's branch
-- carried this program as let-bindings/structuredDrawAliasReadsBothFields).
p((True, False))=(0.25, 0.0)
p((True, True))=(0.25, 0.0)
p((True, ANY))=(0.5, 0.0)
p((ANY, False))=(0.5, 0.0)
p((False, ANY))=(0.5, 0.0)

-- A tuple-valued draw re-bound by an alias (`draw s = t`) and read back field
-- by field. Inline (`(fst t, snd t)`) the answer is 0.25 at every point; the
-- alias answered 0.5, one field's constraint only: forward chaining
-- concluded `t`'s occurrence through one of `s`'s reads (task
-- structured-draw-reread-through-binder-drops-field).
p((True, False))=(0.25, 0.0)
p((True, True))=(0.25, 0.0)
p((ANY, False))=(0.5, 0.0)
p((False, ANY))=(0.5, 0.0)

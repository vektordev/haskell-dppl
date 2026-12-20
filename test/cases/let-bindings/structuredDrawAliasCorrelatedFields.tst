-- A perfectly correlated tuple re-bound by an alias and read field by field.
-- Through the alias (True, False) answered 0.5, which is impossible: only
-- one field of `t` was recovered (task
-- structured-draw-reread-through-binder-drops-field).
p((True, True))=(0.5, 0.0)
p((False, False))=(0.5, 0.0)
p((True, False)) is impossible
p((ANY, True))=(0.5, 0.0)

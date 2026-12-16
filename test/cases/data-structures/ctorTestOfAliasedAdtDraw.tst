-- data-structures/tupleCtorTestOfSharedDraw with its draw re-bound by an
-- alias, the shape draw introduction gives it. Through the alias every True
-- first slot answered 1.0, no field constrained (verified at c88cc2a and
-- 831c3d6; known-issues/ctorTestOfAliasedAdtDrawDropsFields, task
-- structured-draw-reread-through-binder-drops-field). The witness of rwv0 is
-- now recovered from every read of the alias and merged (task
-- alias-of-tuple-component-before-helper-call-plus-vany-type-error); rows
-- copied from the original.
p((True, Face True False))=(0.56, 0.0)
p((True, Face False False))=(0.24, 0.0)
p((True, Face ANY True))=(0.2, 0.0)
p((ANY, Face True True))=(0.14, 0.0)
p((False, Face True True)) is impossible

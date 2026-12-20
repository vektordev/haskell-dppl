-- data-structures/tupleCtorTestOfSharedDraw with its draw re-bound by an
-- alias, the shape draw introduction gives it. Inline, (True, Face True
-- False) is the fields' product 0.56; through the alias every True first
-- slot answered 1.0, no field constrained (verified at c88cc2a and 831c3d6;
-- known-issues/ctorTestOfAliasedAdtDrawDropsFields, task
-- structured-draw-reread-through-binder-drops-field): `heard`'s occurrence
-- was recovered through `isFace heard` alone. The witness of rwv0 is now
-- recovered from every read of the alias and merged (tasks
-- alias-of-tuple-component-before-helper-call-plus-vany-type-error,
-- structured-draw-reread-through-binder-drops-field); rows copied from the
-- original.
p((True, Face True False))=(0.56, 0.0)
p((True, Face False False))=(0.24, 0.0)
p((True, Face ANY True))=(0.2, 0.0)
p((ANY, Face True True))=(0.14, 0.0)
p((False, Face True True)) is impossible

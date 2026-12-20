-- data-structures/tupleCtorTestOfSharedDraw with its draw re-bound by an
-- alias, the shape draw introduction gives it. Inline, (True, Face True
-- False) is the fields' product 0.56; through the alias every True first
-- slot answered 1.0, no field constrained: `heard`'s occurrence was
-- recovered through `isFace heard` alone (task
-- structured-draw-reread-through-binder-drops-field).
p((True, Face True False))=(0.56, 0.0)
p((True, Face False False))=(0.24, 0.0)
p((True, Face ANY True))=(0.2, 0.0)
p((ANY, Face True True))=(0.14, 0.0)
p((False, Face True True)) is impossible

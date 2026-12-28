-- A drawn pair read field by field through an alias (draw t2 = t). At
-- c9ab933 the witness of t was recovered from fst t2 alone, (s.fst, ANY),
-- and the body check against that ANY passed, so snd was never measured:
-- p((0.5, 2.5)) answered 1.0 at dim 1. Docs task
-- alias-of-tuple-component-before-helper-call-plus-vany-type-error.
p((0.5, 1.5))=(1.0, 2.0)
p((0.5, 2.5)) is impossible
p((0.5, 0.5)) is impossible
p((1.5, 1.5)) is impossible
p((0.5, ANY))=(1.0, 1.0)
p((ANY, 2.5)) is impossible

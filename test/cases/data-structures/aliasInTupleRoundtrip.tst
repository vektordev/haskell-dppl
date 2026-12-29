-- tupleRoundtrip with an alias (draw t2 = t) ahead of the helper calls on
-- its fields, the AliasIntro rewrite at t. At 6ce80d3 and c9ab933 the
-- witness of t was recovered through one of t2's reads only, (s.fst, ANY),
-- so the other field's helper call added 1.0 to VAny: "Type error: Plus can
-- only add up numbers (of the same type): (VFloat 1.0,VAny)". Docs task
-- alias-of-tuple-component-before-helper-call-plus-vany-type-error.
p((1.5, 2.5))=(1.0, 2.0)
p((1.3, 2.7))=(1.0, 2.0)
p((0.5, 2.5)) is impossible
p((2.5, 2.5)) is impossible
p((1.3, 1.5)) is impossible
p((1.7, 3.5)) is impossible
p((1.5, ANY))=(1.0, 1.0)
p((ANY, 2.5))=(1.0, 1.0)

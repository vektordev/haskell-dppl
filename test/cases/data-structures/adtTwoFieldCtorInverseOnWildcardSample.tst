p(Just False)=(1.0, 0.0)
p(Just True)=(0.0, 0.0)
-- adtCtorInverseOnWildcardSample with a two-field constructor in Slot's place:
-- `Pair Normal Normal` is measured on the wildcard `rhs v2`, which the
-- field-constructor (product) equation used to deconstruct with `a ANY`
-- and `b ANY`, raising in the interpreter. Task
-- admission-totality-adt-field-lookup-on-vany-crash.

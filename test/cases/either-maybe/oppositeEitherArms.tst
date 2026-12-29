-- An `if` whose arms are opposite `Either` constructors, one of them holding another
-- `Either`: the union of a set of values with an empty one crashed the compiler.
-- Fixed with task no-partial-functions-total-adt-accessors.
p(Left Left 0.0)=(1.0, 0.0)
p(Right 0) is impossible

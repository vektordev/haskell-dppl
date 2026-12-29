-- An Either inside a Maybe: the union of the values of `right v` and `left ()`
-- meets an empty flat set where the other arm has a structured one, which crashed the
-- compiler. Fixed with task no-partial-functions-total-adt-accessors.
p(Right (Left True))=(0.12, 0.0)
p(Right (Left False))=(0.28, 0.0)
p(Right (Right 2))=(0.6, 0.0)
p(Left ())=(0.0, 0.0)

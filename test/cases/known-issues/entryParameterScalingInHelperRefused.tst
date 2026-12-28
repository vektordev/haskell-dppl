-- With a = 0.7 the density at 0.14 is 1 / 0.7, as `main a = draw x = Uniform in
-- a * x` and `main = draw x = Uniform in f 0.7 x` answer. Refused: the
-- parameter of an entry point is no known value to forward chaining, so the
-- call's copy of f does not recover x.
-- Docs task entry-point-parameter-through-helper-refused.
expect-failure: refused "no inference engine applies"

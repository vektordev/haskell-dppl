-- A field read through an alias of its enclosing field and directly; the
-- first Uniform is not read. One name bound twice in the inverse read a
-- hole at -O2.
-- Task alias-inside-whole-tuple-helper-marginal-drops-density.
p((0.5, 0.9))=(0.36827014, 2.0)
p((1.5, 0.9)) is impossible

-- A draw-bound enumerated value in main, then a branch on it whose arm calls a
-- structurally decreasing walk (`walk (tail xs)`) over a constant list. The
-- walk alone (`main = walk [1, 2]`) answers 0.25; behind the draw binding it is
-- refused by requireDeterministicUnderEnum ("The then branch of an enumerated
-- conditional ... draws fresh randomness by calling walk_gen, which is on a
-- recursive call cycle"), and `compile` silently emits generate-only code.
-- Even a dead binding triggers it: `main = draw r = Uniform < 0.5 in walk [1, 2]`
-- is refused the same way. The inline spelling `if Uniform < 0.5 then walk ..
-- else False` (no draw binding) compiles, which is the workaround: a gated
-- mixture over k readings becomes a stick-breaking chain of inline reads.
-- Found by experiments_nest handwritten-arithmetic-roundtrip rung 3 (probe 5's
-- `draw r = reading q in (if r == 0 then go .. else ..)` with a recursive walk
-- in the arms). Verified at 32667f5 on dev. Docs task
-- decreasing-recursion-under-enumerated-branch-refused.
-- Idealized: p(True) = 0.5 * 0.5 * 0.5 = 0.125.
expect-failure: refused "which is on a recursive call cycle"
backends: interpreter, python
p(True)=(0.125, 0.0)
p(False)=(0.875, 0.0)

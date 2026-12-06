-- `&&` over two tests of one draw of a record whose type has a Float field
-- (never read) is refused: "the call of 'both' ... has no inference rule for
-- its arguments h (random)", and `compile` silently emits generate-only code.
-- `||` and the inline `(a h) && (b h)` are refused the same way. The `if`
-- spelling (`if a h then b h else False`) answers 0.15, and so does this
-- program with `x::Bool`. Reduced from an external thesis's CLEVR
-- classifiers (only_cubes, conj_green_metal), whose Object carries a
-- Position of three Floats. Verified at 4c242ad on dev. Docs task
-- connective-over-record-with-continuous-field-refused.
-- Idealized: p(True) = 0.3 * 0.5 = 0.15.
expect-failure: refused "has no inference rule for its arguments"
backends: interpreter, python
p(True)=(0.15, 0.0)
p(False)=(0.85, 0.0)

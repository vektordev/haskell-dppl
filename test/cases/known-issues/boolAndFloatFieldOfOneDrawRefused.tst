-- A conjunction of a Bool field and a comparison on the Float field of one
-- drawn pair is refused: "no inference engine applies to the binding of 'h'
-- ... the observation has no set-valued inverse onto it". The `if` spelling
-- (`if fst h then (snd h) > 0.0 else False`) is refused the same way, and so
-- is the record form (`data P = P a::Bool, b::Bool, x::Float`,
-- `(a h) && ((x h) > 0.0)`). `(snd h) > 0.0` alone answers 0.5.
-- Verified at haskell-dppl e1203a3 (claude/upbeat-tesla-qq905p). Docs task
-- record-float-field-comparison-through-accessor-refused.
-- Idealized: p(True) = 0.3 * 0.5 = 0.15.
expect-failure: refused "no inference engine applies"
p(True)=(0.15, 0.0)
p(False)=(0.85, 0.0)

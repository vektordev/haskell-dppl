-- Two Bool field tests of one draw of a record with a Float field, one read
-- through a helper (`rwh0 q = a q`), in the `if` spelling: the set-witness
-- engine answers the binding and drops the helper read's constraint, giving
-- P(a) = 0.3 instead of P(a) P(b) = 0.15 (inline: 0.15). Reached by helper
-- extraction on set-witness/connectiveOverRecordWithContinuousField* in the
-- rewrite sweep. The same family as
-- structured-draw-reread-through-helper-still-drops-field shape 2 (a helper
-- the set-witness engine answers). Verified at e1203a3
-- (claude/upbeat-tesla-qq905p); the program has no `&&`, so it answered the
-- same before that branch's connective change.
-- Idealized: p(True) = 0.15, p(False) = 0.85.
expect-failure: wrong-result
p(True)=(0.3, 0.0)
p(False)=(1.0, 0.0)

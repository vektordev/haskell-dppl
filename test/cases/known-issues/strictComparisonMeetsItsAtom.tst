-- `v < 1.0` True intersected with `v == 1.0` for a v with an atom at 1.0:
-- the event is empty, but the set-witness engine keeps the atom's 0.5 (the
-- point 1 is a member of the strict half's world). Reached through `||` by
-- the compare-flip rewrite of set-witness/closedBoundFloatAtomDisjunction
-- (`v < 1.0` -> `not ((1.0 < v) || (1.0 == v))`), which answers 1.4207 for
-- 0.9207. Point-query membership at an atom, task
-- set-witness-null-set-boundary-conventions (row 2's family). Verified at
-- e1203a3 (claude/upbeat-tesla-qq905p).
-- Idealized: p(True) = 0.0, p(False) = 1.0.
expect-failure: wrong-result
p(True)=(0.5, 0.0)
p(False)=(1.0, 0.0)

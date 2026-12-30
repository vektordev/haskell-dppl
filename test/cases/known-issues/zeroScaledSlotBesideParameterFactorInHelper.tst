-- Idealized 0.1933341 at dim 1: the second slot gives y, but its own factor k may
-- be 0, so it is not taken.
-- Docs task zero-scaled-read-beside-a-computed-read-in-a-helper-impossible.
expect-failure: wrong-result
p((1.0, (0.0, 0.25))) is impossible

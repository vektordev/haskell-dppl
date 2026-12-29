-- Idealized 0.1760327 at dim 1: y is open in the second slot and y + 1.0 is
-- observed, but only the first of the two reads is looked at.
-- Docs task zero-scaled-read-beside-a-computed-read-in-a-helper-impossible.
expect-failure: wrong-result
p((1.0, (0.0, (ANY, 0.5)))) is impossible

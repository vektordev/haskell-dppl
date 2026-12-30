-- The same crash without an ANY in the query: fst e alone recovers e.
-- `(fst e, a (snd e))` answers.
-- Docs task structured-draw-field-read-under-an-if-loses-its-density.
expect-failure: broken
p((0.5, 0.5))=(0.3520653267642995, 2.0)

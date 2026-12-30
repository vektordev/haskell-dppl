-- The tail's slot is a cell of an open list, Just ANY. Point inversion recovers l as
-- ANY : ANY, and the length is read off that: the interpreter finds the open tail not
-- empty and answers 2 for certain. The emitted Python finds it empty (an open list
-- equals any) and answers 1: for [Normal, Uniform] alone that is 0 at 2, impossible,
-- where the interpreter happens to be right; so does batched mode with more read beside
-- them (corpus openTailBesideOtherField, at (Just ANY, (False, 2))). The same before 02a74380.
-- Idealized: 0.4 and 0.6. Docs task wildcard-leaf-without-domain-reaches-reads-as-value.
expect-failure: wrong-result
p((Just ANY, 1))=(0.0, 0.0)
p((Just ANY, 2))=(1.0, 0.0)

-- A tuple-valued draw read back by projection, with one projection compared.
-- Inline (`draw x = Normal in draw y = Normal in (x, y < 0.7)`) answers
-- p((0.5, True)) = (0.2668783, dim 1). Through the draw every query answers
-- (0.0, impossible), and at -O 0 the query stops with "less than can only
-- compare two numbers (of the same type): (VAny,VFloat 0.7)": the compared
-- field is read with ANY in it. Without the comparison, `(fst r, snd r)`
-- answers correctly. The rows are the idealized values. Verified on dev at
-- compiler fe674c5. Docs-repo task
-- tuple-draw-projection-compared-answers-impossible.
expect-failure: broken
p((0.5, True))=(0.2668783144793, 1.0)
p((0.5, False))=(0.08518701228499953, 1.0)

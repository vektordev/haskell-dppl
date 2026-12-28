-- A list-valued draw read back at two positions: the reads (x : ANY) and
-- (ANY : y : ANY) are merged at any depth. It crashed with "head must be
-- called on a list: VAny" (tasks list-draw-read-at-two-positions-crashes-on-any,
-- alias-inside-whole-tuple-helper-marginal-drops-density); a comparison of one
-- position still does (known-issues/listDrawPositionComparedCrashesOnAny).
p((0.1, 0.2))=(0.15522539354583076, 2.0)
p((0.1, ANY))=(0.3969525474770118, 1.0)
p((ANY, 0.2))=(0.3910426939754559, 1.0)

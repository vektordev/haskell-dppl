-- Each field after the first is recovered from the one before it, so the
-- reads are found in rounds. At e = (0.5, (0.4, 0.3)): N(0.5) * N(0.3),
-- over the Jacobian 0.5. Crashed on ANY arithmetic.
-- Task alias-inside-whole-tuple-helper-marginal-drops-density.
p((0.5, (0.2, 0.1)))=(0.2685469, 3.0)
p((0.5, (0.8, 0.1))) is impossible

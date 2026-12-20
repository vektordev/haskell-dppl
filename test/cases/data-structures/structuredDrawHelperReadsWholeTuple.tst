-- A tuple-valued draw passed whole to a helper that reads both fields.
-- Inline the answer is N(0.3) * U(0.7) at dim 2; through the helper it was
-- the Normal's density alone at dim 1, and (0.0, -0.5), off the Uniform's
-- support, was possible: `e`'s occurrence was recovered through the
-- helper's `fst q` alone (task
-- structured-draw-reread-through-binder-drops-field).
p((0.3, 0.7))=(0.38138781546052414, 2.0)
p((0.0, -0.5)) is impossible
p((0.0, 1.5)) is impossible

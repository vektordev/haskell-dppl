-- The row is 0.6 phi(0.3) phi(0.9) at dim 2; it answers impossible. At a True first
-- slot, where the Normal behind snd (snd e) used to be dropped (0.152555 at dim 1),
-- it is right since no-partial-functions-total-head-tail: 0.4 phi(0.3) phi(0.9).
-- Docs task three-field-draw-with-an-equality-test-loses-a-field.
expect-failure: broken
p((False, (0.3, 0.9)))=(0.060889, 2.0)

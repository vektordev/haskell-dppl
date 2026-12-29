-- phi(0.18 / 0.7) / 0.7 = 0.5513834 at dim 1, as the tuple (x * (-0.7), 1.0)
-- answers. The list is compared bit for bit with the observation, and
-- (-0.18 / -0.7) * -0.7 is a rounding error off -0.18. [-0.35, 1.0] is right.
-- Docs task density-of-computed-list-element-rounds-to-zero.
expect-failure: wrong-result
p([-0.18, 1.0]) is impossible

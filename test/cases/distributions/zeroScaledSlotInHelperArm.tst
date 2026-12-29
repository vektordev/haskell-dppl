-- As zeroScaledSlotInOneArm, with the slots in a helper: the read through the
-- zero factor says nothing about the helper's argument, its other read gives it.
-- Task zero-coefficient-of-a-draw-makes-support-points-impossible.
p((1.0, (0.0, 0.4))) = (0.1841351, 1.0)
p((2.0, (0.0, 0.4))) = (0.1666123, 1.0)
p((1.0, (0.1, 0.4))) is impossible
p((ANY, (0.0, 0.4))) = (0.3507474, 1.0)
p((1.0, (0.0, ANY))) = (0.5, 0.0)
p((1.0, ANY)) = (0.5, 0.0)

-- A list-valued draw read at one position and compared at another: no
-- inference engine applies to the binding of xs. (Read with the partial `head`,
-- since retired, every query stopped with "head must be called on a list:
-- VAny".) The row is the idealized value, N(0.1) * Phi(0.3). Task
-- list-draw-read-at-two-positions-crashes-on-any (its repro without the
-- comparison answers: data-structures/listDrawReadAtTwoPositions).
expect-failure: broken
p((0.1, True))=(0.2452815, 1.0)

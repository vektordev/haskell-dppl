-- docs ticket nan-literal-in-handover-ir-hangs-the-optimizer: an operand's
-- enumerated domain holds NaN, so the IR handed to the optimizer holds a NaN
-- literal, and the optimizer's fixed point (each pass compared with the one
-- before by ==) is never reached, at any -O level. The handover itself
-- finishes at once. Idealized: p(2.0) = 0.25 (dim 0).
expect-failure: hang
cap: 3 s, 1000 MB

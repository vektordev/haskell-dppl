-- Each operand's enumerated domain holds NaN, so the IR handed to the optimizer
-- holds a NaN literal. The optimizer's fixed point compared its passes by (==),
-- which a body holding NaN never satisfies, so the compile never finished, at
-- any -O level. Docs task nan-literal-in-handover-ir-hangs-the-optimizer.
p(2.0)=(0.25, 0.0)
p(1.0) is impossible

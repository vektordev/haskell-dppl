-- Each step is a function of the witnessed x0. From about 20 steps the compile
-- time doubles per step (24: 4.6 s, 26: 17 s), in the probability and integrate
-- variants; generate alone stays fast.
-- Docs task deterministic-draw-chain-in-helper-compiles-in-exponential-time.
expect-failure: growth above polynomial 4
knob: N = 16, 18, 20, 22
metric: alloc

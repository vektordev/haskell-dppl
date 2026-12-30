-- A neural tuple of N floats returned whole. Each slot may be open, and the worlds of the
-- slots are crossed (Plan.planRefWorlds): 2^N of them. A record is kept in factors
-- (planRefConj). Docs task neural-tuple-read-whole-compile-exponential-in-slots.
expect-failure: growth above polynomial 4
knob: N = 4, 5, 6
metric: alloc
cap: 2500 MB

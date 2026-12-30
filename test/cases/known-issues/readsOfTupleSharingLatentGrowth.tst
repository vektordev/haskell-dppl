-- One read of each of N objects in a drawn tuple, which share a latent. The set-witness engine
-- inverts onto the whole tuple, so it meets every case of one object with every case
-- of the others: 2^N worlds, for each of 2^N query masks. Docs task
-- reads-of-unsplit-record-compile-exponential-in-fields.
expect-failure: growth above polynomial 4
knob: N = 2, 3, 4
metric: alloc
cap: 2500 MB

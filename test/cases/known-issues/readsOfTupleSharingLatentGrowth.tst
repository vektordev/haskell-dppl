-- One read of each of N objects in a drawn tuple. The objects
-- share the latent x, so they are not independent.
-- The tuple is therefore not drawn field by field, and the set-witness engine
-- meets every case of one object with every case of the others: 2^N worlds, for each
-- of 2^N query masks. A plain tuple is linear (Internals
-- totalReadsCompileTimePolynomial). Docs task
-- reads-of-unsplit-record-compile-exponential-in-fields.
expect-failure: growth above polynomial 4
knob: N = 2, 3, 4
metric: alloc
cap: 2500 MB

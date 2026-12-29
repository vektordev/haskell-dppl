-- One read of each of N objects in a drawn record. The record is a
-- mixture of two, so its fields are not independent.
-- The record is therefore not drawn field by field, and the set-witness engine
-- meets every case of one object with every case of the others: 2^N worlds, for each
-- of 2^N query masks. A plain record is linear (Internals
-- totalReadsCompileTimePolynomial). Docs task
-- reads-of-unsplit-record-compile-exponential-in-fields.
expect-failure: growth above polynomial 4
knob: N = 2, 3, 4
metric: alloc
cap: 2500 MB

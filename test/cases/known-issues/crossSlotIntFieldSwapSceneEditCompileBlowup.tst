-- docs ticket enumerated-scene-edit-cross-slot-int-field-compile-blowup: two
-- CLEVR objects (shape, size, colour, material: 97 values with Nil) that also
-- carry one two-valued Int field p0, read from one neural scene. The edit
-- swaps p0 between the two objects when both exist. `stack run ... compile -l
-- python` at 6748b47 (dev): 47 s and a 17.0 MB module. With p0 one-valued
-- ([0] in both rows) it is 0.11 s and 85 KB; with only object 1 taking object
-- 2's field (no swap, two Int fields) 2.4 s and 1.8 MB. The experiment's own
-- shape (experiments_nest symbolic-latent-scene-editing, probes g22/g24/g25:
-- two 10-way Int fields) does not compile in 120 s under 2 GB at two slots.
-- Idealized: compiles in about the time of the one-valued control, and
-- p(Scene (Obj Cube Small Red Rubber 1) (Obj Cube Small Red Rubber 0)) is the
-- read's probability of the same scene with the two p0 values exchanged.
expect-failure: hang
cap: 10s

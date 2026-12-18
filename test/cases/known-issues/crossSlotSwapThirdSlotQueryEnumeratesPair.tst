-- crossSlotIntFieldSwapSceneEdit (two CLEVR objects swap their Int field p0
-- when both exist) with a third, untouched object in the scene, and p0's
-- domain [0..D-1] as the knob. Since 00022f2e the two-slot program compiles
-- in seconds and its partial-ANY rows answer at once; with the third slot
-- each partial-ANY query of the correlated pair (here object 1 a cube,
-- everything else ANY) goes through the per-mask variant main__m01 and
-- enumerates the joint of objects 1 and 2 densely. On the interpreter one
-- such query allocates 4.7 GB at D = 1 and runs into the 8 GB cap at D = 2;
-- the emitted Python answers it in 0.6 / 15 CPU s at D = 2 / 10, so a
-- writeLogits over the scene (one query per row) takes 22 CPU s at D = 2 and
-- does not answer in 60 at D = 10, where the two-slot program's takes
-- 0.007 s. Field by field the query needs only O(D) work. Verified at
-- 6d535f0 on dev. Docs task cross-slot-scene-edit-third-slot-query-enumerates-pair
-- (experiments_nest symbolic-latent-scene-editing, probes g10 and g22).
no-normalization
expect-failure: growth above linear
knob: D = 1, 2, 3
metric: eval-alloc
query: p(Scene (Obj Cube ANY ANY ANY ANY) ANY ANY, (2, [{{for s in 1..3 sep ", "}}0.2, 0.8, 0.5, 0.3, 0.2, 0.6, 0.4, 0.2, 0.1, 0.1, 0.1, 0.1, 0.1, 0.1, 0.2, 0.7, 0.3, {{for i in 1..D sep ", "}}0.1{{end}}{{end}}]))

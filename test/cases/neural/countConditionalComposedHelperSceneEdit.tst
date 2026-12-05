-- (fixed: task count-conditional-composed-helper-edit-loses-probability; the
-- plan engine could not enumerate an object-valued helper result, so the call
-- shrink (soften o) could not be split on it.)
-- A count-conditional scene edit whose per-object step is a composition of
-- two unary helpers ("if at least two objects are metal, every large metal
-- object becomes rubber, then every large sphere becomes small":
-- step o = shrink (soften o)) over 4 slots of a 97-value CLEVR object. It used
-- to compile generate-only (the dense path is over budget, and with the budget
-- lifted it ran out of 3 GB). Now shrink is specialized per value of
-- soften's result (97 per slot) and the count absorbs each slot's
-- observation as for one helper. Found by experiments_nest
-- symbolic-latent-scene-editing (its 3-edit chain d18).
-- no-normalization: the output support is 97^4-wide, too wide for the sampled
-- sum-to-one check.
-- Every slot: P(Obj) 0.5, P(Sphere) 0.5, P(Large) 0.5, P(Metal) 0.5, so q = 0.25.
-- p(ob1 rubber) = 0.5 (0.5 + 0.25 (1 - 0.75^3)) = 0.322265625
-- P(count > 1 | ob1 Obj) = 0.5 (1 - 0.75^3) + 0.5 (3 q^2 (1-q) + q^3) = 0.3671875
-- p(ob1 small sphere) = 0.5 x 0.5 x (0.5 + 0.5 x 0.3671875) = 0.1708984375
no-normalization
p(Scene (Obj ANY ANY ANY Rubber) ANY ANY ANY, (2, [0.5, 0.5, 0.2, 0.5, 0.3, 0.5, 0.5, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.5, 0.5, 0.5, 0.5, 0.2, 0.5, 0.3, 0.5, 0.5, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.5, 0.5, 0.5, 0.5, 0.2, 0.5, 0.3, 0.5, 0.5, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.5, 0.5, 0.5, 0.5, 0.2, 0.5, 0.3, 0.5, 0.5, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.5, 0.5]))=(0.322265625, 0.0)
p(Scene (Obj Sphere Small ANY ANY) ANY ANY ANY, (2, [0.5, 0.5, 0.2, 0.5, 0.3, 0.5, 0.5, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.5, 0.5, 0.5, 0.5, 0.2, 0.5, 0.3, 0.5, 0.5, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.5, 0.5, 0.5, 0.5, 0.2, 0.5, 0.3, 0.5, 0.5, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.5, 0.5, 0.5, 0.5, 0.2, 0.5, 0.3, 0.5, 0.5, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.5, 0.5]))=(0.1708984375, 0.0)

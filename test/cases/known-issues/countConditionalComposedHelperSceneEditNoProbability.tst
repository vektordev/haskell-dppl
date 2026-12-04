-- A count-conditional scene edit whose per-object step is a composition of
-- two unary helpers ("if at least two objects are metal, every large metal
-- object becomes rubber, then every large sphere becomes small":
-- step o = shrink (soften o)) compiles generate-only at 4 slots: main has no
-- probability. The same program with one helper per slot (soften alone, 10
-- slots too) and the composed helper without the count condition both get
-- probability. With --materializationBudget 100000000 the compile runs out of
-- 3 GB, so this is an enumeration wall, not a missing rule. Python only (the
-- interpreter has no budget). Found by experiments_nest
-- symbolic-latent-scene-editing (its 3-edit chain d18); docs task
-- count-conditional-composed-helper-edit-loses-probability.
-- Every slot: P(Obj) 0.5, P(Sphere) 0.5, P(Large) 0.5, P(Metal) 0.5, so q = 0.25.
-- p(ob1 rubber) = 0.5 (0.5 + 0.25 (1 - 0.75^3)) = 0.322265625
-- P(count > 1 | ob1 Obj) = 0.5 (1 - 0.75^3) + 0.5 (3 q^2 (1-q) + q^3) = 0.3671875
-- p(ob1 small sphere) = 0.5 x 0.5 x (0.5 + 0.5 x 0.3671875) = 0.1708984375
expect-failure: broken
backends: python
p(Scene (Obj ANY ANY ANY Rubber) ANY ANY ANY, (2, [0.5, 0.5, 0.2, 0.5, 0.3, 0.5, 0.5, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.5, 0.5, 0.5, 0.5, 0.2, 0.5, 0.3, 0.5, 0.5, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.5, 0.5, 0.5, 0.5, 0.2, 0.5, 0.3, 0.5, 0.5, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.5, 0.5, 0.5, 0.5, 0.2, 0.5, 0.3, 0.5, 0.5, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.5, 0.5]))=(0.322265625, 0.0)
p(Scene (Obj Sphere Small ANY ANY) ANY ANY ANY, (2, [0.5, 0.5, 0.2, 0.5, 0.3, 0.5, 0.5, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.5, 0.5, 0.5, 0.5, 0.2, 0.5, 0.3, 0.5, 0.5, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.5, 0.5, 0.5, 0.5, 0.2, 0.5, 0.3, 0.5, 0.5, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.5, 0.5, 0.5, 0.5, 0.2, 0.5, 0.3, 0.5, 0.5, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.5, 0.5]))=(0.1708984375, 0.0)

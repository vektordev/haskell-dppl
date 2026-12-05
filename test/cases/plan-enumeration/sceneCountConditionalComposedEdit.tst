-- "If at least two objects are metal, every large metal object becomes rubber,
-- then every large sphere becomes small", the per-object step composing two
-- helpers (step o = shrink (soften o)), over a 4-slot product read (task
-- count-conditional-composed-helper-edit-loses-probability). shrink's argument
-- is an object-valued helper result, so the plan engine splits the call on
-- that object's values (9 per slot); before, it could not enumerate an object
-- value and refused. The default compile enumerates the 6561 scenes densely;
-- PlanEngineMatchesDense checks the plan engine (budget 0). Logits per object:
-- [Nil, Obj, Cube, Sphere, Small, Large, Rubber, Metal]. Values from
-- brute-force enumeration of the 6561 scenes in Python. no-normalization: the
-- output support is 3153 scenes, more than the sampler's draws cover.
no-normalization
p(Scene (Obj Sphere Small Rubber) (Obj Cube Large Rubber) Nil (Obj Sphere Small Metal), (2, [0.3, 0.7, 0.4, 0.6, 0.5, 0.5, 0.1, 0.9, 0.2, 0.8, 0.7, 0.3, 0.35, 0.65, 0.5, 0.5, 0.1, 0.9, 0.25, 0.75, 0.6, 0.4, 0.3, 0.7, 0.4, 0.6, 0.55, 0.45, 0.2, 0.8, 0.45, 0.55]))=(0.00023837814, 0.0)
p(Scene (Obj Sphere Large Metal) Nil (Obj Cube Small Rubber) Nil, (2, [0.3, 0.7, 0.4, 0.6, 0.5, 0.5, 0.1, 0.9, 0.2, 0.8, 0.7, 0.3, 0.35, 0.65, 0.5, 0.5, 0.1, 0.9, 0.25, 0.75, 0.6, 0.4, 0.3, 0.7, 0.4, 0.6, 0.55, 0.45, 0.2, 0.8, 0.45, 0.55]))=(0.00061236, 0.0)
p(Scene (Obj Cube Large Rubber) (Obj Sphere Small Rubber) (Obj Cube Large Metal) (Obj Sphere Small Rubber), (2, [0.3, 0.7, 0.4, 0.6, 0.5, 0.5, 0.1, 0.9, 0.2, 0.8, 0.7, 0.3, 0.35, 0.65, 0.5, 0.5, 0.1, 0.9, 0.25, 0.75, 0.6, 0.4, 0.3, 0.7, 0.4, 0.6, 0.55, 0.45, 0.2, 0.8, 0.45, 0.55]))=(9.001692e-07, 0.0)
p(Scene Nil Nil Nil Nil, (2, [0.3, 0.7, 0.4, 0.6, 0.5, 0.5, 0.1, 0.9, 0.2, 0.8, 0.7, 0.3, 0.35, 0.65, 0.5, 0.5, 0.1, 0.9, 0.25, 0.75, 0.6, 0.4, 0.3, 0.7, 0.4, 0.6, 0.55, 0.45, 0.2, 0.8, 0.45, 0.55]))=(0.0024, 0.0)
p(Scene (Obj ANY ANY Rubber) ANY ANY ANY, (2, [0.3, 0.7, 0.4, 0.6, 0.5, 0.5, 0.1, 0.9, 0.2, 0.8, 0.7, 0.3, 0.35, 0.65, 0.5, 0.5, 0.1, 0.9, 0.25, 0.75, 0.6, 0.4, 0.3, 0.7, 0.4, 0.6, 0.55, 0.45, 0.2, 0.8, 0.45, 0.55]))=(0.3381469, 0.0)
p(Scene (Obj Sphere Small ANY) ANY ANY ANY, (2, [0.3, 0.7, 0.4, 0.6, 0.5, 0.5, 0.1, 0.9, 0.2, 0.8, 0.7, 0.3, 0.35, 0.65, 0.5, 0.5, 0.1, 0.9, 0.25, 0.75, 0.6, 0.4, 0.3, 0.7, 0.4, 0.6, 0.55, 0.45, 0.2, 0.8, 0.45, 0.55]))=(0.37982532, 0.0)
p(Scene ANY (Obj Sphere Large ANY) ANY ANY, (2, [0.3, 0.7, 0.4, 0.6, 0.5, 0.5, 0.1, 0.9, 0.2, 0.8, 0.7, 0.3, 0.35, 0.65, 0.5, 0.5, 0.1, 0.9, 0.25, 0.75, 0.6, 0.4, 0.3, 0.7, 0.4, 0.6, 0.55, 0.45, 0.2, 0.8, 0.45, 0.55]))=(0.042196206, 0.0)
p(Scene ANY ANY (Obj ANY Large Metal) ANY, (2, [0.3, 0.7, 0.4, 0.6, 0.5, 0.5, 0.1, 0.9, 0.2, 0.8, 0.7, 0.3, 0.35, 0.65, 0.5, 0.5, 0.1, 0.9, 0.25, 0.75, 0.6, 0.4, 0.3, 0.7, 0.4, 0.6, 0.55, 0.45, 0.2, 0.8, 0.45, 0.55]))=(0.03748248, 0.0)

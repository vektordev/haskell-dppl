-- (fixed: task cross-slot-scene-edit-exceeds-python-paren-depth; the spill pass refused a bare nullary constructor.)
-- A cross-slot conditional scene edit ("if object 1 is metal, object 2
-- becomes rubber") over a two-slot product of 97-value CLEVR objects compiles,
-- but the emitted Python does not load: main.forward's enumerated-mass line
-- (`l_N_enum_mass = vec_sum([((cse_2:=ob2(sample)), ((cse_1:=ob1(sample)),
-- ((l_N_guarded:=(... extractCLEVR_auto.forward(...) ...`) nests about two
-- levels per enumerated object value (214 here; 55 with a 17-value object,
-- which loads), past CPython's 200, so import raises "SyntaxError: too many
-- nested parentheses". Python only: the interpreter answers. The same edit
-- loaded at 8b8223d. Found by experiments_nest symbolic-latent-scene-editing
-- (its 10-slot d03/d05/d13/d14/d16 edit programs); docs task
-- cross-slot-scene-edit-exceeds-python-paren-depth.
-- no-normalization: the output support is 97 x 97 scenes, too wide for the sampled
-- sum-to-one check.
-- P(ob1 Obj and Metal) = 0.6 x 0.8 = 0.48
-- p(Scene ANY (Obj ANY ANY ANY Rubber)) = 0.9 x (0.48 + 0.52 x 0.7) = 0.7596
-- p(Scene ANY (Obj Sphere ANY ANY Metal)) = 0.9 x 0.3 x 0.52 x 0.3 = 0.04212
no-normalization
p(Scene ANY (Obj ANY ANY ANY Rubber), (2, [0.4, 0.6, 0.2, 0.3, 0.5, 0.5, 0.5, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.2, 0.8, 0.1, 0.9, 0.3, 0.3, 0.4, 0.6, 0.4, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.7, 0.3]))=(0.7596, 0.0)
p(Scene (Obj ANY ANY ANY Metal) ANY, (2, [0.4, 0.6, 0.2, 0.3, 0.5, 0.5, 0.5, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.2, 0.8, 0.1, 0.9, 0.3, 0.3, 0.4, 0.6, 0.4, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.7, 0.3]))=(0.48, 0.0)
p(Scene ANY (Obj Sphere ANY ANY Metal), (2, [0.4, 0.6, 0.2, 0.3, 0.5, 0.5, 0.5, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.2, 0.8, 0.1, 0.9, 0.3, 0.3, 0.4, 0.6, 0.4, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.125, 0.7, 0.3]))=(0.04212, 0.0)

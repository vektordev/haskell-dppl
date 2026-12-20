-- A theta-parameterised coinflip (`Uniform < theta ts @ 0`) guarding a test
-- of a neural scene over the materialization budget (8 slots of
-- Nil | Obj Col: 4^8 joint readings), so the plan path compiles the test.
-- The plan engine's factorization guard (planFactorExternals) descended into
-- the ThetaI node's theta-tree source, the parameter `ts`, which
-- ModalityInfer leaves unannotated, and refused the coinflip as a read of an
-- enclosing random binding: the module had generate only. A parameter read
-- is deterministic whatever its source, so the coinflip is a fresh,
-- independent factor (task theta-coinflip-over-plan-path-scene-no-probability,
-- formerly the known issue thetaCoinflipOverPlanPathSceneNoProbability).
--
-- ORACLE: P(True) = theta * prod_i P(Nil_i), slot i's logits
-- [Nil, Obj | Red, Green, Blue]; P(Nil_i) = 0.5 0.4 0.6 0.7 0.8 0.3 0.9 0.5,
-- product 0.009072. The True and False rows at each theta sum to one.
--
-- no-normalization: main's first parameter is a ThetaTree, which the
-- Normalization sweep's parameter draws (Symbol envelopes) do not supply.
no-normalization
p(True, ThetaTree [0.3][], (2, [0.5, 0.5, 0.2, 0.3, 0.5, 0.4, 0.6, 0.2, 0.3, 0.5, 0.6, 0.4, 0.2, 0.3, 0.5, 0.7, 0.3, 0.2, 0.3, 0.5, 0.8, 0.2, 0.2, 0.3, 0.5, 0.3, 0.7, 0.2, 0.3, 0.5, 0.9, 0.1, 0.2, 0.3, 0.5, 0.5, 0.5, 0.2, 0.3, 0.5]))=(0.0027216, 0.0)
p(False, ThetaTree [0.3][], (2, [0.5, 0.5, 0.2, 0.3, 0.5, 0.4, 0.6, 0.2, 0.3, 0.5, 0.6, 0.4, 0.2, 0.3, 0.5, 0.7, 0.3, 0.2, 0.3, 0.5, 0.8, 0.2, 0.2, 0.3, 0.5, 0.3, 0.7, 0.2, 0.3, 0.5, 0.9, 0.1, 0.2, 0.3, 0.5, 0.5, 0.5, 0.2, 0.3, 0.5]))=(0.9972784, 0.0)
p(True, ThetaTree [1.0][], (2, [0.5, 0.5, 0.2, 0.3, 0.5, 0.4, 0.6, 0.2, 0.3, 0.5, 0.6, 0.4, 0.2, 0.3, 0.5, 0.7, 0.3, 0.2, 0.3, 0.5, 0.8, 0.2, 0.2, 0.3, 0.5, 0.3, 0.7, 0.2, 0.3, 0.5, 0.9, 0.1, 0.2, 0.3, 0.5, 0.5, 0.5, 0.2, 0.3, 0.5]))=(0.009072, 0.0)
p(True, ThetaTree [0.0][], (2, [0.5, 0.5, 0.2, 0.3, 0.5, 0.4, 0.6, 0.2, 0.3, 0.5, 0.6, 0.4, 0.2, 0.3, 0.5, 0.7, 0.3, 0.2, 0.3, 0.5, 0.8, 0.2, 0.2, 0.3, 0.5, 0.3, 0.7, 0.2, 0.3, 0.5, 0.9, 0.1, 0.2, 0.3, 0.5, 0.5, 0.5, 0.2, 0.3, 0.5]))=(0.0, 0.0)
p(False, ThetaTree [0.0][], (2, [0.5, 0.5, 0.2, 0.3, 0.5, 0.4, 0.6, 0.2, 0.3, 0.5, 0.6, 0.4, 0.2, 0.3, 0.5, 0.7, 0.3, 0.2, 0.3, 0.5, 0.8, 0.2, 0.2, 0.3, 0.5, 0.3, 0.7, 0.2, 0.3, 0.5, 0.9, 0.1, 0.2, 0.3, 0.5, 0.5, 0.5, 0.2, 0.3, 0.5]))=(1.0, 0.0)

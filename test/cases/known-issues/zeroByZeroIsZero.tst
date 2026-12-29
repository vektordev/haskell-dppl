-- 0.0 / 0.0 is NaN in IEEE arithmetic, so 0.0 is impossible. The rule that a
-- statically zero factor makes a product zero (IRCompiler.Monad.lawPoint) fires
-- on its desugaring, mult 0.0 (recip 0.0): generate and the density both answer
-- 0.0. Where an enumerated operand holds the same expression only generate does,
-- and contradicts the density: N + N with N = (if Uniform < 0.5 then 0.0 / 0.0
-- else 1.0) draws 1.0 half the time and p(1.0) is impossible.
-- Docs task zero-factor-rule-not-ieee-for-nan.
expect-failure: wrong-result
p(0.0) = (1.0, 0.0)

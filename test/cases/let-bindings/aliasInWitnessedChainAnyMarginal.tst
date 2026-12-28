-- letWitnessedChain with an alias (draw x2 = x) between the chain's root and
-- its first step, the AliasIntro rewrite at x. The ANY-marginal probability
-- variants were refused at compile time ("a compiled probability ... body
-- draws randomness instead of computing an exact probability") at 6ce80d3;
-- they answer as the alias-free spelling does by 026be6c (fixing commit not
-- bisected). Docs task alias-before-any-marginal-draws-randomness-refused.
p((0.5, (1.0, 1.5)))=(1.0, 3.0)
p((0.5, (1.0, 2.8))) is impossible
p((0.5, (1.0, ANY)))=(1.0, 2.0)
p((0.5, (ANY, ANY)))=(1.0, 1.0)

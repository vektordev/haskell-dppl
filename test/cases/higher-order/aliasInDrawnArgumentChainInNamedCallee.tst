-- drawnArgumentChainInNamedCallee with an alias of the callee's chain step
-- (draw s3 = s2), the AliasIntro rewrite at s2. The (ANY, ANY) mask variant
-- was refused at compile time as drawing randomness at 6ce80d3; it answers as
-- the alias-free spelling does by 026be6c. Docs task
-- alias-before-any-marginal-draws-randomness-refused.
p((0.0, (0.5, ANY)))=(0.1404537443096252, 2.0)
p((0.0, (0.5, 1.0)))=(0.04944889338563758, 3.0)
p((0.0, (ANY, ANY)))=(0.3989422804014327, 1.0)

p(True, (2, [0.3, 0.7, 0.5, 0.5]), (2, [0.6, 0.4, 0.1, 0.9]))=(0.46, 0.0)
p(False, (2, [0.3, 0.7, 0.5, 0.5]), (2, [0.6, 0.4, 0.1, 0.9]))=(0.54, 0.0)
p(True, (2, [1.0, 0.0, 0.5, 0.5]), (2, [1.0, 0.0, 0.2, 0.8]))=(1.0, 0.0)
-- The ADT-shaped sibling of helperOnTwoInlineNeuralReads: a helper applied
-- straight to two independent ADT-valued neural reads, comparing a field of
-- each (task helper-on-two-inline-neural-reads-no-probability). Besides the
-- read opened as a call argument, it needs the plan traversal to measure an
-- equality whose both sides are plan-dependent: two constructor-flag regions
-- of the enum-like Color, split per value of the left side
-- (Plan.coupleEq). Found by experiments_nest shared-symbolic-interlingua.
-- Each Thing's plan is [color Red, color Green, shade Red, shade Green]:
-- P(True) = 0.3*0.6 + 0.7*0.4 = 0.46.

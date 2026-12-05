-- The correlated twin of uniformConjunctParamEquality: both conjuncts read the
-- same draw c, so the result is P(c = 0) at t = 0 and impossible at t = 1, not
-- the product of the conjuncts' marginals (task
-- uniform-conjunct-with-param-equality-refused).
p(True, 0)=(0.3, 0)
p(True, 1) is impossible
p(False, 0)=(0.7, 0)
p(False, 1)=(1.0, 0)

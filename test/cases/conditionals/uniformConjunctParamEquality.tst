-- A fresh `Uniform < 0.5` conjoined with an equality between a deterministic
-- parameter and an enumerated draw. It was refused (toIRInference's catch-all
-- at the `and`) because `t == c` carried no DiscreteValues tag: the parameter
-- has no listed values. Since task uniform-conjunct-with-param-equality-refused
-- an equality over discrete operand types is tagged {True, False} like the
-- comparisons, so the and/or grid takes it. p(True | t) = 0.5 * P(c = t).
p(True, 0)=(0.25, 0)
p(True, 1)=(0.25, 0)
p(True, 2) is impossible
p(False, 0)=(0.75, 0)
p(False, 2)=(1.0, 0)

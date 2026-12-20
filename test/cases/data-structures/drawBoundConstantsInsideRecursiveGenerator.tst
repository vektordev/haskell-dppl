-- recursiveLengthOfRecursiveList with the base-case test's and the recursive
-- call's constants bound by a `draw` inside the generator (`draw z = 0 in
-- k == z`, `rollout (draw d = 1 in k - d)`), the DrawIntro rewrite at those
-- sites: the same answer. Inside the unrolled `rollout 3` such a `let` of a
-- closed constant is itself a closed constant (Analysis.closedConstant), so
-- it decides the arm and keeps the recursive call's argument closed. It was
-- refused ("no inference engine applies to the parameter bound by the call of
-- 'len'"). Task draw-intro-around-recursive-callee-argument-floored.
p(True)=(0.75, 0.0)
p(False)=(0.25, 0.0)

-- anySlotThroughInverseNested with the inner tuple bound by a draw (the
-- draw-intro rewrite at (log x, 2.0)). As its DrawBoundConstant twin, plus a
-- field that is a let-bound variable: unoptimized, the comparison follows it
-- to its binding's construction instead of evaluating log ANY. Task
-- draw-intro-wildcard-slot-interpreter-type-errors.
p(((ANY, 2.0), 1.0))=(0.5, 0.0)
p(((ANY, 3.0), 1.0)) is impossible
p(((-0.3, 2.0), 1.0))=(0.7408182206817179, 1.0)
p(((-0.9, 2.0), 1.0)) is impossible
p(((0.5, 2.0), 1.0)) is impossible
p(((ANY, 2.0), 0.0))=(0.5, 0.0)
p(((0.3, 2.0), 0.0))=(1.0, 1.0)
p((ANY, 1.0))=(0.5, 0.0)
p(((ANY, ANY), ANY))=(1.0, 0.0)

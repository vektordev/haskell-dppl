-- anySlotThroughInverseNested with the outer tuple's last field bound by a
-- draw (the draw-intro rewrite at 1.0). The residue factor at a wildcard
-- witness compared the draw's body as one bound value, evaluating log ANY
-- ("Log can only evaluate on a floating point numbers") at -O0 and -O2 alike;
-- the body's tuple is now compared field by field. Task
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

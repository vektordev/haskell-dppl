p(0, (2, [0.5, 0.5, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]), (2, [0.2, 0.8, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]))=(0.1, 0.0)
p(1, (2, [0.5, 0.5, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]), (2, [0.2, 0.8, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]))=(0.5, 0.0)
p(2, (2, [0.5, 0.5, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]), (2, [0.2, 0.8, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]))=(0.4, 0.0)
p(9, (2, [0.1, 0.1, 0.1, 0.1, 0.1, 0.1, 0.1, 0.1, 0.1, 0.1]), (2, [0.1, 0.1, 0.1, 0.1, 0.1, 0.1, 0.1, 0.1, 0.1, 0.1]))=(0.1, 0.0)
p(18, (2, [0.1, 0.1, 0.1, 0.1, 0.1, 0.1, 0.1, 0.1, 0.1, 0.1]), (2, [0.1, 0.1, 0.1, 0.1, 0.1, 0.1, 0.1, 0.1, 0.1, 0.1]))=(0.01, 0.0)
-- A two-argument helper applied straight to two independent neural reads
-- (task helper-on-two-inline-neural-reads-no-probability). It used to have no
-- probability variant: the leading-argument binding's plan traversal refused
-- the second read as a call argument ("neither a plan slice nor deterministic
-- given scope"). A fresh read passed as an argument is the same draw as the
-- draw-bound spelling `draw a = readMNist x1 in draw b = readMNist x2 in add a b`,
-- and is now opened as a second plan of the traversal (Plan.planOpenRead).
-- integrate stays refused: a CDF through a call binding two random arguments.
-- P(main = s) = sum_d p1(d) * p2(s - d): with p1 = [0.5, 0.5], p2 = [0.2, 0.8]
-- (rest 0), p(0) = 0.1, p(1) = 0.5*0.8 + 0.5*0.2 = 0.5, p(2) = 0.4; with both
-- uniform, p(9) = 10/100 and p(18) = 1/100.

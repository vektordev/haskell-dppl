-- A helper whose argument `a` scales a recovered binding (`a*u1`), where the
-- binding it helps recover (`u2`) is a side operand of another latent's
-- recovery (`x3` from `u2 + x3`). At the first point u1 = 0.3,
-- u2 = 0.2 - 0.7*0.3, x3 = 0.4 - u2, x2 = u2 - x3, x1 = u1 - x2 - x3; the
-- Jacobian is 1. The function was sample-only: f's body, chained with `a`
-- unknown, does not recover u1, which was then a fresh Gaussian shared by two
-- slots. Task helper-param-scaled-side-operand-no-probability.
p((0.4,(0.3,0.2)))=(0.05093955, 3.0)
p((1.5,(-0.4,0.9)))=(0.01196206, 3.0)

-- The argument of helperParameterPointMassLaw is itself a draw chain whose
-- value is the point 0.0: its law is the chain body's Dirac, and that reaches
-- the helper's parameter too (task helper-parameter-loses-point-mass-law,
-- fourth repro row; answered p(0.0) impossible).
p(0.0)=(1.0, 0.0)
p(0.5) is impossible
cdf(0.0)=(1.0, 0.0)

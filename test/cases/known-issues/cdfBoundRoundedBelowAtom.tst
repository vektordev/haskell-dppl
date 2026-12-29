-- P(X <= 0.57) holds the atom 0.7 * 0.1 + 0.5 = 0.57 (mass 0.4): 0.8548218. The bound is
-- carried back as (0.57 - 0.5) / 0.1 = 0.6999999999999995, below 0.7, and the atom is lost.
-- Docs task cdf-bound-rounded-below-atom-loses-its-mass.
expect-failure: wrong-result
cdf(0.57)=(0.4548218, 0.0)

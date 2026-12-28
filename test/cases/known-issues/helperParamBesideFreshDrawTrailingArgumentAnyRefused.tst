-- The parameter is handed on unchanged to the ANY slot, but the call is
-- compiled at `g Uniform`, which still awaits s, and the marginal is refused at
-- run time. `g s x` called as `g 2.0 Uniform` answers phi(0.25) / 2 at dim 1.
-- Docs task marginal-of-param-handed-on-refused-in-two-spellings.
expect-failure: broken
p((ANY, 0.5))=(0.19333406, 1.0)

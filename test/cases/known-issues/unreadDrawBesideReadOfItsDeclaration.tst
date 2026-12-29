-- f never reads v, so v integrates out: phi(0.5) * 0.4, as with the pair written
-- in place of n. Verified at 5788b9f9.
-- Docs task draw-passed-only-to-an-unread-parameter-is-refused-beside-a-declaration.
expect-failure: refused "set-valued witness construction failed for the binding of 'v'"
p((0.5, True))=(0.1408261, 1.0)
cdf((0.5, True))=(0.6914625, 0.0)

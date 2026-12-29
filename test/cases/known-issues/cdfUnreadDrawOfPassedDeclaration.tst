-- Phi(0.373) * Phi(0.3227) = 0.4043843, as with `draw v = Normal`. The unread v
-- is taken for the n passed beside it, and measured too.
-- Docs task two-references-to-a-random-declaration-read-as-one-draw.
expect-failure: wrong-result
cdf((0.373, 0.3227))=(0.2533624, 0.0)

-- Each reference to n is a draw of its own: phi(0.3) * Phi(0.3), as
-- `main = f Normal Normal` answers. The CDF is refused, as there.
-- Docs task two-references-to-a-random-declaration-read-as-one-draw.
p((0.3, True))=(0.2356639, 1.0)
p((0.3, False))=(0.1457239, 1.0)
p((ANY, True))=(0.6179114, 0.0)
p((0.3, ANY))=(0.3813878, 1.0)

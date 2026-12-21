-- (Uniform - 0.25) / 0.0 is -Infinity where Uniform < 0.25 and +Infinity
-- above it: two point masses, 0.25 at -Infinity (task
-- zero-divisor-probability-disagrees-with-generate).
p(True)=(0.25, 0.0)
p(False)=(0.75, 0.0)

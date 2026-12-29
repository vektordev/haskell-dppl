-- An unobserved element ahead of an observed one, in a list built by recursion:
-- it integrates out, and phi(0.5) is left. The interpreter stops with "Normal
-- Gen is not det", emitted Python answers impossible: the tail is generated and
-- compared. `Normal : g (n - 1)` is right.
-- Docs task unobserved-draw-before-recursive-tail-generates-the-tail.
expect-failure: broken
p([ANY, 0.5]) = (0.3520653, 1.0)

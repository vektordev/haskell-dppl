-- The set-witness engine recovers q, and evaluates the Uniform's density at the
-- wildcard: "Expression must be the density of a valid distribution".
-- Docs task set-witness-density-at-wildcard-crashes.
expect-failure: broken
p((0.5, (0.3, ANY)))=(1.0, 1.0)

-- The list twin of wholeDrawBesideItsFieldPartlyOpen: correct is phi(0.466) = 0.357895 at
-- dim 2. Task wildcard-leaf-without-domain-reaches-reads-as-value.
expect-failure: wrong-result
p(([ANY, 0.5], Just 0.466))=(1.0, 1.0)

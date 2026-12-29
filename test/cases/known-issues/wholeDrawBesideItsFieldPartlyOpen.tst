-- A drawn tuple beside a field of itself. A query that leaves the field open inside the
-- tuple but gives it beside drops the Normal: the value beside is matched against the
-- ANY. Correct is 0.6 phi(0.466) at dim 1, as at ((0.466, 1), 0.466).
-- Task wildcard-leaf-without-domain-reaches-reads-as-value.
expect-failure: wrong-result
p(((ANY, 1), 0.466))=(0.6, 0.0)

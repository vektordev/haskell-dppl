-- Two reads of one element. A slot the query leaves open, whole or inside its `Just`, is
-- answered from the other read. Task no-partial-functions-total-head-tail.
p((Just 0.3, Just 0.3))=(1.0, 1.0, False)
p((Just 0.3, Just 0.4)) is impossible
p((Just 1.3, Just 1.3)) is impossible
p((Just ANY, Just 0.3))=(1.0, 1.0, False)
p((Just 0.3, Just ANY))=(1.0, 1.0, False)
p((Just ANY, Just 1.3)) is impossible
p((ANY, Just 0.3))=(1.0, 1.0, False)

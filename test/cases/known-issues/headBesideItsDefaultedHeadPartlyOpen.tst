-- As wholeListBesideItsHeadPartlyOpen, with the second read behind a test: the open
-- `Just ANY` is taken for the head, and 0.111 is matched against it. Correct is
-- phi(0.111) = 0.396492 at dim 1. Task wildcard-leaf-without-domain-reaches-reads-as-value.
expect-failure: wrong-result
p((Just ANY, 0.111))=(1.0, 0.0)

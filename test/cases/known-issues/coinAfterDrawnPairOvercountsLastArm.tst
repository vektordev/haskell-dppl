-- A coin drawn after a pair of records with a continuous field, in a condition with
-- one record's constructor test. Correct is 0.35, 0.26, 0.39; the last arm answers 0.81,
-- so the probabilities sum to 1.42. With the coin drawn first it is right. Docs-repo
-- task coin-drawn-after-structured-draw-overcounts-last-arm.
expect-failure: wrong-result
p(1)=(0.35, 0.0)
p(2)=(0.26, 0.0)
p(3)=(0.81, 0.0)

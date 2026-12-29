-- Verified at commit 549695e5 on dev: the factor 1/2 of `snd o * 2.0` is lost
-- where the other field of the drawn pair is a Maybe that holds an outer draw
-- (correct: 0.1368649 and 0.15). Docs-repo task
-- scaled-field-beside-maybe-of-outer-draw-loses-the-jacobian.
expect-failure: wrong-result
p((Just 0.2, 0.79))=(0.2737299, 2.0)
p((Nothing, 0.79))=(0.3, 1.0)

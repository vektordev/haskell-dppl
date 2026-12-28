-- The result is certain, so p([[False]]) is 1. The default -O2 answers 2: the
-- unread v2 gets mass 1 at [True] and also at [False], which it cannot take.
-- -O0 and -O1 answer 1. Found by prop_Fuzz_BackendsAgree, replay 850308, at
-- 1f02d4c7.
-- Docs task unread-mixture-before-discarded-draw-doubles-probability-at-o2.
expect-failure: wrong-result
p([[False]], (2, [0.25, 0.75]))=(2.0, 0.0)

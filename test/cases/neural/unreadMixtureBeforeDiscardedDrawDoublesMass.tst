-- The result is certain. The optimizer folded [True] == [False] to True, taking lists of
-- one length for equal, and -O2 answered 2. Docs task
-- unread-mixture-before-discarded-draw-doubles-probability-at-o2.
p([[False]], (2, [0.25, 0.75]))=(1.0, 0.0)

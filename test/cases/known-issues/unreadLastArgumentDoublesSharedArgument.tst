-- Both slots are x: phi(0.1) = 0.3969525 at dim 1 on the diagonal, impossible
-- off it. The unread second argument makes the two reads of x two draws.
-- Docs task unread-last-argument-makes-two-draws-of-an-argument-read-twice.
expect-failure: wrong-result
p((0.1, 0.1)) = (0.1575713, 2.0)
p((0.1, 0.6)) = (0.1322744, 2.0)

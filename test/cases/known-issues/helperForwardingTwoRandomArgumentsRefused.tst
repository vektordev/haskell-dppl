-- `main = f Normal Normal` answers phi(0.4) * phi(-0.1) = 0.1461858 at (0.4, 0.3),
-- dim 2; through h, which only passes its arguments on, it is refused.
-- Docs task helper-forwarding-two-random-arguments-refused.
expect-failure: refused "set-valued witness construction failed"

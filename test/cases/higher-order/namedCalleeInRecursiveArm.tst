-- A recursive walk that passes a named helper's result (`wrap acc`) as its
-- next state, in one arm of a branch on an enumerated draw, while the other
-- arm builds the state from that draw (`acc + t + 1`). acc reaches 2 only
-- when both draws are 0 (0 -> 1 -> 2): p(True) = 0.3^2.
-- Was generate-only from 814c061 until task
-- named-callee-floor-drops-recursive-walk-probability: the named-callee floor
-- did not count `wrap acc` as a point where `acc` is one (pointHere refused
-- every call of a top-level declaration), so the recursive closure at a
-- random `acc` (the other arm's) was floored sample-only, and the fixpoint
-- carried that to every call of `go`. Inlining `wrap` always compiled. The
-- task's repro counted down an Int (`go k acc`, `if k == 0`), which batched
-- mode does not take (recursion under an unsplit value branch); this walks a
-- list tail instead and fails the same way without the fix.
p(True)=(0.09, 0.0)
p(False)=(0.91, 0.0)

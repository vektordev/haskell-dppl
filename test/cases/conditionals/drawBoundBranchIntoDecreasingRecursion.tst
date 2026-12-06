-- A draw-bound enumerated value in main, then a branch on it whose arm calls a
-- structurally decreasing walk (`walk (tail xs)`) over a constant list. The
-- walk alone answers 0.25. Behind the draw binding it was refused by
-- requireDeterministicUnderEnum ("... draws fresh randomness by calling
-- walk_gen, which is on a recursive call cycle"), and so was a dead binding
-- (`draw r = Uniform < 0.5 in walk [1, 2]`, 0.25), until 8cc1a81
-- (reentersUnchanged: a call into the cycle is admitted when every chain back
-- into the enclosing function changes an argument). Found by experiments_nest
-- handwritten-arithmetic-roundtrip rung 3; docs task
-- decreasing-recursion-under-enumerated-branch-refused (formerly the
-- known-issues pin drawBoundBranchIntoDecreasingRecursionRefused).
-- p(True) = 0.5 * 0.5 * 0.5 = 0.125.
p(True)=(0.125, 0.0)
p(False)=(0.875, 0.0)

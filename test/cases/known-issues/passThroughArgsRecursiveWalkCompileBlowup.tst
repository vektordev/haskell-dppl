-- docs ticket pass-through-args-multiply-recursive-walk-compile-time: rung 1's
-- tree walk (experiments_nest handwritten-arithmetic-roundtrip,
-- probes/valid_blanktree.spll.in, 3 cells) with two extra Int arguments `k j`
-- that every recursive call passes through unchanged and nothing reads.
-- Compile time (stack run ... compile -l python, 32667f5 on dev): no extra
-- argument 14 s, one (`k`) 37 s, two (`k j`, this file) 176 s; the emitted
-- Python is the same size (80.2 / 80.3 / 80.4 KB). With the walk also carrying
-- an Opts record (4 Ints, 5 Symbols) the compile ran past 9 minutes and was
-- killed. Found by rung 3, whose LM selection carried the last two read
-- symbols down the walk; the workaround (select in main, per reading) is
-- complete. Idealized: compiles within a small factor of the 14 s
-- no-argument walk, p(True) at the uniform rows is unchanged by the args.
expect-failure: hang
cap: 3000 MB

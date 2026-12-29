-- e is drawn from a and never read; the answer is that of `draw b = Uniform in draw f =
-- Uniform in (b, f)`, 1.0 at dim 2. Instead the whole compile dies on an unbound name.
-- Docs task unread-draw-between-read-draws-crashes-compile.
expect-failure: diagnostic "Could not find name in TypeEnv: b"

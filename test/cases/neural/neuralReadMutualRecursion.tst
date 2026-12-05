-- A per-cell neural read on a structural walk down a list of Symbols, split
-- over two mutually recursive functions (wantA reads a 1, then wantB reads a
-- 2, alternating): the shape of a recursive-descent parser with one function
-- per nonterminal. Every call on the cycle passes `tail xs`, so no chain of
-- calls re-enters a function with its own arguments, and each probability
-- function measures the other's call through its _prob instead of refusing it
-- as a generate-backed fallback (docs task neural-read-mutual-recursion-refused).
-- p(True) = glyph(x0)[1] * glyph(x1)[2] = 0.5 * 0.3 = 0.15; p(False) = 0.85;
-- the empty list is True with mass 1.
no-normalization
p(True, [(2, [0.2, 0.5, 0.3]), (2, [0.1, 0.6, 0.3])])=(0.15, 0.0)
p(False, [(2, [0.2, 0.5, 0.3]), (2, [0.1, 0.6, 0.3])])=(0.85, 0.0)
p(True, [])=(1.0, 0.0)

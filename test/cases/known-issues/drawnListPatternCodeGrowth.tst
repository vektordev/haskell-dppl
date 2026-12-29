-- A fixed-length pattern on a drawn list: the unoptimized code grows ~4x per element
-- (515 KB, 2.2 MB, 8.9 MB at 2, 3, 4), and at -O2 a pattern of 5 elements compiles for
-- minutes. Docs task drawn-list-pattern-code-exponential-in-length.
expect-failure: growth above polynomial 4
knob: N = 2, 3, 4, 5
metric: code-size
flags: -O 0 --noIntegrate

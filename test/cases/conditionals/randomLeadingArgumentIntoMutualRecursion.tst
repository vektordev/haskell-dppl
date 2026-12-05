-- A random Bool state (a two-state Markov chain, `trans fog`) passed as the
-- LEADING argument of a call whose callee recurses, through two mutually
-- recursive functions (step -> cont -> step). Found by the
-- publication-exploration rare-event probe (runs2.ppl, a run of consecutive
-- misses under Markov-switching fog). Enumeration marginalises the leading
-- argument (leadingEnumerableArgument, task
-- random-leading-argument-into-recursion-refused), and since task
-- neural-read-mutual-recursion-refused the generate-backed-fallback guard
-- admits a call into another function on the cycle when every chain of calls
-- back changes an argument (here cont -> step (n - 1)).
-- p(True) = 0.2 + 0.8 * 0.2 = 0.36.
p(True)=(0.36, 0.0)
p(False)=(0.64, 0.0)

-- `snd h` known False beside `head y` at (1.651, False): the set-witness engine took the
-- first witness of the pair whole, and the Normal was dropped (0.3 at dim 0). Task
-- no-partial-functions-total-head-tail.
p(([], Just (1.651, False)))=(0.0306289, 1.0, False)
p(([], Just (ANY, False)))=(0.3, 0.0, False)
p(([], Just (1.651, True))) is impossible
p(([(0.1, True)], Just (1.651, True)))=(0.0198584, 2.0, False)

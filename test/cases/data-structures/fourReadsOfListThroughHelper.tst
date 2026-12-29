-- Four reads, two of them the same. Merging them must not multiply the code by the
-- number of reads. Task no-partial-functions-total-head-tail.
p((Just 0.3, (Just [0.2], (False, Just 0.3))))=(0.3910427, 2.0, False)
p((Just 0.3, (Just [0.2], (False, Just 0.4)))) is impossible
p((Just 0.3, (Just [0.2], (True, Just 0.3)))) is impossible

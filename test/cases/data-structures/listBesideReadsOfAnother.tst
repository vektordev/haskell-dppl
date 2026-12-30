-- Reads of two lists of one draw. Compiled in 70 s when every case of one read
-- was measured with every case of the others.
-- Task total-reads-compile-time.
p((0.3, (Just [0.2], 2)))=(0.3813878, 2.0, False)
p((0.3, (Just [ANY], 2)))=(0.3813878, 1.0, False)
p((0.3, (Just [0.2], 1))) is impossible
p((ANY, (ANY, 2)))=(1.0, 0.0, False)

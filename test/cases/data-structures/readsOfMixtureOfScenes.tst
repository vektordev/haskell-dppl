-- A mixture of records, which is not split into a draw per field: every case of one
-- object's reads meets every case of the other's.
-- Task total-reads-compile-time.
p((7.0, (False, Red)))=(0.51, 0.0, False)
p((7.0, (False, Green)))=(0.21, 0.0, False)
p((0.5, (False, Red)))=(0.14, 1.0, False)
p((0.5, (True, Red))) is impossible

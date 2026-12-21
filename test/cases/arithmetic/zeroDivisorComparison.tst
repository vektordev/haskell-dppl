-- Division by a literal zero (task zero-divisor-probability-disagrees-with-generate):
-- Uniform / 0.0 is Infinity on every draw (IEEE, as generate computes it), so
-- the comparison is never True.
p(True)=(0.0, 0.0)
p(False)=(1.0, 0.0)

-- An equality test of one field of an aliased draw had no weight: True was impossible,
-- False 0.194186. Fixed with task
-- no-partial-functions-total-head-tail.
p((1.2, True))=(0.0776744, 1.0, False)
p((1.2, False))=(0.1165116, 1.0, False)

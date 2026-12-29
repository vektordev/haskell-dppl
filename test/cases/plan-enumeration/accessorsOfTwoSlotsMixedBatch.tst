batched
-- A batch that mixes both Bools with both colours: the split at one select meets the
-- other's mixed condition within its half (split_branch in pythonLibBatched.py).
-- Task no-partial-functions-total-adt-accessors.
p((True,Red), (2, [0.3, 0.7, 0.4, 0.6, 0.5, 1.0, 0.2, 0.8, 0.25, 0.75, -1.0, 0.5]))=(0.2800000, 0.0, False)
p((True,Green), (2, [0.3, 0.7, 0.4, 0.6, 0.5, 1.0, 0.2, 0.8, 0.25, 0.75, -1.0, 0.5]))=(0.4200000, 0.0, False)
p((False,Red), (2, [0.3, 0.7, 0.4, 0.6, 0.5, 1.0, 0.2, 0.8, 0.25, 0.75, -1.0, 0.5]))=(0.1200000, 0.0, False)
p((False,Green), (2, [0.3, 0.7, 0.4, 0.6, 0.5, 1.0, 0.2, 0.8, 0.25, 0.75, -1.0, 0.5]))=(0.1800000, 0.0, False)

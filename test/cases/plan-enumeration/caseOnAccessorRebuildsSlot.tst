-- Reads through the draw that `case` and `fromMaybe` make of an accessor of a neural slot.
-- Task no-partial-functions-total-adt-accessors.
p(Sc (Obj Green 0.2) Nil, (2, [0.3, 0.7, 0.4, 0.6, 0.5, 1.0, 0.2, 0.8, 0.25, 0.75, -1.0, 0.5]))=(0.0533943, 1.0, False)
p(Sc Nil (Obj Red 0.1), (2, [0.3, 0.7, 0.4, 0.6, 0.5, 1.0, 0.2, 0.8, 0.25, 0.75, -1.0, 0.5]))=(0.0042570, 1.0, False)
p(Sc (Obj Red 0.2) Nil, (2, [0.3, 0.7, 0.4, 0.6, 0.5, 1.0, 0.2, 0.8, 0.25, 0.75, -1.0, 0.5])) is impossible
p(Sc (Obj Green ANY) ANY, (2, [0.3, 0.7, 0.4, 0.6, 0.5, 1.0, 0.2, 0.8, 0.25, 0.75, -1.0, 0.5]))=(0.7000000, 0.0, False)

-- An accessor of a neural slot compared with a Just.
-- Task no-partial-functions-total-adt-accessors.
p(Sc (Obj Green 0.2) Nil, (2, [0.3, 0.7, 0.4, 0.6, 0.5, 1.0, 0.2, 0.8, 0.25, 0.75, -1.0, 0.5]))=(0.0320366, 1.0, False)
p(Sc Nil (Obj Red 0.1), (2, [0.3, 0.7, 0.4, 0.6, 0.5, 1.0, 0.2, 0.8, 0.25, 0.75, -1.0, 0.5]))=(0.0082301, 1.0, False)
p(Sc (Obj Red 0.2) Nil, (2, [0.3, 0.7, 0.4, 0.6, 0.5, 1.0, 0.2, 0.8, 0.25, 0.75, -1.0, 0.5])) is impossible
p(Sc (Obj Green ANY) ANY, (2, [0.3, 0.7, 0.4, 0.6, 0.5, 1.0, 0.2, 0.8, 0.25, 0.75, -1.0, 0.5]))=(0.4200000, 0.0, False)
p(Sc Nil Nil, (2, [0.3, 0.7, 0.4, 0.6, 0.5, 1.0, 0.2, 0.8, 0.25, 0.75, -1.0, 0.5]))=(0.1160000, 0.0, False)

-- Both slots of the nested pair open: the masked program compares the constant pair
-- (ANY, ANY), field by field.
-- Task no-partial-functions-total-adt-accessors.
p((True, (ANY, ANY)), (2, [0.3, 0.7, 0.4, 0.6, 0.5, 1.0, 0.2, 0.8, 0.25, 0.75, -1.0, 0.5]))=(0.7000000, 0.0, False)
p((True, ANY), (2, [0.3, 0.7, 0.4, 0.6, 0.5, 1.0, 0.2, 0.8, 0.25, 0.75, -1.0, 0.5]))=(0.7000000, 0.0, False)
p((ANY,(ANY,True)), (2, [0.3, 0.7, 0.4, 0.6, 0.5, 1.0, 0.2, 0.8, 0.25, 0.75, -1.0, 0.5]))=(0.8000000, 0.0, False)

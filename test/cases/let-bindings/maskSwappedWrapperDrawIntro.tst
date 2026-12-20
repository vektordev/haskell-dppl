-- maskSwappedWrapper (let-bindings corpus) with f's call bound by `draw z = f`
-- first, which is the rewrite-invariance net's draw-intro variant. (0.7, 0.6)
-- needs x = 0.3 and x = 0.6 at once, so it is impossible, as the
-- un-rewritten program says. Through `draw z = f` it answered 1.0 at dim 1:
-- `z`'s occurrence was recovered through one of the destructuring reads
-- only (tasks mask-variants-silence-reread-refusal-into-wrong-result,
-- structured-draw-reread-through-binder-drops-field).
p((0.7, 0.3))=(1.0, 1.0)
p((0.7, ANY))=(1.0, 1.0)
p((ANY, 0.3))=(1.0, 1.0)
p((0.7, 0.6)) is impossible
p((ANY, 1.5)) is impossible

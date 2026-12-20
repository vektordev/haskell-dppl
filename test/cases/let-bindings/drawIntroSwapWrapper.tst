-- let-bindings/maskSwappedWrapper with f's call bound by `draw z = f` first,
-- the rewrite-invariance net's draw-intro variant. (0.7, 0.6) needs x = 0.3
-- and x = 0.6 at once, so it is impossible; at ed239ed this form answered
-- 1.0 at dim 1 (known-issues/drawIntroSwapWrapperAnswersImpossible, task
-- mask-variants-silence-reread-refusal-into-wrong-result). The witness of z
-- is now recovered from both reads of the destructuring alias and merged
-- (tasks alias-of-tuple-component-before-helper-call-plus-vany-type-error,
-- structured-draw-reread-through-binder-drops-field; the latter's branch
-- carried this program as let-bindings/maskSwappedWrapperDrawIntro); rows
-- copied from the original.
p((0.7, 0.3))=(1.0, 1.0)
p((0.7, ANY))=(1.0, 1.0)
p((ANY, 0.3))=(1.0, 1.0)
p((0.7, 0.6)) is impossible
p((ANY, 1.5)) is impossible

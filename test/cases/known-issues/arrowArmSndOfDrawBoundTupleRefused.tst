-- arrowApplyIfSelectedProjected with the else arm's literal tuple bound by a
-- draw (the draw-intro rewrite at (2.0, \y -> 3.0)). The arm's function value
-- is snd of a bound tuple: the arrow-lifted mixture used to take the arm's
-- generated function for its inference closure and failed the IR contract
-- ("cannot match Float with (a, b)" at the arm's projection); it is now
-- refused by name. Without the draw (snd of the literal) it answers.
-- Idealized: p(1.0) = p(3.0) = 0.5. Task snd-of-draw-bound-tuple-function-arm-refused.
expect-failure: refused "here yields a value containing a function"

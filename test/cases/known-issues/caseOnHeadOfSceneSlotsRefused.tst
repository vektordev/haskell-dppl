-- `case [ob1 sc, ob2 sc] of { o : _ -> px o; [] -> Nothing }` answers (corpus sceneListCaseAccessor).
-- Correct: p(Just 0.5) = 0.7 phi(0.5) at dim 1.
-- Docs task plan-engine-refuses-head-of-list-literal.
expect-failure: refused "unsupported node in plan traversal: InjF isRight"

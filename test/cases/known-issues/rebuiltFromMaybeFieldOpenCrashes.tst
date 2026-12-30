-- "fromRight requires an Either: VAny": the payload's density is asked at the open field.
-- `case o of { Obj _ x -> Obj 2 x; Nil -> Nil }` answers.
-- Docs task set-witness-density-at-wildcard-crashes.
expect-failure: broken
p(Obj 2 ANY)=(0.7, 0.0, False)

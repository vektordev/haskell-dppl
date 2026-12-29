-- `tail`'s twin of headOfPossiblyEmptyList.
p(Nothing)=(0.3, 0.0, False)
p(Just [True])=(0.14, 0.0, False)
p(Just [False])=(0.56, 0.0, False)
p(Just []) is impossible
p(Just ANY)=(0.7, 0.0, False)

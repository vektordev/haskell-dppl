-- An Either inside a Maybe: the union of the values of `right v` and `left ()`
-- meets an empty flat set where the other arm has a structured one. Docs-repo task
-- union-of-empty-and-structured-value-set-crashes.
expect-failure: diagnostic "unionMultiValues: mismatched value-set shapes"

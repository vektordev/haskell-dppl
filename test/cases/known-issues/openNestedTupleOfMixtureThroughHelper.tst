-- Two constructor tests of a drawn pair's component in a helper, the second inside
-- a nested tuple. A query that leaves the whole nested tuple open raises
-- "Expression of Fst is not a tuple: VAny", where the same query with its slots
-- open, (ANY, ANY), answers. The pair is a mixture: a plain one is drawn field by
-- field (data-structures/openNestedTupleThroughHelper). Docs-repo task
-- nested-tuple-left-open-through-helper-raises-fst-of-any.
expect-failure: broken
p((False, ANY))=(0.6, 0.0)
p((True, ANY))=(0.4, 0.0)

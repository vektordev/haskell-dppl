-- The refusal itself is right, but it names 'p_d0', the binder the parser
-- generates for the pattern, which is not in the source. Verified on dev at
-- compiler 20f459ab. Docs-repo task
-- refusal-names-parser-generated-pattern-binder.
expect-failure: refused "binding of 'p_d0'"

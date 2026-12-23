-- Verified at commit d2887d3f on dev: an `of` annotation that lists a Bool's
-- values as constructors, {True | False}, crashes the compiler with an `error`
-- from PartitionPlan, without a position. The spelling [True, False] compiles
-- (task of-annotation-shape-mismatch-crashes-the-compiler).
expect-failure: diagnostic "must be an explicit enumeration"

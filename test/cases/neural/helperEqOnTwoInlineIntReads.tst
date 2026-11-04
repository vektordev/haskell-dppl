p(True, (2, [0.5, 0.3, 0.2]), (2, [0.1, 0.6, 0.3]))=(0.29, 0.0)
p(False, (2, [0.5, 0.3, 0.2]), (2, [0.1, 0.6, 0.3]))=(0.71, 0.0)
-- The enumerated-leaf twin of helperOnTwoInlineAdtReads (task
-- helper-on-two-inline-neural-reads-no-probability): an equality of two
-- Int reads passed straight to a helper, measured by the plan traversal's
-- two-sided equality (Plan.coupleEq, enumerated leaves), split per value of
-- the left read. Same numbers as agreementBareEqualityInline:
-- p(True) = 0.5*0.1 + 0.3*0.6 + 0.2*0.3 = 0.29.

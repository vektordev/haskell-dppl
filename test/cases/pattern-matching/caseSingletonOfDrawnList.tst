-- A fixed-length pattern on a drawn list tests its tail and reads its head. The
-- set-witness engine merged the two witnesses, `h : ANY` and `ANY : []`, by
-- picking one whole, so the density was dropped (1.0 at dim 0). Task
-- test-of-drawn-list-tail-drops-head-density, fixed with
-- no-partial-functions-total-head-tail.
p(0.0)=(0.3989422804014327, 1.0, False)
p(2.0)=(0.05399096651318806, 1.0, False)

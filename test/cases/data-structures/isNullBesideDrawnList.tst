-- either-maybe/fromLeftAndFromRightOfDraw with `isNull`, the third function that
-- was taken for a constructor.
p((True, []))=(0.5, 0.0, False)
p((False, [True]))=(0.15, 0.0, False)
p((True, [True])) is impossible
p((ANY, [False]))=(0.35, 0.0, False)
p((True, ANY))=(0.5, 0.0, False)

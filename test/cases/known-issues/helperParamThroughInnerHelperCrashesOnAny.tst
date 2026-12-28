-- As helperParamThroughSecondHelperCrashesOnAny, with the fresh draw beside the
-- inner call. Correct: phi(0.5) at dim 2.
-- Docs task set-witness-density-at-wildcard-crashes.
expect-failure: broken
p(((ANY, 0.5), 0.3))=(0.35206533, 2.0)

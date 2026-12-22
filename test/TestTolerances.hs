-- | Single home for the numeric tolerances shared across the test suite.
-- probTolerance is the agreement tolerance of @nest-ir:testkit@
-- ("SPLL.TestKit.Answer"), re-exported here; it is also spliced into
-- generated Julia and Python assertion code, so the interpreter and backend
-- end2end checks provably agree.
module TestTolerances (
  probTolerance,
  reasonablyCloseTolerance,
  samplingTolerance,
  writeLogitsSlotTolerance,
  normalizationTolerance
) where

import SPLL.SanityCheck.Invariants (massTolerance)
import SPLL.TestKit.Answer (probTolerance)

-- | Absolute tolerance for exact-inference comparisons in Spec properties.
reasonablyCloseTolerance :: Double
reasonablyCloseTolerance = 1e-5

-- | Allowed deviation between a sampled PDF estimate and the exact PDF.
samplingTolerance :: Double
samplingTolerance = 0.1

-- | Allowed deviation for a single AutoNeural writeLogits slot value.
writeLogitsSlotTolerance :: Double
writeLogitsSlotTolerance = 0.15

-- | Allowed deviation from 1 of the summed probability of a discrete support: the
-- @sanity-check@ command's.
normalizationTolerance :: Double
normalizationTolerance = massTolerance

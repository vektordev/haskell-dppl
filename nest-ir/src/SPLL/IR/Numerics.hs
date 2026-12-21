-- | The normal CDF and its log, and 'OpSign' on a float, shared by the
-- interpreter ('IRInterpreter') and the optimizer's constant folding
-- ('SPLL.IROptimizer'), so a folded constant and an interpreted one are the
-- same number.
module SPLL.IR.Numerics
  ( normalCDF
  , signDouble
  , logNormalCDF
  , logNormalCDFAsymptoticBelow
  ) where

import Data.Number.Erf (erfc)
import Numeric (log1p)

-- | 'OpSign' on a float, as the interpreter defines it: @-1@, @0@ or @1@, so
-- both signed zeros give @0.0@ (Haskell's 'signum' keeps @-0.0@). 'Nothing'
-- at NaN, where the interpreter refuses. The constant folder declines to fold
-- there, leaving the operation for the evaluator (task
-- ir-optimizer-sign-fold-disagrees-with-interpreter-at-nan-and-negative-zero).
-- Whether these edges should follow IEEE instead is open in task
-- opsign-nan-negative-zero-and-int-results-differ-across-engines; either way
-- this one definition keeps folded and unfolded 'OpSign' together.
signDouble :: Double -> Maybe Double
signDouble x
  | x < 0 = Just (-1)
  | x == 0 = Just 0
  | x > 0 = Just 1
  | otherwise = Nothing

-- | @Phi(x) = erfc(-x / sqrt 2) / 2@: erfc rather than @1 + erf@, which
-- cancels in the lower tail (task cumulative-normal-upper-tail-cancellation;
-- see @Semiring.upperTailComplement@).
normalCDF :: Double -> Double
normalCDF x = erfc (-x / sqrt 2) / 2

-- | Below this point 'logNormalCDF' uses the asymptotic series rather than the
-- log of 'normalCDF'. @Phi(-30)@ is about 5e-198, still a normal double with
-- full relative precision, and the series' truncation error there is about
-- @10395 / 30^12@ (2e-14), so the two halves meet within rounding. The
-- runtimes (@pythonLib.log_cumulative_normal@, @juliaLib@'s
-- @log_cumulative_IRNormal@) use the same cutoff and series.
logNormalCDFAsymptoticBelow :: Double
logNormalCDFAsymptoticBelow = -30

-- | @log Phi(x)@, finite all the way down the lower tail (task
-- log-cumulative-normal-underflows-in-interpreter-deep-lower-tail). Taking the
-- log of 'normalCDF' underflows to @-Infinity@ once @Phi(x)@ falls below the
-- smallest double, near @x = -38@; below the cutoff this is
--
-- > log Phi(x) = -x^2/2 - log(-x) - log(2 pi)/2 + log(1 - 1/x^2 + 3/x^4 - 15/x^6 + 105/x^8 - 945/x^10)
--
-- the asymptotic expansion of Mills' ratio, as torch's @log_ndtr@ (the
-- batched runtime) answers it. At @-Infinity@ it is @-Infinity@, and a NaN
-- stays a NaN.
logNormalCDF :: Double -> Double
logNormalCDF x
  | x < logNormalCDFAsymptoticBelow =
      let r = 1 / (x * x)
          series = r * (-1 + r * (3 + r * (-15 + r * (105 + r * (-945)))))
      in (-0.5) * x * x - log (-x) - 0.5 * log (2 * pi) + log1p series
  | otherwise = log (normalCDF x)

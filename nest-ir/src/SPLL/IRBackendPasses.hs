-- | The IR passes between the handover ('SPLL.IRTypeCheck.checkIR') and the
-- backends, in their one order. The compiler ('SPLL.Prelude.compile') runs
-- them on what it hands over, and the IR suite's fixture sweep runs them on a
-- fixture's handover IR (design ir-self-contained-test-suite, S5), so the two
-- cannot disagree about which passes a backend's input went through.
module SPLL.IRBackendPasses
  ( backendPasses
  , scalarPasses
  , batchedPasses
  ) where

import qualified Data.Set as Set

import SPLL.IRTypeCheck (CheckedIR)
import SPLL.IROptimizer (OptimizerConfig, optimizeEnvWith)
import SPLL.IRSelectPass (selectPassEnv)
import SPLL.IRGatherPass (gatherPassEnv)
import SPLL.IRLeafTablePass (leafTablePassEnv)

-- | The passes for one backend family, given the optimizer's configuration,
-- whether the target is the batched backend, and the names of the program's
-- networks. Answers the IR after the select pass (the same IR when not
-- batched; the compiler's @-d@ dump shows it) and the IR the backend gets.
--
-- Batched mode (design pytorch-tensorizer) retags elementwise-eligible ifs to
-- selects before the optimizer, which would otherwise fold the conditionals
-- away. After the optimizer, batched only: a one-hot sum reading a logit
-- tensor at a contiguous key range becomes one guarded gather (task
-- batched-mask-variant-neural-read-nests-v-deep), and a neural leaf decode an
-- enumeration loop re-evaluates once per world becomes one table read (task
-- batched-enumeration-rereads-neural-leaf-per-world).
backendPasses :: OptimizerConfig -> Bool -> Set.Set String -> CheckedIR -> (CheckedIR, CheckedIR)
backendPasses conf batched networks handover = (selected, final)
  where
    selected = if batched then selectPassEnv handover else handover
    optimized = optimizeEnvWith conf networks selected
    final = if batched then leafTablePassEnv networks (gatherPassEnv optimized) else optimized

-- | The IR the scalar backends (Python, Julia) get.
scalarPasses :: OptimizerConfig -> Set.Set String -> CheckedIR -> CheckedIR
scalarPasses conf networks = snd . backendPasses conf False networks

-- | The IR the batched backend gets.
batchedPasses :: OptimizerConfig -> Set.Set String -> CheckedIR -> CheckedIR
batchedPasses conf networks = snd . backendPasses conf True networks

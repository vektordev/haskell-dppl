-- | The optimizer's cost on a chain of lets stays linear in the chain (docs-repo
-- principle compile-cost-is-correctness; task
-- ir-optimizer-let-chain-scope-walks-cubic). Measured as the bytes this
-- thread allocates, which neither machine load nor parallel tests move.
module TestOptimizerCost (optimizerCostTests) where

import Control.Exception (evaluate, finally)
import System.Mem (disableAllocationLimit, enableAllocationLimit, getAllocationCounter, setAllocationCounter)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, assertBool, (@?=))

import SPLL.IntermediateRepresentation
import SPLL.IR.Value
import SPLL.IROptimizer (defaultOptimizerConfig, postProcess)
import SPLL.IRUtil (irNodeCount)

optimizerCostTests :: TestTree
optimizerCostTests = testGroup "OptimizerCost"
  [ -- Each link's dim and flag are computed from the previous link's, as in the
    -- likelihood of a K-step draw chain. Folding them took one pass per link,
    -- each walking every let's whole scope; 400 links ran into the cap below.
    testCase "let chain of packed results" $ linear results
    -- Every pass counted each name's uses over its whole scope: 6.9x here.
  , testCase "let chain of numbers, each link read twice by the next" $ linear numbers
  , testCase "the dims and flags of a chain of packed results fold away" $ do
      let e = postProcess defaultOptimizerConfig (results 30)
      [ () | IRDestruct AcFst (IRDestruct AcSnd _) <- subterms e ] @?= []
      [ () | IRDestruct AcSnd (IRDestruct AcSnd _) <- subterms e ] @?= []
  ]
  where
    subterms e = e : concatMap subterms (getIRSubExprs e)
    linear chain = do
      small <- allocated (chain 100)
      large <- allocated (chain 400)
      let ratio = fromIntegral large / fromIntegral small :: Double
      assertBool ("optimizing a 4x longer chain allocated " ++ show ratio ++ "x the bytes ("
                  ++ show small ++ " -> " ++ show large ++ ")") (ratio < 6)
    allocated e = do
      _ <- evaluate (irNodeCount e)
      -- The cap ends a compile that went superlinear; a linear one stays under 200 MB.
      setAllocationCounter 1000000000
      enableAllocationLimit
      _ <- evaluate (irNodeCount (postProcess defaultOptimizerConfig e)) `finally` disableAllocationLimit
      left <- getAllocationCounter
      return (1000000000 - left)

-- | @let r1 = (p, (1, False)) in let r2 = (p' r1, (dim r1 + 1, flag r1)) in ..@
results :: Int -> IRExpr
results k = foldr (\i -> IRLetIn (name i) (link i)) (IRVar (name k)) [1 .. k]
  where
    name i = "r" ++ show i
    pack p d f = IRConstruct TgTuple [p, IRConstruct TgTuple [d, f]]
    link 1 = pack (IRVar "x") (IRConst (VInt 1)) (IRConst (VBool False))
    link i = let prev = IRVar (name (i - 1))
                 prob = IRDestruct AcFst prev
             in pack (IROp OpMult prob (IROp OpPlus prob (IRConst (VFloat 2))))
                     (IROp OpPlus (IRDestruct AcFst (IRDestruct AcSnd prev)) (IRConst (VInt 1)))
                     (IRDestruct AcSnd (IRDestruct AcSnd prev))

numbers :: Int -> IRExpr
numbers k = foldr (\i -> IRLetIn (name i) (link i)) (IRVar (name k)) [1 .. k]
  where
    name i = "a" ++ show i
    link i = let prev = IRVar (name (i - 1 :: Int)) in IROp OpMult prev (IRUnaryOp OpExp prev)

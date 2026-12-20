-- | The optimizer's constant folding answers what the interpreter answers on
-- the same operation left unfolded: the optimizer is never load-bearing
-- (docs-repo principle the-optimizer-is-never-load-bearing). Each case runs
-- one operation on constants through the interpreter twice, as written and
-- after 'simplify', and requires the two outcomes to be the same, bit for bit
-- on a float (so @-0.0@ and @0.0@ differ) and refusal for refusal.
module TestOptimizerFold (optimizerFoldTests) where

import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, assertBool)

import SPLL.IntermediateRepresentation
import SPLL.IR.Value
import SPLL.IR.Type (IRType(..))
import SPLL.IROptimizer (simplify, emptyOptEnv)
import SPLL.TestKit.IRFuzz (IRCase(..), BodyKind(..), InterpOutcome(..), interpretIRCase)

optimizerFoldTests :: TestTree
optimizerFoldTests = testGroup "OptimizerFold"
  [ -- Task ir-optimizer-sign-fold-disagrees-with-interpreter-at-nan-and-negative-zero:
    -- the fold used Haskell's 'signum', which keeps @-0.0@ and NaN, where the
    -- interpreter answers @0.0@ and refuses.
    testGroup "OpSign folds as the interpreter evaluates it"
      [ foldAgrees (show x) ITFloat (IRUnaryOp OpSign (IRConst (VFloat x)))
      | x <- [-0.0, 0 / 0, 0.0, 1.5, -1.5, 1 / 0, -1 / 0] ]
  , testGroup "OpSign on Int folds as the interpreter evaluates it"
      [ foldAgrees (show n) ITInt (IRUnaryOp OpSign (IRConst (VInt n))) | n <- [-3, 0, 4] ]
    -- The ticket's sweep of the other float folds at the same edges. OpMax's
    -- own cross-engine edges are task opmax-nan-and-signed-zero-differ-across-engines.
  , testGroup "other float folds at signed zeros and NaN"
      ([ foldAgrees (show op ++ " " ++ show x) ITFloat (IRUnaryOp op (IRConst (VFloat x)))
       | op <- [OpAbs, OpNeg, OpExp, OpLog], x <- edges ]
       ++ [ foldAgrees (binName op x y) rt (binary op x y)
          | (op, rt) <- binaryOps, x <- edges, y <- edges, not (zeroAbsorbs op x y) ])
    -- Pinned, not fixed: 'softForceLogic' turns @0 * x@ and @0 / x@ into the
    -- zero whatever @x@ is, where the interpreter answers NaN for a NaN @x@ and
    -- for @0 / 0@ (docs-repo task ir-optimizer-zero-absorption-ignores-nan).
    -- Each case asserts the disagreement still holds: once that task is fixed
    -- this group goes red, and its cases belong in the group above.
  , testGroup "known: zero absorption ignores NaN (ir-optimizer-zero-absorption-ignores-nan)"
      [ foldStillDisagrees (binName op x y) ITFloat (binary op x y)
      | (op, _) <- binaryOps, x <- edges, y <- edges, zeroAbsorbs op x y ]
  ]
  where
    edges = [-0.0, 0.0, 0 / 0, 1.5]
    binaryOps = [ (OpPlus, ITFloat), (OpSub, ITFloat), (OpMult, ITFloat), (OpDiv, ITFloat), (OpMax, ITFloat)
                , (OpEq, ITBool), (OpApprox, ITBool), (OpLessThan, ITBool), (OpGreaterThan, ITBool) ]
    binary op x y = IROp op (IRConst (VFloat x)) (IRConst (VFloat y))
    binName op x y = show op ++ " " ++ show x ++ " " ++ show y
    -- A zero factor or dividend meeting an operand that makes IEEE answer NaN.
    zeroAbsorbs OpMult x y = (x == 0 && isNaN y) || (y == 0 && isNaN x)
    zeroAbsorbs OpDiv x y = x == 0 && (isNaN y || y == 0)
    zeroAbsorbs _ _ _ = False

foldStillDisagrees :: String -> IRType -> IRExpr -> TestTree
foldStillDisagrees name rt body = testCase name $ do
  let folded = simplify emptyOptEnv body
  unfoldedOut <- interpretIRCase (closedCase rt body) []
  foldedOut <- interpretIRCase (closedCase rt folded) []
  assertBool ("folded and unfolded " ++ show body ++ " now agree (" ++ show unfoldedOut
              ++ "): move this case to the agreeing group")
    (not (sameOutcome unfoldedOut foldedOut))

foldAgrees :: String -> IRType -> IRExpr -> TestTree
foldAgrees name rt body = testCase name $ do
  let folded = simplify emptyOptEnv body
  unfoldedOut <- interpretIRCase (closedCase rt body) []
  foldedOut <- interpretIRCase (closedCase rt folded) []
  assertBool ("unfolded " ++ show body ++ " gives " ++ show unfoldedOut
              ++ "; folded to " ++ show folded ++ " it gives " ++ show foldedOut)
    (sameOutcome unfoldedOut foldedOut)

closedCase :: IRType -> IRExpr -> IRCase
closedCase rt body = IRCase NormalBody Nothing [] rt [] body [[]] [] [] ([], [])

sameOutcome :: InterpOutcome -> InterpOutcome -> Bool
sameOutcome (Interpreted a) (Interpreted b) = show a == show b
sameOutcome (InterpRaise a) (InterpRaise b) = a == b
sameOutcome (InterpRefusal a) (InterpRefusal b) = a == b
sameOutcome _ _ = False

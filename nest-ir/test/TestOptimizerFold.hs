-- | The optimizer's constant folding answers what the interpreter answers on
-- the same operation left unfolded: the optimizer is never load-bearing
-- (docs-repo principle the-optimizer-is-never-load-bearing). Each case runs
-- one operation on constants through the interpreter twice, as written and
-- after 'simplify', and requires the two outcomes to be the same, bit for bit
-- on a float (so @-0.0@ and @0.0@ differ) and refusal for refusal.
module TestOptimizerFold (optimizerFoldTests) where

import Control.Exception (evaluate)
import Data.Maybe (isJust)
import System.Timeout (timeout)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, assertBool, (@?=))

import SPLL.IntermediateRepresentation
import SPLL.IR.Value
import SPLL.IR.Type (IRType(..))
import SPLL.IROptimizer (simplify, emptyOptEnv, postProcess, OptimizerConfig(..), defaultOptimizerConfig)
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
    -- A zero factor or dividend meeting an operand that makes IEEE answer NaN
    -- was absorbed anyway (task ir-optimizer-zero-absorption-ignores-nan).
  , testGroup "other float folds at signed zeros, infinities and NaN"
      ([ foldAgrees (show op ++ " " ++ show x) ITFloat (IRUnaryOp op (IRConst (VFloat x)))
       | op <- [OpAbs, OpNeg, OpExp, OpLog], x <- edges ]
       ++ [ foldAgrees (binName op x y) rt (binary op x y)
          | (op, rt) <- binaryOps, x <- edges, y <- edges ])
    -- A NaN no fold embeds stays an operation, so a constant NaN operand of an
    -- outer rule is seldom an 'IRConst'.
  , testGroup "a zero does not absorb a closed operand that is NaN"
      [ foldAgrees (spelling name) ITFloat e
      | (name, nan) <- nanTerms
      , (spelling, e) <-
          [ (("0 * " ++), IROp OpMult zero nan), ((++ " * 0"), IROp OpMult nan zero), (("0 / " ++), IROp OpDiv zero nan)
          , (("mask * " ++), IROp OpMult (mask 1 0) nan), ((++ " * mask"), IROp OpMult nan (mask 1 0))
          , (("log mask + " ++), IROp OpPlus (mask 0 (-1 / 0)) nan) ] ]
    -- The rules exist to remove subtrees under a semiring zero; an operand
    -- known only at run time still goes, although it could be non-finite
    -- (task zero-factor-rule-not-ieee-for-nan owns that question).
  , testCase "a zero still absorbs an operand unknown until run time" $
      map (simplify emptyOptEnv)
        [IROp OpMult zero (IRVar "x"), IROp OpMult (IRVar "x") zero, IROp OpDiv zero (IRVar "x")]
        @?= [zero, zero, zero]
    -- Task nan-literal-in-handover-ir-hangs-the-optimizer: the fixed point
    -- compared passes by '==', which a body holding a NaN literal never
    -- satisfies. Absorption used to hide that where a zero met the literal.
  , testGroup "the optimizer terminates on a NaN literal"
      [ testCase (name ++ " at -O" ++ show lvl) $ do
          let optimized = postProcess defaultOptimizerConfig {optLevel = lvl} e
          done <- timeout 5000000 (evaluate (length (show optimized)))
          assertBool ("still running after 5 s on " ++ show e) (isJust done)
          unfoldedOut <- interpretIRCase (closedCase ITFloat e) []
          foldedOut <- interpretIRCase (closedCase ITFloat optimized) []
          assertBool (show unfoldedOut ++ " unoptimized, " ++ show foldedOut ++ " from " ++ show optimized)
            (sameOutcome unfoldedOut foldedOut)
      | lvl <- [0, 1, 2]
      , (name, e) <-
          [ ("0 * NaN", IROp OpMult zero nanLit)
          , ("a repeated subterm", IROp OpPlus (IRUnaryOp OpExp nanLit) (IRUnaryOp OpExp nanLit))
          , ("a let used twice", IRLetIn "x" (IRUnaryOp OpExp nanLit) (IROp OpMult (IRVar "x") (IRVar "x")))
          , ("a dead let", IRLetIn "x" nanLit (IRConst (VFloat 1)))
          , ("a branch on it", IRIf (IROp OpLessThan nanLit zero) nanLit (IROp OpMult nanLit zero))
          , ("a tensor of them", IRBuiltin (BReduce ROpAdd 0) [IRBuiltin (BTensor [EFixed 2]) [nanLit, nanLit]]) ] ]
  ]
  where
    edges = [-0.0, 0.0, 0 / 0, 1.5, 1 / 0, -1 / 0]
    zero = IRConst (VFloat 0)
    nanLit = IRConst (VFloat (0 / 0))
    inf = IRConst (VFloat (1 / 0))
    nanTerms = [ ("(0 / 0)", IROp OpDiv zero zero)
               , ("(inf - inf)", IROp OpSub inf inf)
               , ("log (-1)", IRUnaryOp OpLog (IRConst (VFloat (-1))))
               , ("(-(0 / 0) + 1)", IROp OpPlus (IRUnaryOp OpNeg (IROp OpDiv zero zero)) (IRConst (VFloat 1))) ]
    -- A semiring indicator whose condition no rule decides.
    mask one z = IRIf (IRDestruct AcFst (IRConst (VTuple (VBool False) VUnit))) (IRConst (VFloat one)) (IRConst (VFloat z))
    binaryOps = [ (OpPlus, ITFloat), (OpSub, ITFloat), (OpMult, ITFloat), (OpDiv, ITFloat), (OpMax, ITFloat)
                , (OpEq, ITBool), (OpApprox, ITBool), (OpLessThan, ITBool), (OpGreaterThan, ITBool) ]
    binary op x y = IROp op (IRConst (VFloat x)) (IRConst (VFloat y))
    binName op x y = show op ++ " " ++ show x ++ " " ++ show y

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

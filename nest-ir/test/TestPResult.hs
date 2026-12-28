module TestPResult (presultTests) where

-- The result layout ('SPLL.IR.PResult', task
-- presult-layout-ir-side-definition): that a packed result reads back field
-- by field under both layouts, that the value-level patterns read what the
-- IR-level projections read, and that 'stripBranchCount' moves a caller's
-- reads off a callee's result from one layout to the other.

import SPLL.IntermediateRepresentation
import SPLL.IRTypeCheck (checkIR, showIRTypeError)
import SPLL.IR.PResult
import SPLL.IR.Value
import SPLL.IR.Neural (noNeurals)
import IRInterpreter (generateDet)

import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, assertEqual, assertFailure, assertBool)

presultTests :: TestTree
presultTests = testGroup "PResult layout"
  [ testCase "each field reads back what was packed, in both layouts" $
      mapM_ readsBack [minBound .. maxBound]
  -- A field's projection can also read as another field's off a sub-term
  -- (the dim off @r@ is the prob off @snd r@), so the check is on the base.
  , testCase "projectedFrom inverts fieldOf, and does not confuse fields of one result" $
      sequence_
        [ do assertEqual (show (l, f)) (Just base) (projectedFrom l f (fieldOf l f base))
             assertBool (show (l, f, g)) (projectedFrom l g (fieldOf l f base) /= Just base)
        | l <- [minBound .. maxBound], f <- layoutFields l, g <- layoutFields l, g /= f ]
  , testCase "the uncounted layout has no branch-count field" $
      assertEqual "fieldPath" Nothing (fieldPath WithoutBranchCount FieldBranches)
  , testCase "literalFields reads a packed literal, and only at its width" $ do
      sequence_ [ assertEqual (show l) (Just [ (f, fieldExpr f) | f <- layoutFields l ])
                                       (literalFields l (packFields l fieldExpr))
                | l <- [minBound .. maxBound] ]
      assertEqual "narrower" Nothing (literalFields WithBranchCount (packFields WithoutBranchCount fieldExpr))
  , testCase "the value patterns read both layouts" $ do
      counted <- evalClosed (packFields WithBranchCount fieldExpr)
      uncounted <- evalClosed (packFields WithoutBranchCount fieldExpr)
      assertEqual "layouts" (Just WithBranchCount, Just WithoutBranchCount) (valueLayout counted, valueLayout uncounted)
      case counted of
        VProbDimBC p d bc -> assertEqual "counted" (0.25, 2, 3.0) (p, d, bc)
        v -> assertFailure ("VProbDimBC did not match " ++ show v)
      case uncounted of
        VProbDim p d -> assertEqual "uncounted" (0.25, 2) (p, d)
        v -> assertFailure ("VProbDim did not match " ++ show v)
      assertBool "uncounted has no branch count" (case uncounted of VProbDimBC {} -> False; _ -> True)
      assertEqual "flags" (Just True, Just True) (resultImpossible counted, resultImpossible uncounted)
  , testCase "a float dim matches neither pattern" $ do
      v <- evalClosed (packFields WithoutBranchCount (\f -> if f == FieldDim then IRConst (VFloat 2) else fieldExpr f))
      assertBool (show v) (case v of VProbDim {} -> False; _ -> True)
  , testCase "zeroImpossibleDim zeroes the dim where the flag holds, and only there" $ sequence_
      [ do v <- evalClosed (zeroImpossibleDim l False "l_t" (shape (packFields l (\f -> if f == FieldImpossible then flag else fieldExpr f))))
           assertEqual (show l ++ ", " ++ name ++ ", flag " ++ show imposs) (Just imposs, Just (if imposs then 0 else 2))
             (resultImpossible v, case v of { VProbDim _ d -> Just d; _ -> Nothing })
      | l <- [minBound .. maxBound]
      , imposs <- [True, False]
      , flag <- [IRConst (VBool imposs), IROp OpLessThan (IRConst (VFloat 0)) (IRConst (VFloat (if imposs then 1 else -1)))]
      , (name, shape) <-
          [ ("returned as built", id)
          , ("under a let", IRLetIn "x" (IRConst (VFloat 1)))
          , ("in both arms", \e -> IRIf (IROp OpLessThan (IRConst (VFloat 0)) (IRConst (VFloat 1))) e e)
          , ("returned by a call", \e -> IRApply (IRLambda "x" e) (IRConst (VFloat 1))) ] ]
  , testCase "zeroImpossibleDim leaves a constant 0 dim, a False flag and a closure alone" $ do
      let with d i = packFields WithBranchCount (\f -> case f of
            FieldDim -> d
            FieldImpossible -> i
            _ -> fieldExpr f)
          unchanged closure e = assertEqual (show e) e (zeroImpossibleDim WithBranchCount closure "l_t" e)
      unchanged False (with (IRConst (VInt 0)) (IRVar "i"))
      unchanged False (with (IRVar "d") (IRConst (VBool False)))
      unchanged True (IRApply (IRVar "f") (IRVar "x"))
  , testCase "stripBranchCount reads a callee's flag where the uncounted layout puts it" $ do
      let calleeEnv = envOf [ ("f", IRLambda "x" (packFields WithBranchCount fieldExpr))
                            , ("g", IRLambda "x" (IRLetIn "r" (IRApply (IRVar "f_prob") (IRVar "x"))
                                      (packFields WithBranchCount (\fld -> case fld of
                                         FieldBranches -> IROp OpPlus (fieldOf WithBranchCount FieldBranches (IRVar "r")) (IRConst (VFloat 1))
                                         _ -> fieldOf WithBranchCount fld (IRVar "r"))))) ]
          call = IRApply (IRVar "g_prob") (IRConst (VFloat 0))
      before <- evalIn calleeEnv call
      case before of
        VProbDimBC p d bc -> assertEqual "counted" (0.25, 2, 4.0) (p, d, bc)
        v -> assertFailure ("counted: " ++ show v)
      after <- evalIn (stripBranchCount calleeEnv) call
      assertEqual "layout" (Just WithoutBranchCount) (valueLayout after)
      case after of
        VProbDim p d -> assertEqual "uncounted" (0.25, 2) (p, d)
        v -> assertFailure ("uncounted: " ++ show v)
      assertEqual "flag" (Just True) (resultImpossible after)
  ]
  where
    base = IRVar "r"
    readsBack l = do
      let packed = packFields l fieldExpr
      sequence_ [ do got <- evalClosed (fieldOf l f packed)
                     want <- evalClosed (fieldExpr f)
                     assertEqual (show (l, f)) want got
                | f <- layoutFields l ]

-- | A distinct, well-typed value per field.
fieldExpr :: ResultField -> IRExpr
fieldExpr f = case f of
  FieldProb       -> IRConst (VFloat 0.25)
  FieldDim        -> IRConst (VInt 2)
  FieldBranches   -> IRConst (VFloat 3)
  FieldImpossible -> IRConst (VBool True)

evalClosed :: IRExpr -> IO IRValue
evalClosed = evalIn (IREnv [] [] [])

evalIn :: IREnv -> IRExpr -> IO IRValue
evalIn env e = case checkIR [] env of
  Left err -> assertFailure ("checker rejected the environment:\n" ++ showIRTypeError err) >> undefined
  Right checked -> either (\err -> assertFailure err >> undefined) return (generateDet noNeurals checked [] e)

-- | A one-function-per-group environment of probability-variant bodies
-- (bound as @name_prob@).
envOf :: [(String, IRExpr)] -> IREnv
envOf fns = IREnv [ group n e | (n, e) <- fns ] [] []
  where group n e = IRFunGroup { groupName = n, genFun = Nothing, probFun = Just (e, ""), integFun = Nothing
                               , writeLogitsFun = Nothing, normalFun = Nothing, groupDoc = ""
                               , refusedVariants = [], sampleDomain = Nothing, maskVariantOf = Nothing }

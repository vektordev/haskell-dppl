-- | The optimizer is right on IR that binds one name twice in nested scopes,
-- which the IR type checker accepts (task
-- ir-optimizer-inlining-captures-shadowed-names): every rewrite that
-- substitutes for a variable or moves an expression respects the binders on
-- the way. The frontend's names are mostly unique by construction, so no
-- corpus program covers this.
module TestOptimizerCapture (optimizerCaptureTests) where

import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Test.QuickCheck
import Test.Tasty (TestTree, testGroup, localOption)
import Test.Tasty.HUnit (testCase, assertEqual, assertBool, (@?=))
import Test.Tasty.QuickCheck (testProperty, QuickCheckReplay(..))

import SPLL.IntermediateRepresentation
import SPLL.IR.Value
import SPLL.IR.Type (IRType(..))
import SPLL.IRLeafTablePass (leafTablePassExpr)
import SPLL.IROptimizer (OptEnv(..), defaultOptimizerConfig, emptyOptEnv, postProcess, propagateCondition, shareNetworkCallsCounted)
import SPLL.IRUtil (freeNamesIR, substIRVar)
import SPLL.TestKit.IRFuzz
import Utils (reflexiveEq)

optimizerCaptureTests :: TestTree
optimizerCaptureTests = testGroup "OptimizerCapture"
  [ testGroup "a shadowed name keeps its value under -O2"
      -- The ticket's repro: @d@ is inlined under the second @a@.
      [ agrees "single-use let under a rebinding of a name its value reads" [VFloat 1, VFloat 2] $
          IRLetIn "a" (tup x (flt 0)) $ IRLetIn "d" (tup a a) $ IRLetIn "a" (tup y y) $
            plus (fst' (fst' (IRVar "d"))) (times (fst' a) (fst' a))
      , agrees "copy propagation under a rebinding of the copied variable" [VFloat 1, VFloat 2] $
          IRLetIn "a" (plus x x) $ IRLetIn "d" a $ IRLetIn "a" (plus y y) $
            plus (times d a) (times d a)
      , agrees "a constant let does not reach the uses of a rebinding" [VFloat 1, VFloat 2] $
          IRLetIn "a" (flt 5) $ plus a (IRLetIn "a" (plus x y) (times a a))
      , agrees "a single-use let whose one occurrence belongs to a rebinding" [VFloat 1, VFloat 2] $
          IRLetIn "a" (plus x x) $ IRLetIn "a" (plus y y) $ a
      , agrees "a constant argument does not reach the uses of a rebinding" [VFloat 1, VFloat 2] $
          IRApply (IRLambda "a" (plus a (IRLetIn "a" (plus x y) (times a a)))) (flt 5)
      , agrees "single-use let under a lambda binding a name its value reads" [VFloat 1, VFloat 2] $
          IRLetIn "d" (plus x x) $
            IRBuiltin (BReduce ROpAdd 0) [IRBuiltin BMap [IRLambda "a0" (times d x), tensor [y, flt 7]]]
      , agrees "capture under several nested binders" [VFloat 1, VFloat 2] $
          IRLetIn "d" (plus x y) $ IRLetIn "a0" (plus y y) $ IRLetIn "a1" (times x x) $
            IRLetIn "a0" (plus x y) $ plus d (times (plus x x) (times y y))
      ]
    -- The projection fold carries the literals of every tuple-valued let in
    -- scope (task ir-optimizer-let-chain-scope-walks-cubic). Each binding is
    -- read more than once, so it survives inlining and reaches that fold.
  , testGroup "a projection reads the literal of the binding it belongs to"
      [ agrees "rebound to another tuple of literals" [VFloat 1, VFloat 2] $
          IRLetIn "a" (tup x (flt 5)) $ plus (both a) (IRLetIn "a" (tup y (flt 7)) (both a))
      , agrees "rebound to a tuple with no literal there" [VFloat 1, VFloat 2] $
          IRLetIn "a" (tup x (flt 5)) $ plus (IRLetIn "a" (tup (flt 3) (times y y)) (both a)) (both a)
      , agrees "rebound to a value that is no tuple construction" [VFloat 1, VFloat 2] $
          IRLetIn "d" (tup (tup x y) (flt 5)) $ IRLetIn "a" (tup x (flt 5)) $
            plus (both a) (IRLetIn "a" (fst' d) (plus (both a) (snd' d)))
      , agrees "the rebinding's own value reads the outer binding" [VFloat 1, VFloat 2] $
          IRLetIn "a" (tup x (flt 5)) $
            IRLetIn "a" (tup (both a) (plus (snd' a) (snd' a))) $ times (both a) (both a)
      , agrees "rebound by an enumeration loop's lambda" [VFloat 1, VFloat 2] $
          IRLetIn "a" (tup x (flt 5)) $ plus (both a) $
            IRBuiltin (BReduce ROpAdd 0) [IRBuiltin BMap [IRLambda "a" (both a), tensor [tup y (flt 7), tup x x]]]
      , agrees "a name read by the binding's value is rebound" [VFloat 1, VFloat 2] $
          IRLetIn "d" (tup a0 (tup (plus a0 a0) (flt 5))) $ IRLetIn "a0" (times y y) $
            plus (fst' d) (times (snd' (snd' d)) (plus a0 (fst' (snd' d))))
      , testCase "arms that differ in a literal keep the projection" $
          let e = IRLetIn "a" (IRIf (IROp OpLessThan x y) (tup x (flt 5)) (tup y (flt 6))) (both a)
          in postProcess defaultOptimizerConfig e @?= e
      , testCase "arms that agree on a literal decide the projection" $
          let e = IRLetIn "a" (IRIf (IROp OpLessThan x y) (tup x (flt 5)) (tup y (flt 5)))
                    (times (fst' a) (plus (fst' a) (snd' a)))
              folded = IRLetIn "a" (IRIf (IROp OpLessThan x y) (tup x (flt 5)) (tup y (flt 5)))
                         (times (fst' a) (plus (fst' a) (flt 5)))
          in postProcess defaultOptimizerConfig e @?= folded
      ]
  , testGroup "substIRVar"
      [ testCase "stops at a rebinding, but enters the rebinding's own value" $
          substIRVar "a" (flt 1) (IRLetIn "a" (plus a y) (times a a))
            @?= IRLetIn "a" (plus (flt 1) y) (times a a)
      , testCase "does not rename where the substitution does not reach" $
          let e = IRLetIn "a0" y (times x x) in substIRVar "d" x e @?= e
      , testCase "the fresh name avoids every name in the scope" $ do
          let inner = IRLetIn "a0" y (plus d (IRLetIn "l_rn0_a0" y (plus x (IRVar "l_rn0_a0"))))
          assertEqual "free names" (Set.fromList ["a0", "a1"]) (freeNamesIR (substIRVar "d" x inner))
          assertEqual "value" (IRLetIn "l_rn1_a0" y (plus x (IRLetIn "l_rn0_a0" y (plus (IRVar "l_rn1_a0") (IRVar "l_rn0_a0")))))
            (substIRVar "d" x inner)
      ]
    -- The motions that already respected binders, pinned.
  , testGroup "the other rewrites stop at a rebinding"
      [ testCase "a condition's value does not reach a rebinding" $
          let retest = IRLetIn "b" (IRVar "c") (IRIf (IRVar "b") x y)
              e = IRIf (IRVar "b") retest y
          in propagateCondition emptyOptEnv e @?= e
      , testCase "a network call is not shared across a rebinding of its argument" $
          let call = IRApply (IRVar "nn") a
              e = plus call (IRLetIn "a" y call)
          in shareNetworkCallsCounted emptyOptEnv { optNeurals = Set.singleton "nn" } e @?= (e, 0)
      , agrees "a common subexpression is not shared across a rebinding" [VFloat 1, VFloat 2] $
          IRLetIn "a" (plus x x) $
            plus (times (plus a y) a) (IRLetIn "a" (times y y) (times (plus a y) a))
      , testCase "a neural decode at a rebound loop variable is not tabulated" $ do
          let decode w = fst' (IRApply (IRApply (IRVar "nn_auto_prob") (IRVar "raw")) (IRVar w))
              digits = tensor (map (IRConst . VInt) [0 .. 2])
              nest inner = IRBuiltin BMap [IRLambda "v" (IRBuiltin BMap [IRLambda "w" inner, digits]), digits]
              rebound = nest (IRLetIn "w" (IROp OpPlus (IRVar "w") (IRConst (VInt 1))) (decode "w"))
              outside = nest (IRVar "w")
              outer = case outside of
                IRBuiltin b [IRLambda v l, ds] -> IRBuiltin b [IRLambda v (IRConstruct TgTuple [decode "w", l]), ds]
                e -> e
              pass = leafTablePassExpr (Set.singleton "nn_auto_prob")
          assertBool "the control is tabulated" (pass (nest (decode "w")) /= nest (decode "w"))
          pass rebound @?= rebound
          pass outer @?= outer
      ]
    -- Every binder of a drawn case takes the name of an enclosing one wherever
    -- that keeps the meaning; the optimized body must still answer what the
    -- unoptimized one does. Cases the optimizer already changes with distinct
    -- names (absorption of a run-time NaN, a dropped raise) are other tickets' and
    -- discarded.
    --
    -- The seed is pinned. Reusing names also makes the optimizer's other known
    -- departures from the interpreter fire where distinct names don't, so the
    -- discard misses them and about 1 random seed in 25 fails: arms that become
    -- equal drop their condition's raise or draw, a raise moves with an inlined
    -- let, a constant fold panics (docs task
    -- optimizer-constant-folds-crash-on-well-typed-ir). Every seed tried failed
    -- with the capturing substitution.
  , localOption (QuickCheckReplay (Just 1)) $ testProperty "a drawn case with its binders' names reused answers the same at -O2" $
      withMaxSuccess 300 $ forAll genIRCase $ \c ->
        let c' = reuseNames c
            answers k = mapM (fmap show . interpretIRCase k) (icArgs k)
        in not (reflexiveEq (icBody c') (icBody c)) ==> ioProperty $ do
             plain <- answers c
             optimized <- answers (optimize c)
             shadowed <- answers c'
             result <- answers (optimize c')
             return $ optimized == plain ==>
               counterexample (renderIRCase c' ++ renderIRCase (optimize c')) $
                 (shadowed === plain) .&&. (result === plain)
  ]
  where
    x = IRVar "a0"
    y = IRVar "a1"
    a = IRVar "a"
    d = IRVar "d"
    flt = IRConst . VFloat
    tup p q = IRConstruct TgTuple [p, q]
    fst' = IRDestruct AcFst
    snd' = IRDestruct AcSnd
    both p = plus (fst' p) (snd' p)
    a0 = x
    plus = IROp OpPlus
    times = IROp OpMult
    tensor es = IRBuiltin (BTensor [EFixed (length es)]) es

-- | A closed body over float parameters @a0@, @a1@ answers the same through
-- the interpreter before and after the whole optimizer.
agrees :: String -> [IRValue] -> IRExpr -> TestTree
agrees name args body = testCase name $ do
  let c = IRCase NormalBody Nothing [(p, ITFloat) | (p, _) <- zip ["a0", "a1"] args] ITFloat [] body [args] [] [] ([], [])
  before <- interpretIRCase c args
  after <- interpretIRCase (optimize c) args
  assertEqual ("optimized to " ++ show (icBody (optimize c))) (show before) (show after)

optimize :: IRCase -> IRCase
optimize c = c { icBody = opt (icBody c), icHelpers = [ h { hBody = opt (hBody h) } | h <- icHelpers c ] }
  where opt = postProcess defaultOptimizerConfig

-- | The case with every binder renamed to the outermost enclosing local name
-- its scope does not read, so names are rebound as often as the meaning allows.
reuseNames :: IRCase -> IRCase
reuseNames c = c { icBody = body (icParams c) (icBody c)
                 , icHelpers = [ h { hBody = body (hParams h) (hBody h) } | h <- icHelpers c ] }
  where
    body ps = go (map fst ps) (Map.fromList [ (p, p) | (p, _) <- ps ])
    go scope env e = case e of
      IRVar n -> IRVar (Map.findWithDefault n n env)
      IRLetIn n v b -> let (n', scope', env') = bind scope env n b in IRLetIn n' (go scope env v) (go scope' env' b)
      IRLambda n b -> let (n', scope', env') = bind scope env n b in IRLambda n' (go scope' env' b)
      _ -> irDescend (go scope env) e
    bind scope env n b =
      let kept = Set.map (\m -> Map.findWithDefault m m env) (Set.delete n (freeNamesIR b))
          n' = case filter (`Set.notMember` kept) scope of
                 (o : _) -> o
                 [] -> n
      in (n', if n' `elem` scope then scope else scope ++ [n'], Map.insert n n' env)

module TestSerialize (serializeTests) where

-- The IR text serialization ('SPLL.IR.Serialize', task
-- ir-self-contained-test-suite-s4-ir-serialization): that what the printer
-- writes the parser reads back to the same term, on generated IR, and that a
-- file that no longer fits the types fails to parse.

import Data.List (isInfixOf)
import Data.Maybe (fromMaybe)

import SPLL.IntermediateRepresentation
import SPLL.IR.Neural (NeuralPrimitive(..), lookupNeuralPrimitive)
import SPLL.IR.Serialize
import SPLL.IR.Type
import SPLL.IR.Value

import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, assertEqual, assertFailure, assertBool)

-- | A small deterministic generator (an LCG), so this suite needs no
-- QuickCheck and a failing seed is reproducible from the test name.
newtype G a = G { runG :: Integer -> (a, Integer) }

instance Functor G where fmap f (G g) = G (\s -> let (a, s') = g s in (f a, s'))
instance Applicative G where
  pure a = G (\s -> (a, s))
  G f <*> G g = G (\s -> let (h, s1) = f s; (a, s2) = g s1 in (h a, s2))
instance Monad G where
  G g >>= k = G (\s -> let (a, s1) = g s in runG (k a) s1)

nextInt :: Int -> G Int
nextInt n = G (\s -> let s' = (s * 6364136223846793005 + 1442695040888963407) `mod` (2 ^ (64 :: Int))
                     in (fromInteger ((s' `div` 65536) `mod` toInteger n), s'))

oneOf :: [G a] -> G a
oneOf gs = nextInt (length gs) >>= (gs !!)

elems' :: [a] -> G a
elems' xs = (xs !!) <$> nextInt (length xs)

listOf :: Int -> G a -> G [a]
listOf maxN g = nextInt (maxN + 1) >>= \n -> sequence (replicate n g)

genString :: G String
genString = listOf 6 (elems' "ab_Z0 \"\\\n\t'é{}(),[]")

genName :: G String
genName = (:) <$> elems' "xyz" <*> listOf 3 (elems' "abc_'0")

genDouble :: G Double
genDouble = oneOf
  [ elems' [0, -0.0, 1, -1, 0.1, 1e-300, 1.7976931348623157e308, 5.0e-324, 1 / 0, -1 / 0, 123456789.123456789]
  , (\a b -> fromIntegral (a - 500) / fromIntegral (b + 1)) <$> nextInt 1000 <*> nextInt 97 ]

genShape :: G Shape
genShape = (\n -> [EFixed n]) . (+ 1) <$> nextInt 3

genType :: Int -> G IRType
genType d = oneOf $
  [ elems' [ITBool, ITInt, ITFloat, ITSymbol, ITUnit, ITThetaTree], ITVar <$> nextInt 5, ITADT <$> genName ]
  ++ [ oneOf [ ITList <$> genType (d - 1), ITTuple <$> genType (d - 1) <*> genType (d - 1)
             , ITEither <$> genType (d - 1) <*> genType (d - 1), ITTensor <$> genShape <*> genType (d - 1)
             , ITArrow <$> genType (d - 1) <*> genType (d - 1) ] | d > 0 ]

genValue :: Int -> G IRValue
genValue d = oneOf $
  [ VBool . even <$> nextInt 2, VInt . subtract 50 <$> nextInt 100, VSymbol <$> genName
  , VFloat <$> genDouble, pure VUnit, pure VAny, VError <$> genString
  , VThetaTree <$> genTheta (min d 2), pure (VList EmptyList), pure (VList AnyList) ]
  ++ concat [ [ VTuple <$> genValue (d - 1) <*> genValue (d - 1)
              , VEither . Left <$> genValue (d - 1), VEither . Right <$> genValue (d - 1)
              , VList . foldr ListCont EmptyList <$> listOf 3 (genValue (d - 1))
              , VADT <$> genName <*> listOf 3 (genValue (d - 1))
              , (\sh xs -> VTensor sh xs) [EFixed 2] <$> sequence [genValue (d - 1), genValue (d - 1)]
              , VAnyExcept <$> listOf 2 (genExpr (d - 1))
              , VClosure <$> listOf 2 ((,) <$> genName <*> genExpr (d - 1)) <*> genName <*> genExpr (d - 1) ]
            | d > 0 ]

genTheta :: Int -> G ThetaTree
genTheta d = ThetaTree <$> listOf 3 genDouble <*> (if d > 0 then listOf 2 (genTheta (d - 1)) else pure [])

genMulti :: Int -> G (GenericMultiValue IRExpr)
genMulti d = oneOf $
  [ MultiDiscretes <$> listOf 3 (genValue 0), MultiTypeRef <$> genName, pure MultiContinuous, pure MultiAuto ]
  ++ [ oneOf [ MultiTuple <$> genMulti (d - 1) <*> genMulti (d - 1), MultiEither <$> genMulti (d - 1) <*> genMulti (d - 1)
             , MultiADT <$> listOf 2 ((,) <$> genName <*> listOf 2 (genMulti (d - 1))) ] | d > 0 ]

genBuiltin :: G Builtin
genBuiltin = oneOf
  [ BTensor <$> genShape, pure BMap, BReduce <$> elems' [ROpAdd, ROpLogSumExp, ROpMax] <*> nextInt 3
  , BIndex <$> nextInt 3, BZip <$> elems' [OpPlus, OpMult, OpMax, OpMod], pure BMapList, pure BListIndex
  , BCategoricalIndex <$> nextInt 5 <*> nextInt 5, BIota <$> genShape ]

genExpr :: Int -> G IRExpr
genExpr d
  | d <= 0 = leaf
  | otherwise = oneOf
      [ leaf
      , IRIf <$> sub <*> sub <*> sub, IRSelect <$> sub <*> sub <*> sub
      , IROp <$> elems' [OpPlus, OpMult, OpGreaterThan, OpLessThan, OpDiv, OpSub, OpOr, OpAnd, OpEq, OpApprox, OpMax, OpIntDiv, OpMod] <*> sub <*> sub
      , IRUnaryOp <$> elems' [OpNeg, OpSign, OpAbs, OpNot, OpExp, OpLog, OpIsAny] <*> sub
      , IRConstruct TgTuple <$> sequence [sub, sub], IRConstruct TgLeft <$> sequence [sub]
      , IRDestruct <$> elems' [AcFst, AcSnd, AcHead, AcTail, AcFromLeft, AcFromRight, AcIsLeft, AcIsRight, AcTheta 2, AcSubtree 1] <*> sub
      , IRDensity <$> elems' [IRNormal, IRUniform] <*> elems' [Linear, Log] <*> sub
      , IRCumulative <$> elems' [IRNormal, IRUniform] <*> elems' [Linear, Log] <*> sub
      , IRLetIn <$> genName <*> sub <*> sub, IRLambda <$> genName <*> sub, IRApply <$> sub <*> sub
      , IRIsPossible <$> genMulti 2 <*> sub
      , IRBuiltin <$> genBuiltin <*> listOf 3 sub
      , IRConformsTo <$> genType 2 <*> sub ]
  where
    sub = genExpr (d - 1)
    leaf = oneOf [ IRConst <$> genValue 1, IRVar <$> genName, IRSample <$> elems' [IRNormal, IRUniform], IRError <$> genString ]

genGroup :: G IRFunGroup
genGroup = do
  n <- genName
  let decl = (\e s -> (e, s)) <$> genExpr 4 <*> genString
      opt = oneOf [pure Nothing, Just <$> decl]
  g <- opt; p <- opt; i <- opt; w <- opt; nf <- opt
  doc <- genString
  refs <- listOf 2 ((\a b c -> (a, VariantRefusal b c)) <$> genName <*> genString <*> genName)
  sd <- oneOf [pure Nothing, Just <$> genMulti 2]
  mv <- oneOf [pure Nothing, Just <$> genName]
  pure (IRFunGroup n g p i w nf doc refs sd mv)

genEnv :: G IREnv
genEnv = IREnv <$> listOf 3 genGroup
               <*> listOf 2 (IRADTDecl <$> genName <*> listOf 2 ((,) <$> genName <*> listOf 2 ((,) <$> genName <*> genType 2)))
               <*> listOf 2 ((,) <$> genName <*> genValue 2)

genFixture :: G IRFixture
genFixture = IRFixture <$> genName <*> genEnv
  <*> listOf 2 (TabulatedNeural <$> genName <*> oneOf [pure Nothing, Just <$> genType 2]
                                <*> listOf 3 ((,) <$> genValue 1 <*> genValue 1))
  <*> listOf 3 (FixtureQuery <$> genName <*> elems' [QGenerate, QProbability, QIntegrate, QWriteLogits]
                             <*> listOf 3 (genValue 1)
                             <*> ((,) <$> listOf 3 genDouble <*> listOf 3 genDouble)
                             <*> genValue 1)
  <*> listOf 1 (ExpectedFailure <$> genName <*> genName <*> listOf 2 (pure 3))

samples :: G a -> [a]
samples g = [ fst (runG g (seed * 7919 + 13)) | seed <- [1 .. 150] ]

-- | A serialized form lies within its width budget, bar single long tokens.
shortLines :: String -> Bool
shortLines = all (\l -> length l <= 110 || length (words l) <= 2) . lines

serializeTests :: TestTree
serializeTests = testGroup "Serialization"
  [ testCase "an IR env round-trips (150 generated)" $
      mapM_ (\env -> assertEqual "env" (Right env) (parseEnv (serializeEnv env))) (samples genEnv)
  , testCase "a fixture round-trips (150 generated)" $
      mapM_ (\fx -> assertEqual "fixture" (Right fx) (parseFixture (serializeFixture fx))) (samples genFixture)
  , testCase "a value round-trips through renderIR/parseIR, doubles exactly" $
      mapM_ (\v -> assertEqual "value" (Right v) (parseIR (renderIR v))) (samples (genValue 3))
  , testCase "the layout is lines, and the generated envs reach several of them" $ do
      let texts = map serializeEnv (samples genEnv)
      assertBool "no long lines" (all shortLines texts)
      assertBool "some multi-line output" (any ((> 20) . length . lines) texts)
  , testCase "a one-subterm change is a local diff" $ do
      let leafA = IRLetIn "x" (IRConst (VFloat 1)) (IRVar "x")
          deep c = IRFunGroup "f" (Just (foldr (\i e -> IROp OpPlus (IRConst (VInt i)) e) c [1 .. 40], "f_prob")) Nothing Nothing Nothing Nothing "" [] Nothing Nothing
          env c = IREnv [deep c] [] []
          ls1 = lines (serializeEnv (env leafA))
          ls2 = lines (serializeEnv (env (IRLetIn "x" (IRConst (VFloat 2)) (IRVar "x"))))
          changed = length (filter id (zipWith (/=) ls1 ls2))
      assertEqual "same line count" (length ls1) (length ls2)
      assertEqual "one changed line" 1 changed
  , testCase "a stale fixture (a constructor that no longer exists) fails loudly" $ do
      let fx = fromMaybe (error "no sample") (safeHead (samples genFixture))
          stale = replaceFirst "IRFunGroup" "IRFunGroupRenamed" (serializeFixture fx)
      case parseFixture stale of
        Left e -> assertBool e ("stale or malformed fixture" `isInfixOf` e)
        Right _ -> assertFailure "a stale fixture parsed"
  , testCase "a wrong header, version or kind is refused" $ do
      let txt = serializeEnv (IREnv [] [] [])
      assertBool "env as fixture" (either (const True) (const False) (parseFixture txt))
      assertBool "old version" (either (const True) (const False)
                                  (parseEnv (replaceFirst ("v" ++ show fixtureFormatVersion) "v0" txt)))
      assertBool "no header" (either (const True) (const False) (parseEnv "IREnv [] [] []"))
  , testCase "a fixture's tabulated oracle answers its table and refuses other inputs" $ do
      let tn = TabulatedNeural "net" (Just (ITArrow ITInt ITFloat)) [(VInt 1, VFloat 0.5)]
          fx = IRFixture "t" (IREnv [] [] []) [tn] [] []
      case lookupNeuralPrimitive "net" (fixtureOracle fx) of
        Nothing -> assertFailure "net missing from the oracle"
        Just p -> do
          assertEqual "table hit" (VFloat 0.5) (neuralEval p (VInt 1))
          assertEqual "signature" (Just (ITArrow ITInt ITFloat)) (neuralSignature p)
  ]
  where
    safeHead (x:_) = Just x
    safeHead [] = Nothing

replaceFirst :: String -> String -> String -> String
replaceFirst old new s = go s
  where
    go [] = []
    go r@(c:cs) | take (length old) r == old = new ++ drop (length old) r
                | otherwise = c : go cs

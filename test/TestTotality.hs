-- | No operation the surface language offers can fail at run time (principle
-- partial-operations-and-failure-mass; docs/language-frontend.md, "No partial
-- operations").
module TestTotality (totalityTests) where

import Control.Exception (evaluate)
import Data.List (intercalate, isInfixOf, sort)
import Control.Monad (forM_)
import Control.Monad.Random (evalRand)
import System.Random (mkStdGen)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (assertBool, assertEqual, assertFailure, testCase)
import Text.Megaparsec (errorBundlePretty)

import PredefinedFunctions (FDecl(..), FPair(..), globalFEnv)
import SPLL.CompilerConfig (defaultCompilerConfig)
import SPLL.TrySync (trySync)
import SPLL.IntermediateRepresentation (IRValue)
import SPLL.Lang.Lang (constructVList)
import SPLL.Lang.Types (ADTDecl(..), GenericValue(..), Program(..), ThetaTree(..))
import SPLL.Parser (tryParseProgram)
import SPLL.Prelude (compile, runGenC, runWriteLogitsC)
import SPLL.Typing.RType (RType(..), Scheme(..))
import StandardLibrary (StandardFunction(..), standardLibrary)

totalityTests :: TestTree
totalityTests = testGroup "Totality"
  [ predefinedFunctionTests, refusedSpellingTests, samplerTests, writeLogitsTests ]

-- | The types whose functions are tried: one with several constructors, one with one.
declarations :: String
declarations = "data Object = Nil | Obj size :: Int, px :: Float\ndata Vec = Vec vx :: Float, vo :: Object\n"

-- | Every predefined function that source can name, applied to every combination of a few
-- values of its parameter types. A new entry of 'globalFEnv' is tried without being
-- listed; one that is partial has to be reserved, and joins the list below.
predefinedFunctionTests :: TestTree
predefinedFunctionTests = testGroup "predefined functions"
  [ testCase "the partial ones have no spelling" $ do
      fs <- predefined
      assertEqual "names source cannot write"
        (sort ["fromLeftPartial", "fromRightPartial", "headPartial", "tailPartial", "size!", "px!"])
        (sort [ n | (n, calls) <- fs, not (nameable calls) ])
  , testCase "the others answer at every argument" $ do
      fs <- predefined
      sequence_ [ answersOf (declarations ++ "main = [" ++ intercalate ", " calls ++ "]") [] | (_, calls) <- fs, nameable calls ]
  , testCase "the functions of the generated code have no spelling" $
      forM_ (map functionName standardLibrary) $ \n -> do
        p <- parsed ("main = " ++ n)
        case compile defaultCompilerConfig p of
          Left err -> assertBool err ("used without declaration" `isInfixOf` err)
          Right _ -> assertFailure (n ++ " is reachable from source")
  ]
  where
    -- Each function, with its calls at every combination of arguments.
    predefined = do
      decls <- adts <$> parsed (declarations ++ "main = 1")
      return [ (n, [ unwords (n : args) | args <- mapM (valuesOf decls) (parameters ty) ])
             | (n, FPair FDecl{contract = Forall _ _ ty} _) <- globalFEnv decls ]
    nameable calls = either (const False) (const True) (tryParseProgram "<test>" (declarations ++ "main = " ++ concat (take 1 calls)))
    parameters ty = case ty of { TArrow a b -> a : parameters b; _ -> [] }

-- | A few values of a type, as atoms of the source language. A type variable is a Float.
valuesOf :: [ADTDecl] -> RType -> [String]
valuesOf decls ty = case ty of
  TInt -> ["0", "(-3)"]
  TBool -> ["True", "False"]
  TUnit -> ["()"]
  TArrow _ b -> [ "(\\p -> " ++ v ++ ")" | v <- take 1 (valuesOf decls b) ]
  Tuple a b -> [ "(" ++ x ++ ", " ++ y ++ ")" | x <- valuesOf decls a, y <- take 2 (valuesOf decls b) ]
  ListOf a -> "[]" : [ "[" ++ x ++ "]" | x <- valuesOf decls a ]
  TEither a b -> [ "(left " ++ x ++ ")" | x <- valuesOf decls a ] ++ [ "(right " ++ y ++ ")" | y <- valuesOf decls b ]
  TADT n -> [ "(" ++ unwords (c : fs) ++ ")" | d <- decls, dataName d == n, (c, fields) <- constructors d
                                            , fs <- mapM (take 2 . valuesOf decls . snd) fields ]
  _ -> ["0.0", "(-1.5)", "(1.0 / 0.0)", "(log (-1.0))"]

-- | The spellings of a partial operation, and what is said of each.
refusedSpellingTests :: TestTree
refusedSpellingTests = testGroup "refused spellings"
  [ testCase label $ case tryParseProgram "<test>" src of
      Left err -> assertBool (errorBundlePretty err) (needle `isInfixOf` errorBundlePretty err)
      Right p -> case compile defaultCompilerConfig p of
        Left err -> assertBool err (needle `isInfixOf` err)
        Right _ -> assertFailure "accepted"
  | (label, src, needle) <-
      [ ("error", "main = if Uniform < 0.5 then error \"none\" else 1", "a program cannot fail at run time")
      , ("error, as an argument", "f x = x\nmain = f (error \"none\")", "`Nothing` where there is no answer")
      , ("a negative theta index", "main ths = theta ths @ -1", "numbered from 0, so there is none @ -1")
      , ("a negative subtree index", "main ths = theta (subtree ths @ -2) @ 0", "numbered from 0, so there is none @ -2")
      , ("equality of functions", "f x = x + 1.0\nmain = f == f", "No instance for (Eq (Float) -> (Float))")
      , ("equality of functions in a pair", "main = (1, \\x -> x + 1.0) == (1, \\x -> x + 1.0)", "No instance for (Eq ")
      , ("equality of functions through a helper", "same a b = a == b\nf x = x + 1.0\nmain = same f f", "No instance for (Eq ")
      , ("equality of functions through a helper on lists", "same a b = [a] == [b]\nf x = x + 1.0\nmain = same f f", "No instance for (Eq ")
      , ("equality of functions in a field", "data F = F fn :: (Float -> Float)\nmain = F (\\x -> x) == F (\\x -> x)", "No instance for (Eq F)")
      , ("equality of theta trees", "main ths = ths == (subtree ths @ 0)", "No instance for (Eq ThetaTree)")
      , ("a data type without values", "data V =\nmain = 1", "expecting")
      , ("a network without an answer", "neural r :: (Symbol -> Int) of []\nmain s = r s", "without a value")
      , ("a network without an answer in one field", "neural r :: (Symbol -> (Bool, Int)) of (_, [])\nmain s = r s", "without a value")
      , ("a network of a type that has no finite value", "data T = N lf::T, rt::Float depth 3\nneural net :: (Symbol -> T)\nmain s = net s", "without a value")
      , ("a network of a type that has no finite value, spelled out", "data T = N lf::T, rt::Float depth 3\nneural net :: (Symbol -> T) of _\nmain s = net s", "without a value")
      , ("a depth of 0", "data T = N lf::T depth 0\nneural r :: (Symbol -> T)\nmain s = r s", "at least 1, not 0")
      , ("a depth of 0, beside a constructor that doesn't recurse", "data T = E | N lf::T depth 0\nneural r :: (Symbol -> T)\nmain s = r s", "at least 1, not 0")
      , ("a depth of 0 in a clause", "data T = E | N lf::T\nneural r :: (Symbol -> T) of 0x.{E | N x}\nmain s = r s", "at least 1, not 0")
      , ("a negative depth", "data T = E | N lf::T depth -1\nneural r :: (Symbol -> T)\nmain s = r s", "at least 1, not -1")
      , ("a value listed twice", "neural r :: (Symbol -> Int) of [1, 1, 2]\nmain s = r s", "lists 1 twice")
      , ("a constructor listed twice", "data C = A | B\nneural r :: (Symbol -> C) of {A | B | A}\nmain s = r s", "lists A twice")
      , ("a layout without a slot", "neural writeLogits :: Int of []\nmain = 1", "without a value")
      -- The example of task no-partial-functions: its vector was the law given success.
      , ("a scene rebuilt by a field that may be missing"
        , "data Color = Red | Green\ndata Object = Nil | Obj color::Color, px::Float\ndata Scene = Scene ob1::Object, ob2::Object\n\
          \neural readScene :: (Symbol -> Scene)\nmain sym = draw sc = readScene sym in Scene (Obj Red (px (ob1 sc))) (ob2 sc)"
        , "Couldn't match type 'Float' with 'Either () Float'")
      -- The old partial spellings meet a type error, which says what to write instead.
      , ("a partial head", "f xs = if isNull xs then 0.0 else head xs + 1.0\nmain = f [Normal]", "case e of { Just x -> ...; Nothing -> ... }")
      , ("a partial accessor", "data O = Nil | Obj px::Float\nf o = if isObj o then px o else 0.0\nmain = f (Obj Normal)", "fromMaybe d e")
      , ("fromJust", "main = fromJust (head [1])", "there is no 'fromJust'")
      ] ]

-- | A network's sampler answers whatever the network says: weights that are all 0 pick the
-- last value or constructor.
samplerTests :: TestTree
samplerTests = testGroup "samplers of a network"
  [ testCase label $ do
      p <- parsed (src ++ "\nmain s = r s")
      drawn <- draws p [VTuple (VInt 2) (weights [0, 0, 0])]
      assertEqual "draws" (replicate 20 lastOne) drawn
  | (label, src, lastOne) <-
      [ ("constructors", "data C = A | B | C\nneural r :: (Symbol -> C)", VADT "C" [])
      , ("numbers", "neural r :: (Symbol -> Int) of [4, 5, 6]", VInt 6) ] ]
  where weights = constructVList . map VFloat

-- | The one read that can still fail, past the end of a theta tree that is an argument, is no
-- outcome of the program: the vector fails with it, and is not the law given success.
writeLogitsTests :: TestTree
writeLogitsTests = testCase "writeLogits fails on a theta tree that is too small" $ do
  p <- parsed "main ths = if Uniform < 0.5 then theta ths @ 1 > 0.0 else True"
  env <- either assertFailure return (compile defaultCompilerConfig p)
  let vector thetas = do
        r <- trySync (evaluate (either (error . show) id (fmap (\v -> length (show v) `seq` v) (runWriteLogitsC p env "main" [VThetaTree (ThetaTree thetas [])]))))
        return (either (Left . show) Right r)
  vector [0.5, -1.0] >>= assertEqual "a tree that fits" (Right (constructVList [VFloat 0.5, VFloat 0.5]))
  vector [0.5] >>= either (\e -> assertBool e ("the theta tree is too small" `isInfixOf` e)) (assertFailure . show)

parsed :: String -> IO Program
parsed src = either (assertFailure . errorBundlePretty) return (tryParseProgram "<test>" src)

draws :: Program -> [IRValue] -> IO [IRValue]
draws p args = do
  env <- either assertFailure return (compile defaultCompilerConfig p)
  mapM (\seed -> evaluate (evalRand (runGenC p env args) (mkStdGen seed))) [1 .. 20]

answersOf :: String -> [IRValue] -> IO ()
answersOf src args = do
  p <- parsed src
  r <- trySync (draws p args >>= \vs -> length (show vs) `seq` return vs)
  case r of
    Left e -> assertFailure (src ++ "\n" ++ show e)
    Right vs -> assertEqual src [] [ m | VError m <- vs ]

-- | Patterns and the @case@ expression ("SPLL.Pattern", 'SPLL.Parser.pCase';
-- task no-partial-functions-case-expression): what a @case@ turns into, which
-- arm answers, and what is refused. The probabilities are pinned by the corpus
-- programs of @test/cases/pattern-matching/@.
module TestPattern (patternTests) where

import Control.Monad (forM_)
import Control.Monad.Random (evalRand, mkStdGen)
import Data.List (find, intercalate, isInfixOf)
import Test.QuickCheck
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (assertBool, assertEqual, assertFailure, testCase)
import Test.Tasty.QuickCheck (testProperty)
import Control.Monad.State (runStateT)
import Text.Megaparsec (eof, errorBundlePretty, runParser)

import SPLL.CompilerConfig (CompilerConfig(..), defaultCompilerConfig)
import SPLL.IRTypeCheck (checkedEnv)
import SPLL.Lang.Types
import SPLL.Parser (pValue, tryParseProgram)
import SPLL.Prelude (compile, runGen)
import SPLL.Typing.RInfer (addRTypeInfo)
import SPLL.Validator (validateProgram)
import TestSupport (partialReads)

patternTests :: TestTree
patternTests = testGroup "Patterns"
  [ testGroup "a case is its guarded spelling" (map sameProgram guardedSpellings)
  , testGroup "a case compiles to its guarded spelling's IR" (map sameIR guardedSpellings)
  , testProperty "the first matching arm answers, and only an exhaustive case without dead arms parses"
      (withMaxSuccess 300 firstMatchingArm)
  , testGroup "refused by the parser" (map (refusedBy parsing) parseRefusals)
  , testGroup "refused by type inference" (map (refusedBy typing) typeRefusals)
  , testGroup "accepted" (map accepted acceptedPrograms)
  , testCase "a query value may be written with Nothing and Just" $
      forM_ [ ("Nothing", "Left ()"), ("Just 1.0", "Right 1.0"), ("Just ANY", "Right ANY")
            , ("Just Just Nothing", "Right Right Left ()"), ("(Nothing, [Just 2])", "(Left (), [Right 2])")
            , ("Just (Obj 1 0.5)", "Right Obj 1 0.5"), ("Just (-1)", "Right -1"), ("Just (Just 1)", "Right Right 1")
            , ("Right (Right 1)", "Right Right 1"), ("Left (Just (1, 2))", "Left Right (1, 2)")
            , ("Just ((1, 2))", "Right (1, 2)"), ("Just (())", "Right ()"), ("Node (Just (Left (-1))) Leaf", "Node (Right Left -1) Leaf") ] $ \(m, e) -> do
        a <- queryValue m
        b <- queryValue e
        assertEqual m b a
  , testCase "fromMaybe given fewer arguments draws its default once per application" $ do
      p <- parsed "f g = (g Nothing, g Nothing)\nmain = f (fromMaybe Uniform)"
      q <- parsed "f d = (fromMaybe d Nothing, fromMaybe d Nothing)\nmain = f Uniform"
      forM_ [p, q] $ \prog -> case runGen defaultCompilerConfig { noProbability = True, noIntegrate = True } prog [] of
        Left err -> assertFailure err
        Right gen -> case evalRand gen (mkStdGen 1) of
          VTuple a b -> assertEqual "one draw" a b
          v -> assertFailure ("not a pair: " ++ show v)
  , testCase "a case with many arms of several tests compiles to a program linear in them" $ do
      let arms n = [ "(" ++ intercalate ", " (nest [ if i `elem` [2 * k, 2 * k + 1] then "True" else "_" | i <- [0 .. 2 * n - 1] ]) ++ ") -> " ++ show k
                   | k <- [0 .. n - 1 :: Int] ]
          nest (a : b : c : r) = [a, "(" ++ intercalate ", " (nest (b : c : r)) ++ ")"]
          nest ps = ps
          size n = do
            p <- parsed ("f x = case x of { " ++ intercalate "; " (arms n) ++ "; _ -> 99 }\nmain = 0")
            return (maybe 0 nodes (lookup "f" (functions p)))
          nodes (Expr _ e) = 1 + sum (fmap nodes e) :: Int
      small <- size 5
      large <- size 10
      -- A read of the i-th component is i nodes, so twice the arms is four
      -- times the size; splitting on every test would square it (2^n).
      assertBool ("5 arms: " ++ show small ++ " nodes, 10 arms: " ++ show large) (large < 5 * small)
  ]

parsing, typing :: String -> Either String ()
parsing src = either (Left . errorBundlePretty) (const (Right ())) (tryParseProgram "prog.spll" src)
typing src = do
  p <- either (Left . errorBundlePretty) Right (tryParseProgram "prog.spll" src)
  either (Left . show) (const (Right ())) (addRTypeInfo p)

queryValue :: String -> IO Value
queryValue src = either (assertFailure . errorBundlePretty) (return . fst) (runParser (runStateT (pValue <* eof) 0) "value" src)

parsed :: String -> IO Program
parsed src = either (assertFailure . errorBundlePretty) return (tryParseProgram "prog.spll" src)

-- | A program with a @case@, and the same program written with the constructor
-- tests and field reads. A @head@ or @tail@ in the second is the partial read
-- ('partialReads').
guardedSpellings :: [(String, String, String)]
guardedSpellings =
  [ ( "list recursion"
    , "len xs = case xs of { [] -> 0; h : t -> 1 + len t }\nmain = len [1.0, 2.0]"
    , "len xs = if isNull xs then 0 else 1 + len (tail xs)\nmain = len [1.0, 2.0]" )
  , ( "list recursion, the cons arm first"
    , "total xs = case xs of { h : t -> h + total t; [] -> 0.0 }\nmain = total [1.0, 2.0]"
    , "total xs = if isNull xs then 0.0 else head xs + total (tail xs)\nmain = total [1.0, 2.0]" )
  , ( "one constructor rebuilt, the rest handed through"
    , objects ++ "main s = draw a = see s in case a of { Obj _ x -> Obj Red x; other -> other }"
    , objects ++ "main s = draw a = see s in if isObj a then Obj Red (px a) else a" )
  , ( "three constructors"
    , "data C = R | G | B\nneural c :: (Symbol -> C)\nmain s = draw x = c s in case x of { G -> 1; R -> 2; B -> 3 }"
    , "data C = R | G | B\nneural c :: (Symbol -> C)\nmain s = draw x = c s in if isG x then 1 else (if isR x then 2 else 3)" )
  , ( "a nested pattern whose tests split the arms"
    , objects ++ "main s = draw a = see s in case a of { Obj Red x -> 1; Obj Blue x -> 2; Nil -> 3 }"
    , objects ++ "main s = draw a = see s in if isObj a then (if isRed (color a) then 1 else 2) else 3" )
  , ( "a nested pattern before an arm indifferent to it"
    , objects ++ "main s = draw a = see s in case a of { Obj Red x -> 1; _ -> 2 }"
    , objects ++ "main s = draw a = see s in if (if isObj a then isRed (color a) else False) then 1 else 2" )
  , ( "a Bool"
    , "f b = case b of { True -> 1; False -> 2 }\nmain = f (Uniform < 0.5)"
    , "f b = if b then 1 else 2\nmain = f (Uniform < 0.5)" )
  , ( "a case in an arm, reusing a name"
    , "f xs = case xs of { h : t -> (case t of { h : _ -> h; [] -> h }); [] -> 0.0 }\nmain = f [1.0]"
    , "f xs = if isNull xs then 0.0 else (if isNull (tail xs) then head xs else head (tail xs))\nmain = f [1.0]" )
  , ( "a define over a pattern's name is bound like one over a parameter"
    , "f p = case p of { (a, b) -> define s = a + b in if s > 1.0 then s else 0.0 }\nmain = f (1.0, 2.0)"
    , "f p = draw s = fst p + snd p in if s > 1.0 then s else 0.0\nmain = f (1.0, 2.0)" )
  , ( "a tuple of local variables"
    , objects ++ "main s = draw a = see s in draw b = Uniform < 0.5 in case (a, b) of { (Obj _ x, True) -> x; _ -> 5.0 }"
    , objects ++ "main s = draw a = see s in draw b = Uniform < 0.5 in if (if isObj a then b else False) then px a else 5.0" )
  , ( "a nested tuple, handed through whole"
    , "f a b c = case (a, (b, c)) of { (True, (x, _)) -> (a, (x, 1)); other -> other }\nmain = f True 2 3"
    , "f a b c = if a then (a, (b, 1)) else (a, (b, c))\nmain = f True 2 3" )
  ]
  ++ maybeSpellings
  where objects = "data Color = Red | Blue\ndata Object = Nil | Obj color::Color, px::Float\nneural see :: (Symbol -> Object)\n"

-- | The @Maybe@ sugar (task no-partial-functions-maybe-helpers) and the
-- @Either@ spelling it abbreviates.
maybeSpellings :: [(String, String, String)]
maybeSpellings =
  [ ( "Nothing and Just as expressions"
    , "f b = if b then Just 1.0 else Nothing\nmain = f True"
    , "f b = if b then right 1.0 else left ()\nmain = f True" )
  , ( "Nothing and Just patterns"
    , "f m = case m of { Nothing -> 0.0; Just x -> x }\nmain = f (Just 1.0)"
    , "f m = case m of { Left () -> 0.0; Right x -> x }\nmain = f (right 1.0)" )
  , ( "a written-out Maybe scrutinee"
    , "main = (case Just Uniform of { Nothing -> 0.0; Just x -> x }, case Nothing of { Just x -> x; Nothing -> 2.0 })"
    , "main = (case right Uniform of { Left () -> 0.0; Right x -> x }, case left () of { Right x -> x; Left () -> 2.0 })" )
  , ( "isJust and isNothing"
    , "f m = (isJust m, isNothing m)\nmain = f Nothing"
    , "f m = (isRight m, isLeft m)\nmain = f (left ())" )
  , ( "fromMaybe"
    , "f d m = fromMaybe d m\nmain = f 2.0 (if Uniform < 0.5 then Just Uniform else Nothing)"
    , "f d m = case m of { Left () -> d; Right x -> x }\nmain = f 2.0 (if Uniform < 0.5 then right Uniform else left ())" )
  , ( "Just as a function value"
    , "f g = g 1.0\nmain = f Just"
    , "f g = g 1.0\nmain = f right" )
  ]

sameProgram, sameIR :: (String, String, String) -> TestTree
sameProgram (name, caseSrc, guardedSrc) = testCase name $ do
  a <- parsed caseSrc
  b <- partialReads <$> parsed guardedSrc
  assertBool ("the programs differ:\n" ++ show a ++ "\n" ++ show b) (a ~= b)
sameIR (name, caseSrc, guardedSrc) = testCase name $
  forM_ [defaultCompilerConfig, defaultCompilerConfig { batched = True }] $ \conf -> do
    a <- parsed caseSrc
    b <- partialReads <$> parsed guardedSrc
    let ir = fmap (show . checkedEnv) . compile conf
    case ir a of
      Left e -> assertFailure ("does not compile: " ++ e)
      Right _ -> assertEqual "IR" (ir b) (ir a)

-- ---------------------------------------------------------------------------
-- Against a reference matcher

-- | A pattern of the type @(T, [Bool])@ below, as a tree of constructors.
data P = Name | Wild | Con String [P] deriving (Show, Eq)

-- | The values of a type, as patterns without names.
newtype Ty = Ty [(String, [Ty])]

boolTy, eitherTy, tTy, scrutineeTy :: Ty
boolTy = Ty [("True", []), ("False", [])]
eitherTy = Ty [("Left", [boolTy]), ("Right", [boolTy])]
tTy = Ty [("A", []), ("B", [boolTy]), ("C", [boolTy, eitherTy])]
scrutineeTy = Ty [("(,)", [tTy, listTy 3])]

-- | Lists of up to n elements: longer ones than any generated pattern tells
-- apart, so what holds for these holds for all.
listTy :: Int -> Ty
listTy 0 = Ty [("[]", [])]
listTy n = Ty [("[]", []), (":", [boolTy, listTy (n - 1)])]

valuesOf :: Ty -> [P]
valuesOf (Ty cs) = [ Con c fields | (c, ts) <- cs, fields <- mapM valuesOf ts ]

genPattern :: Int -> Ty -> Gen P
genPattern _ (Ty [("[]", [])]) = elements [Name, Wild]
genPattern depth (Ty cs)
  | depth == 0 = elements [Name, Wild]
  | otherwise = frequency [ (1, elements [Name, Wild]), (4, elements cs >>= \(c, ts) -> Con c <$> mapM (genPattern (depth - 1)) ts) ]

matches :: P -> P -> Bool
matches (Con c ps) (Con k vs) = c == k && and (zipWith matches ps vs)
matches _ _ = True

-- | The source of a pattern, names numbered apart.
renderP :: P -> String
renderP p0 = fst (go p0 (0 :: Int))
  where
    go Name n = ("x" ++ show n, n + 1)
    go Wild n = ("_", n)
    go (Con c ps) n =
      let (ss, n') = foldl (\(acc, k) p -> let (s, k') = go p k in (acc ++ [s], k')) ([], n) ps
      in case (c, ss) of
           ("(,)", [a, b]) -> ("(" ++ a ++ ", " ++ b ++ ")", n')
           (":", [a, b]) -> ("(" ++ a ++ " : " ++ b ++ ")", n')
           (_, []) -> (c, n')
           _ -> ("(" ++ unwords (c : ss) ++ ")", n')

-- | The source of a value.
renderV :: P -> String
renderV (Con "Left" [v]) = "(left " ++ renderV v ++ ")"
renderV (Con "Right" [v]) = "(right " ++ renderV v ++ ")"
renderV (Con "(,)" [a, b]) = "(" ++ renderV a ++ ", " ++ renderV b ++ ")"
renderV (Con ":" [a, b]) = "(" ++ renderV a ++ " : " ++ renderV b ++ ")"
renderV (Con c []) = c
renderV (Con c vs) = "(" ++ unwords (c : map renderV vs) ++ ")"
renderV p = renderP p

-- | Random arms, closed with a catch-all half of the time, against every value:
-- the program parses exactly when each value has an arm and each arm is some
-- value's first match, and then the first match is what it answers.
firstMatchingArm :: Property
firstMatchingArm =
  forAll (choose (1, 5) >>= \n -> (++) <$> vectorOf n (genPattern 3 scrutineeTy) <*> elements [[], [Wild]]) $ \arms ->
  forAll (elements values) $ \value ->
  forAll (elements [False, True]) $ \written ->
    let src = unlines
          [ "data T = A | B b::Bool | C p::Bool, q::Either Bool Bool"
          -- The value itself as the scrutinee, or a parameter standing for it.
          , (if written then "main = case " ++ renderV value else "f v = case v") ++ " of { " ++ intercalate "; " [ renderP p ++ " -> " ++ show i | (i, p) <- zip [0 :: Int ..] arms ] ++ " }"
          , if written then "" else "main = f " ++ renderV value ]
        firstMatch v = fst <$> find ((`matches` v) . snd) (zip [0 :: Int ..] arms)
        firsts = map firstMatch values
        wellFormed = Nothing `notElem` firsts && all ((`elem` firsts) . Just) [0 .. length arms - 1]
        conf = defaultCompilerConfig { noProbability = True, noIntegrate = True }
    in counterexample src $ classify wellFormed "accepted" $ case tryParseProgram "prog.spll" src of
      Left e -> counterexample (errorBundlePretty e) (not wellFormed)
      Right p | not wellFormed -> counterexample "accepted" False
              | otherwise -> case runGen conf p [] of
                  Left e -> counterexample e False
                  Right gen -> fmap VInt (firstMatch value) === Just (evalRand gen (mkStdGen 1))
  where values = valuesOf scrutineeTy

-- ---------------------------------------------------------------------------
-- Refusals

refusedBy :: (String -> Either String ()) -> (String, String, [String]) -> TestTree
refusedBy stage (name, src, expected) = testCase name $ case stage (prelude ++ src) of
  Right () -> assertFailure "accepted"
  Left e -> forM_ expected $ \part -> assertBool ("expected " ++ show part ++ " in:\n" ++ e) (part `isInfixOf` e)

accepted :: (String, String) -> TestTree
accepted (name, src) = testCase name $ do
  either assertFailure return (typing (prelude ++ src))
  p <- parsed (prelude ++ src)
  assertEqual "validation" (Right ()) (validateProgram p)

prelude :: String
prelude = "data Color = Red | Blue\ndata Object = Nil | Obj color::Color, px::Float\ndata Box = Box w::Float\n"

parseRefusals :: [(String, String, [String])]
parseRefusals =
  [ ("a constructor without an arm", "f x = case x of { Obj _ _ -> 1 }", ["prog.spll:4:7", "does not cover every constructor", "`Nil`"])
  , ("a nested constructor without an arm", "f x = case x of { Obj Red _ -> 1; Nil -> 2 }", ["`Obj Blue _`"])
  , ("a list length without an arm", "f x = case x of { [] -> 1; [a, b] -> 2 }", ["`[_]`"])
  , ("an arm after a catch-all", "f x = case x of { nil -> 1; Obj _ _ -> 2 }", ["prog.spll:4:29", "never be taken"])
  , ("no arms", "f x = case x of { }", ["prog.spll:4:19"])
  , ("a cons pattern in a draw", "f xs = draw h : t = xs in h", ["prog.spll:4:13", "`h : t`", "'draw'", "case"])
  , ("a list pattern in a draw", "f xs = draw [a] = xs in a", ["`[a]`"])
  , ("an Either pattern in a define", "f e = define Left x = e in x", ["`Left x`", "'define'"])
  , ("a constructor among several in a draw", "f o = draw Obj c _ = o in c", ["`Obj c _`"])
  , ("a constructor nested in a tuple in a draw", "f p = draw (a, Left b) = p in a", ["`(a, Left b)`"])
  , ("an unknown constructor", "f x = case x of { Objj _ _ -> 1; _ -> 2 }", ["'Objj'"])
  , ("too few fields", "f x = case x of { Obj c -> 1; _ -> 2 }", ["'Obj' has 2 fields", "gives it 1"])
  , ("a constructor field left unparenthesised", "f x = case x of { Left Obj c p -> 1; _ -> 2 }", ["'Left' has 1 field", "Parenthesise"])
  , ("a name bound twice", "f x = case x of { (a, a) -> 1 }", ["'a' is bound twice"])
  , ("a number", "f x = case x of { 3 -> 1; _ -> 2 }", ["a number is not a pattern"])
  , ("the function left", "f x = case x of { left a -> 1; _ -> 2 }", ["'Left' and 'Right'"])
  , ("a built-in function's name", "f x = case x of { head : _ -> 1; _ -> 2 }", ["'head' is a function"])
  , ("arms of two types", "f x = case x of { [] -> 1; Left _ -> 2; _ -> 3 }", ["Couldn't match type '[_]' with 'Either _ _'"])
  , ("a field pattern of another type", "f x = case x of { Obj True _ -> 1; _ -> 3 }", ["Couldn't match type 'Color' with 'Bool'"])
  , ("a missing brace", "f x = case x of { Nil -> 1; _ -> 2", ["expected ';' or '}'", "line 4, column 17"])
  , ("a missing of", "f x = case x { Nil -> 1 }", ["expected 'of'", "'case'"])
  , ("Nothing without an arm", "f m = case m of { Just x -> x }", ["no arm matches `Nothing`"])
  , ("Just without an arm", "f m = case m of { Nothing -> 0 }", ["no arm matches `Just _`"])
  , ("a Just pattern in a draw", "f m = draw Just x = m in x", ["`Just x`", "'draw'"])
  , ("Nothing applied", "main = Nothing 3", ["'Nothing' takes 0 arguments"])
  , ("isJust over-applied", "main = isJust 1 2", ["'isJust' takes 1 argument"])
  , ("Just declared", "data M = Just v::Float\nmain = 0", ["'Just' is built in"])
  , ("fromMaybe as a name", "fromMaybe = 1\nmain = 0", ["fromMaybe"])
  , ("the internal Either reads", "f e = if isLeft e then fromLeftPartial e else 0.0", ["reserved identifier 'fromLeftPartial'"])
  , ("the internal field reads", "f o = if isObj o then px! o else 0.0", ["unexpected"])
  , ("the internal list reads", "f xs = if isNull xs then 0.0 else headPartial xs", ["reserved identifier 'headPartial'"])
  ]

-- | Patterns that turn into neither a test nor a read, whose type only the
-- pattern itself states ('ascription').
typeRefusals :: [(String, String, [String])]
typeRefusals =
  [ ("unit against a number", "main = case 3.0 of { () -> 1 }", ["'()'", "'Float'", "In the pattern: ()"])
  , ("a Maybe-valued accessor for the field", "f o = if isObj o then Obj Red (px o) else o\nmain = f Nil", ["'Float'", "Either ()", "In the function 'px'"])
  , ("a sole constructor against a number", "main = case 3.0 of { Box _ -> 1 }", ["'Box'", "'Float'"])
  , ("the same through a parameter", "f x = case x of { Box _ -> 1 }\nmain = f 3.0", ["'Box'", "'Float'"])
  , ("the same in a draw", "main = draw Box _ = 3.0 in 1", ["'Box'", "'Float'"])
  , ("unit inside a tested constructor", "main = case left 3.0 of { Left () -> 1; Right _ -> 2 }", ["'()'", "'Float'"])
  , ("an arm a written-out scrutinee rules out", "main = case left 1.0 of { Left a -> a; Right _ -> True }", ["'Float'", "'Bool'"])
  , ("unit inside a tuple written out", "main = case (3.0, 1) of { ((), a) -> a }", ["'()'", "'Float'"])
  , ("fromMaybe of a number", "main = fromMaybe 0.0 3.0", ["'Float'", "In 'fromMaybe'"])
  , ("isJust of an Either that is not a Maybe", "main = isJust (left 1.0)", ["'()'", "'Float'"])
  , ("a Just pattern against an Either that is not a Maybe", "f e = case e of { Just a -> a; _ -> 0.0 }\nmain = f (left 1.0)", ["'()'", "'Float'"])
  , ("a list pattern against a tuple", "main = case (1.0, 2.0) of { h : _ -> h; [] -> 0.0 }", ["h : _"])
  ]

acceptedPrograms :: [(String, String)]
acceptedPrograms =
  [ ("a trailing semicolon", "f x = case x of { Nil -> 1; _ -> 2; }\nmain = f Nil")
  , ("a value ruled out by an arm of several tests, then a test that only it would fail",
      "f x = case x of { (_, _ : (_ : _)) -> 0; (_, [_]) -> 1; (Nil, _) -> 2; (Obj Red _, []) -> 3; (_, []) -> 4 }\nmain = f (Nil, [1])")
  , ("a closing brace in the first column", "f x = case x of {\n  Nil -> 1;\n  _ -> 2\n}\nmain = f Nil")
  , ("a comment between arms", "f x = case x of {\n  -- nothing there\n  Nil -> 1; {- the rest -} _ -> 2 }\nmain = f Nil")
  , ("a case as an operand", "f x = 1 ++ case x of { Nil -> 1; _ -> 2 } ++ 3\nmain = f Nil")
  , ("a sole constructor in a draw", "main = draw Box x = Box 1.0 in x")
  , ("nested irrefutable patterns in a define", "main = define (Box x, (_, b)) = (Box Uniform, (1, 2.0)) in x + b")
  , ("one binder name in two components", "main = case (observe Normal (\\v -> v > 0.0), observe Normal (\\v -> v > 1.0)) of { (Right a, _) -> a; _ -> 0.0 }")
  , ("one name for a draw and a define in two components", "f a = case (draw x = Uniform in x < a, define x = a + 0.1 in (x < 0.5) || (x < 0.2)) of { (True, True) -> 1; _ -> 2 }\nmain = f 0.3")
  , ("the same with the define first", "f a = case (define x = a + 0.1 in (x < 0.5) || (x < 0.2), draw x = Uniform in x < a) of { (True, True) -> 1; _ -> 2 }\nmain = f 0.3")
  , ("a pattern name that shadows a definition", "h = 1.0\nmain = case [2.0] of { h : _ -> h; [] -> 0.0 }")
  ]

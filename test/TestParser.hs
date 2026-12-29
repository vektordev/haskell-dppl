{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE ConstraintKinds #-}
{-# LANGUAGE TemplateHaskell #-}

module TestParser (
  parserTests
, programToString
, exprToString
, showExamples
)where

import SPLL.Typing.RType
import SPLL.Typing.Typing
import SPLL.Lang.Types
import SPLL.Lang.Lang
import Test.QuickCheck
import Test.Tasty (TestTree)
import Test.Tasty.QuickCheck (testProperties)
import SPLL.Examples
import SPLL.Parser
import ArbitrarySPLL
import PrettyPrint
import Data.List (sortBy, intercalate, isInfixOf)
import Data.Ord (comparing)
import Control.Monad.State
import Text.Megaparsec hiding (State)
import Data.Void


rTypeToString :: RType -> String
rTypeToString TFloat = "Float"
rTypeToString TSymbol = "Symbol"
rTypeToString TInt = "Int"
rTypeToString TBool = "Bool"
rTypeToString TUnit = "()"
rTypeToString (TADT name) = name
-- The parser reads an arrow or a pair only inside parentheses ('pCompoundType').
rTypeToString (TArrow rt1 rt2) = "(" ++ rTypeToString rt1 ++ " -> " ++ rTypeToString rt2 ++ ")"
rTypeToString (Tuple rt1 rt2) = "(" ++ rTypeToString rt1 ++ ", " ++ rTypeToString rt2 ++ ")"
rTypeToString (TEither rt1 rt2) = "Either " ++ rTypeToString rt1 ++ " " ++ rTypeToString rt2
rTypeToString rt = error ("TestParser.rTypeToString has no rendering for " ++ show rt)

-- The concrete syntax of an @of@ clause ('pNeuralMultiValue').
multiValueToString :: MultiValue -> String
multiValueToString MultiAuto = "_"
multiValueToString MultiContinuous = "Real"
multiValueToString (MultiDiscretes vals) = "[" ++ intercalate ", " (map valToString vals) ++ "]"
multiValueToString (MultiTuple l r) = "(" ++ multiValueToString l ++ ", " ++ multiValueToString r ++ ")"
multiValueToString (MultiEither l r) = "(" ++ multiValueToString l ++ " | " ++ multiValueToString r ++ ")"
multiValueToString (MultiADT constrs) =
    "{" ++ intercalate " | " [unwords (c : map multiValueToString ps) | (c, ps) <- constrs] ++ "}"
multiValueToString mv = error ("TestParser.multiValueToString has no rendering for " ++ show mv)

valToString :: Value -> String
valToString (VBool x) = show x
valToString (VInt x) = show x
valToString (VSymbol str) = str
valToString (VFloat x) = show x
valToString (VList lst) = "[" ++ intercalate ", " (map valToString (listElems lst)) ++ "]"
  where listElems EmptyList      = []
        listElems (ListCont x xs) = x : listElems xs
        listElems AnyList         = []
valToString v = error ("TestParser.valToString has no rendering for " ++ show v)

bracket :: Expr -> String
bracket e = "(" ++ exprToString e ++ ")"

exprToString :: Expr -> String
exprToString (Expr _ (IfThenElse cond tBranch fBranch)) =
    "if " ++ bracket cond ++ " then " ++ bracket tBranch ++ " else " ++ bracket fBranch
exprToString (Expr _ (InjF (Named name) args)) = name ++ " " ++ unwords (map bracket args)
exprToString (Expr _ (Var name)) = name
exprToString (Expr _ (Constant value)) = valToString value
exprToString (Expr _ (Lambda arg body)) = "\\" ++ arg ++ " -> " ++ bracket body
exprToString (Expr _ (Apply f arg)) = bracket f ++ " " ++ bracket arg
-- Matches pTheta/pSubtree's real concrete syntax ("theta EXPR @ IX" /
-- "subtree EXPR @ IX"), not the postfix "[i]"/".subtree(i)" this previously
-- invented -- ThetaI/Subtree were never exercised by the generator until it
-- gained full constructor coverage, so this mismatch went undetected.
exprToString (Expr _ (ThetaI expr i)) = "theta " ++ bracket expr ++ " @ " ++ show i
exprToString (Expr _ (Subtree expr i)) = "subtree " ++ bracket expr ++ " @ " ++ show i
exprToString (Expr _ (ReadNN name expr)) = "readNN " ++ name ++ " " ++ bracket expr

fnDeclToString :: FnDecl -> String
fnDeclToString (name, expr) = name ++ " = " ++ exprToString expr

neuralDeclToString :: NeuralDecl -> String
neuralDeclToString (name, rty, Nothing) = "neural " ++ name ++ " :: " ++ rTypeToString rty
neuralDeclToString (name, rty, Just tag) =
    "neural " ++ name ++ " :: " ++ rTypeToString rty ++ " of " ++ multiValueToString tag

-- | @data T = C1 | C2 f::Ty, g::Ty depth N@, as 'pADT' reads it.
adtDeclToString :: ADTDecl -> String
adtDeclToString (ADTDecl name constrs depth) =
    "data " ++ name ++ " = " ++ intercalate " | " (map adtConstructorToString constrs)
      ++ maybe "" (\d -> " depth " ++ show d) depth

adtConstructorToString :: ADTConstructorDecl -> String
adtConstructorToString (cName, []) = cName
adtConstructorToString (cName, fields) =
    cName ++ " " ++ intercalate ", " [f ++ "::" ++ rTypeToString ty | (f, ty) <- fields]

-- | The neural declarations and the @writeLogits@ registry, in the order that
-- re-parses to the same two lists.
--
-- A neural declaration with an @of@ clause also registers its @(target,
-- MultiValue)@ into 'writeLogitsDecls' (the sugar, see
-- 'SPLL.Parser.aggregateDefinitions'), so a registry entry is rendered as a
-- standalone @neural writeLogits :: T of M@ only when it is not the one the
-- next pending neural's @of@ clause implies. Rendering every entry would
-- register the sugar twice on re-parse. The registry is not deduplicated when
-- comparing either: a parser that registered an entry twice must fail there.
neuralsAndWriteLogitsToString :: [NeuralDecl] -> [(RType, MultiValue)] -> [String]
neuralsAndWriteLogitsToString = go
  where
    go (n : ns) ws
      | Nothing <- sugarOf n = neuralDeclToString n : go ns ws
    go (n : ns) (w : ws)
      | sugarOf n == Just w = neuralDeclToString n : go ns ws
    go ns (w : ws) = writeLogitsToString w : go ns ws
    -- A neural whose sugar is missing from the registry: render it anyway, and
    -- let the re-parse's extra entry fail the comparison.
    go (n : ns) [] = neuralDeclToString n : go ns []
    go [] [] = []
    sugarOf (_, ty, mtag) = (,) <$> neuralValueType ty <*> mtag
    writeLogitsToString (ty, mv) = "neural writeLogits :: " ++ rTypeToString ty ++ " of " ++ multiValueToString mv

-- | Renders data declarations, functions, neural declarations and the
-- @writeLogits@ registry. Type signatures have no renderer: a program with
-- one does not round-trip, and 'matchProg' says so.
programToString :: Program -> String
programToString (Program fnDecls neuralDecls adtDecls wlDecls _sigs) =
    unlines (map adtDeclToString adtDecls ++ map fnDeclToString fnDecls
             ++ neuralsAndWriteLogitsToString neuralDecls wlDecls)

testParse :: StateT Int (Parsec Void String) a -> String -> Either (ParseErrorBundle String Void) a
testParse parser src = do
  (res, _) <- runParser (runStateT parser 0) "test" src
  return res

testExpressions :: [(String, Expr)]
testExpressions = [
    ("simple lambda",
     Expr makeTypeInfo (Lambda "x" (Expr makeTypeInfo (Var "x")))),

    ("lambda with application",
     Expr makeTypeInfo (Lambda "x"
       (Expr makeTypeInfo (Apply (Expr makeTypeInfo (Var "f")) (Expr makeTypeInfo (Var "x")))))),

    ("lambda with parens",
     Expr makeTypeInfo (Lambda "x"
       (Expr makeTypeInfo (Apply (Expr makeTypeInfo (Var "f")) (Expr makeTypeInfo (Var "x")))))),

    ("nested lambda",
     Expr makeTypeInfo (Lambda "x"
       (Expr makeTypeInfo (Lambda "y" (Expr makeTypeInfo (Var "x")))))),

    ("lambda with nested application",
     Expr makeTypeInfo (Lambda "o"
       (Expr makeTypeInfo (Apply
         (Expr makeTypeInfo (Apply (Expr makeTypeInfo (Var "h2"))
           (Expr makeTypeInfo (Constant (VInt 1)))))
         (Expr makeTypeInfo (Constant (VInt 1))))))),

    -- Adding some additional useful test cases
    ("if-then-else",
     Expr makeTypeInfo (IfThenElse
       (Expr makeTypeInfo (Var "condition"))
       (Expr makeTypeInfo (Constant (VInt 1)))
       (Expr makeTypeInfo (Constant (VInt 2))))),

    ("nested applications",
     Expr makeTypeInfo (Apply
       (Expr makeTypeInfo (Apply
         (Expr makeTypeInfo (Var "f"))
         (Expr makeTypeInfo (Var "x"))))
       (Expr makeTypeInfo (Var "y")))),

    ("function with multiple args",
     Expr makeTypeInfo (Apply
       (Expr makeTypeInfo (Apply
         (Expr makeTypeInfo (Apply
           (Expr makeTypeInfo (Var "f"))
           (Expr makeTypeInfo (Constant (VInt 1)))))
         (Expr makeTypeInfo (Constant (VFloat 2.0)))))
       (Expr makeTypeInfo (Var "x")))),

    ("mixed operators and applications",
     Expr makeTypeInfo (Apply
       (Expr makeTypeInfo (Var "f"))
       (Expr makeTypeInfo (InjF (Named "gt")
         [ Expr makeTypeInfo (Var "x")
         , Expr makeTypeInfo (Constant (VInt 42))
         ]))))
    ]

-- The table above is the assertion: every listed expression must survive a
-- print/parse roundtrip. Driven here rather than left as unreferenced data.
prop_ListedExpressionsRoundtrip :: Property
prop_ListedExpressionsRoundtrip = once $ conjoin
  [ counterexample name (prop_parseShowRoundtrip e) | (name, e) <- testExpressions ]

examples :: [Program]
examples = [
  simpleAdd,
  simpleList,
  uniformProg,
  normalProg,
  uniformProgMult,
  normalProgMult,
  uniformProgPlus,
  uniformNegPlus,
  uniformIfProg,
  testList,
  simpleTuple,
  constantProg,
  simpleCall,
  adtRecursiveProg,
  adtFlatProg,
  writeLogitsProg]

-- Nullary, single-field and multi-field constructors, named fields of base and
-- ADT type, and a recursive type with a default @depth@.
adtRecursiveProg :: Program
adtRecursiveProg = (functionsOnly uniformProg)
  { adts =
      [ ADTDecl "Color" [("Red", []), ("Green", []), ("Blue", [])] Nothing
      , ADTDecl "Object" [("Obj", [("color", TADT "Color"), ("size", TInt)])] Nothing
      , ADTDecl "Scene" [("Nil", []), ("Cons", [("hd", TADT "Object"), ("tl", TADT "Scene")])] (Just 3)
      ] }

-- A non-recursive type: a single-field constructor first, then a pair-typed field.
adtFlatProg :: Program
adtFlatProg = (functionsOnly normalProg)
  { adts =
      [ ADTDecl "Shape" [("Circle", [("radius", TFloat)]), ("Rect", [("dims", Tuple TFloat TFloat)]), ("Dot", [])] Nothing
      ] }

-- A standalone @neural writeLogits@ before and after neural declarations with
-- and without an @of@ clause, whose sugar interleaves with it in the registry.
writeLogitsProg :: Program
writeLogitsProg = (functionsOnly uniformProg)
  { adts = [ADTDecl "Color" [("Red", []), ("Green", []), ("Blue", [])] Nothing]
  , neurals =
      [ ("digit", TArrow TSymbol TInt, Just (MultiDiscretes [VInt 0, VInt 1, VInt 2]))
      , ("gauge", TArrow TSymbol TFloat, Nothing)
      , ("paint", TArrow TSymbol (TADT "Color"), Just (MultiADT [("Red", []), ("Green", []), ("Blue", [])]))
      ]
  , writeLogitsDecls =
      [ (TBool, MultiAuto)
      , (TInt, MultiDiscretes [VInt 0, VInt 1, VInt 2])
      , (TADT "Color", MultiADT [("Red", []), ("Green", []), ("Blue", [])])
      , (TEither TInt TBool, MultiEither (MultiDiscretes [VInt 0, VInt 1]) MultiAuto)
      ] }

functionsOnly :: Program -> Program
functionsOnly p = Program (functions p) [] [] [] []

showExamples :: IO ()
showExamples = do
  mapM_ (\example -> putStrLn (programToString example)) examples

-- Properties to test


-- | '===' but comparing with 'Equiv' rather than 'Eq', so that source positions
-- are ignored.
--
-- Every use below compares either a parsed value against a constructed one, or
-- two parses of *different* source strings that are meant to denote the same
-- program. Both questions are about structure, and since the parser started
-- stamping spans (task @opaque-user-facing-errors@) '==' answers a stricter
-- question than these properties are asking.
(=~=) :: (Equiv a, Show a) => a -> a -> Property
x =~= y = counterexample (show x ++ "\n  is not structurally equivalent to\n" ++ show y) (x ~= y)

infix 4 =~=

-- Basic roundtrip property: parse . show = id
-- observed to hang for a bit sometimes, needs additional testing.
prop_parseShowRoundtrip :: Expr -> Property
prop_parseShowRoundtrip expr = --trace ("\n === \n" ++ show expr ++ "\n\n") $
  within 10000000 $ counterexample ("\nOriginal expression:\n" ++ repr expr ++
                 "\nAfter parse:\n" ++ case parseResult of
                                        Right parsed -> repr parsed
                                        Left err -> errorBundlePretty err) $
    case parseResult of
      Right parsed -> parsed ~= expr
      Left _ -> False
  where
    parseResult = tryParseExpr "test" (exprToString expr)
    repr e = unlines [pPrintExpr e 0, "  = " ++ show e, " == " ++ exprToString e]

-- Specific issues to test
prop_operatorAssociativity :: Property
prop_operatorAssociativity = forAll genIdentifier $ \x ->
  forAll genIdentifier $ \y ->
  forAll genIdentifier $ \z ->
    let expr1 = "(" ++ x ++ " > " ++ y ++ ") > " ++ z
        expr2 = x ++ " > (" ++ y ++ " > " ++ z ++ ")"
    in tryParseExpr "test" expr1 /= tryParseExpr "test" expr2

-- Additional property to test identifier rejection at
prop_identifierRejectsReserved :: Property
prop_identifierRejectsReserved = forAll (elements reserved) $ \word ->
  case testParse pIdentifier word of
    Left _ -> True
    Right _ -> False

-- Property to test valid identifiers
prop_identifierAcceptsValid :: Property
prop_identifierAcceptsValid = forAll genValidIdentifier $ \ident ->
  case testParse pIdentifier ident of
    Right parsed -> parsed == ident
    Left _ -> False

-- Reserved words should not parse as identifiers. The distribution keywords
-- ("Uniform"/"Normal") are reserved so users can't rebind them, but they DO parse
-- as standalone expressions (the prelude-primitive distributions), so they're
-- excluded here. So are the @Maybe@ names, which stand alone as @Nothing@ or as
-- functions.
prop_rejectsReservedWords :: Property
prop_rejectsReservedWords = forAll (elements (filter (`notElem` ["Uniform", "Normal", "Nothing", "Just", "isNothing", "isJust", "fromMaybe"]) reserved)) $ \word ->
  case tryParseExpr "test" word of
    Left _ -> True
    Right _ -> False

-- Function applications should associate correctly
prop_functionApplication :: Property
prop_functionApplication = forAll genValidIdentifier $ \f ->
  forAll genValidIdentifier $ \g ->
  forAll genValidIdentifier $ \x ->
    let input = f ++ " (" ++ g ++ " " ++ x ++ ")"
    in case tryParseExpr "test" input of
         Right (Expr _ (Apply f' (Expr _ (Apply g' x')))) ->
           case (f', g', x') of
             (Expr _ (Var f''), Expr _ (Var g''), Expr _ (Var x'')) ->
               f == f'' && g == g'' && x == x''
             _ -> False
         _ -> False

-- A fixed list of test programs survives a round trip of toString > parse
prop_inverseParsing :: Property
prop_inverseParsing =
    conjoin $ map testProgram examples
  where
    testProgram :: Program -> Property
    testProgram program =
        let
            programStr = programToString program
            parsedProgram = tryParseProgram "" programStr
        in
            case parsedProgram of
                Right reconstructed -> matchProg reconstructed program
                Left err -> counterexample ("Failed to parse: " ++ programStr ++ "\n" ++ errorBundlePretty err) False


matchProg :: Program -> Program -> Property
matchProg p1 p2
    -- Check if programs are directly equal
    | p1 ~= p2 = property True

    -- Sort lists by names and match using matchNeural and matchFn
    -- Not structurally equal: whatever the diagnostics below find, this fails.
    | otherwise = counterexample "programs are not structurally equivalent" $ conjoin [
        matchList "functions" matchFn sortedFns1 sortedFns2,
        matchList "neurals" matchNeural sortedNeurals1 sortedNeurals2,
        counterexample "Mismatch in data declarations" (adts p1 === adts p2),
        counterexample "Mismatch in writeLogits registry" (writeLogitsDecls p1 === writeLogitsDecls p2),
        counterexample "Mismatch in signatures" (signatures p1 === signatures p2),
        property False
        ]
  where
    -- Sorting functions and neurals by their names
    sortedFns1 = sortBy (comparing fst) (functions p1)
    sortedFns2 = sortBy (comparing fst) (functions p2)
    sortedNeurals1 = sortBy (comparing (\(n, _, _) -> n)) (neurals p1)
    sortedNeurals2 = sortBy (comparing (\(n, _, _) -> n)) (neurals p2)

    -- Auxiliary function to compare two lists element by element with context
    matchList :: String -> (a -> a -> Property) -> [a] -> [a] -> Property
    matchList ctx matcher xs ys = conjoin $ zipWith (checkMatch ctx matcher)  xs ys
      where
        checkMatch :: String -> (b -> b -> Property) -> b -> b -> Property
        checkMatch lbl matcher2 x y = counterexample ("Mismatch in " ++ lbl ++ ": ") (matcher2 x y)

matchFn :: FnDecl -> FnDecl -> Property
matchFn (name1, expr1) (name2, expr2)
    | name1 == name2 = counterexample (unlines ["In function " ++ name1 ++ ": ", unlines $ prettyPrint expr1, unlines $ prettyPrint expr2]) (matchExpr expr1 expr2)
    | otherwise = counterexample ("Function name mismatch: " ++ show name1 ++ " /= " ++ show name2) False

matchNeural :: NeuralDecl -> NeuralDecl -> Property
matchNeural (name1, rtype1, tag1) (name2, rtype2, tag2)
    | name1 /= name2 = counterexample ("Neural name mismatch: " ++ show name1 ++ " /= " ++ show name2) False
    | rtype1 /= rtype2 = counterexample ("In neural " ++ name1 ++ ": RType mismatch " ++ show rtype1 ++ " /= " ++ show rtype2) False
    | tag1 /= tag2 = counterexample ("In neural " ++ name1 ++ ": Tag mismatch " ++ show tag1 ++ " /= " ++ show tag2) False
    | otherwise = property True

matchExpr :: Expr -> Expr -> Property
matchExpr expr1 expr2
  | toStub expr1 /= toStub expr2 =
    counterexample ("Constructor mismatch: " ++ show (toStub expr1) ++ " /= " ++ show (toStub expr2)) False
  -- expressions are now of same constructor. Check each subexpression individually first.
  -- Structural ('=~='), not '==': a parsed expression carries source spans
  -- the hand-built one does not.
  | not (getSubExprs expr1 ~= getSubExprs expr2) =
    conjoin (zipWith matchExpr (getSubExprs expr1) (getSubExprs expr2)) .&&. expr1 =~= expr2
  -- all subexpressions match, we're only dealing with top-level information.
  -- Could hide the subexpressions here from the printout.
  | otherwise = expr1 =~= expr2

-- Blank line between two function definitions parses, same AST as without
prop_blankLineBetweenDefs :: Property
prop_blankLineBetweenDefs =
  let src1 = "coin = if Uniform < 0.5 then 1 else 0\nmain = coin"
      src2 = "coin = if Uniform < 0.5 then 1 else 0\n\nmain = coin"
  in case (tryParseProgram "" src1, tryParseProgram "" src2) of
       (Right p1, Right p2) -> p1 =~= p2
       (Left err, _) -> counterexample ("src1 failed: " ++ errorBundlePretty err) False
       (_, Left err) -> counterexample ("src2 failed: " ++ errorBundlePretty err) False

-- Comment-only line between definitions parses successfully
prop_commentBetweenDefs :: Property
prop_commentBetweenDefs =
  let src = "-- Flip a coin\nmain = if Uniform < 0.5 then 0 else 1"
  in case tryParseProgram "" src of
       Right _ -> property True
       Left err -> counterexample (errorBundlePretty err) False

-- Multi-line let-in parses to the same AST as single-line
prop_multiLineLetIn :: Property
prop_multiLineLetIn =
  let src1 = "main = draw u = Uniform in u + 1.0"
      src2 = "main =\n  draw u = Uniform\n  in u + 1.0"
  in case (tryParseProgram "" src1, tryParseProgram "" src2) of
       (Right p1, Right p2) -> p1 =~= p2
       (Left err, _) -> counterexample ("src1 failed: " ++ errorBundlePretty err) False
       (_, Left err) -> counterexample ("src2 failed: " ++ errorBundlePretty err) False

-- Multi-line if-then-else parses to the same AST as single-line
prop_multiLineIfThenElse :: Property
prop_multiLineIfThenElse =
  let src1 = "main = if Uniform < 0.5 then 0 else 1"
      src2 = "main = if Uniform < 0.5\n  then 0\n  else 1"
  in case (tryParseProgram "" src1, tryParseProgram "" src2) of
       (Right p1, Right p2) -> p1 =~= p2
       (Left err, _) -> counterexample ("src1 failed: " ++ errorBundlePretty err) False
       (_, Left err) -> counterexample ("src2 failed: " ++ errorBundlePretty err) False

-- Column-1 line is NOT consumed as a continuation of the previous definition
prop_columnOneNotContinuation :: Property
prop_columnOneNotContinuation =
  let src = "f = g\ng y = y + 1.0"
  in case tryParseProgram "" src of
       Right (Program fns _ _ _ _) -> counterexample ("expected 2 defs, got " ++ show (length fns)) (length fns === 2)
       Left err -> counterexample (errorBundlePretty err) False

-- Underscore in identifier
prop_underscoreInIdentifier :: Property
prop_underscoreInIdentifier =
  let src = "go_helper x = x + 1.0\nmain = go_helper 2.0"
  in case tryParseProgram "" src of
       Right _ -> property True
       Left err -> counterexample (errorBundlePretty err) False

-- Apostrophe in identifier
prop_apostropheInIdentifier :: Property
prop_apostropheInIdentifier =
  let src = "x' = Uniform\nmain = x'"
  in case tryParseProgram "" src of
       Right _ -> property True
       Left err -> counterexample (errorBundlePretty err) False

-- Multi-parameter lambda parses to the same AST as nested single-param lambdas
prop_multiParamLambda :: Property
prop_multiParamLambda =
  let src1 = "(\\x -> \\y -> x + y) 1.0 2.0"
      src2 = "(\\x y -> x + y) 1.0 2.0"
  in case (tryParseExpr "" src1, tryParseExpr "" src2) of
       (Right e1, Right e2) -> e1 =~= e2
       (Left err, _) -> counterexample ("src1 failed: " ++ errorBundlePretty err) False
       (_, Left err) -> counterexample ("src2 failed: " ++ errorBundlePretty err) False

-- File ending with trailing blank lines parses without error
prop_trailingBlankLines :: Property
prop_trailingBlankLines =
  let src = "main = Uniform\n\n"
  in case tryParseProgram "" src of
       Right _ -> property True
       Left err -> counterexample (errorBundlePretty err) False

-- File starting with leading blank lines parses without error
prop_leadingBlankLines :: Property
prop_leadingBlankLines =
  let src = "\n\nmain = Uniform"
  in case tryParseProgram "" src of
       Right _ -> property True
       Left err -> counterexample (errorBundlePretty err) False

-- Block comment on its own line between definitions
prop_blockCommentLine :: Property
prop_blockCommentLine =
  let src = "{- a comment -}\nmain = 1.0"
  in case tryParseProgram "" src of
       Right _ -> property True
       Left err -> counterexample (errorBundlePretty err) False

-- "Normal - 3.0" and "Normal -3.0" should both parse as subtraction, not Apply Normal (-3.0)
prop_normalMinusFloat :: Property
prop_normalMinusFloat =
  conjoin (map check ["main = Normal - 3.0", "main = Normal -3.0"])
  where
    check src = case tryParseProgram "" src of
      Right (Program [("main", expr)] _ _ _ _) ->
        counterexample ("Expected subtraction in: " ++ src ++ ", got: " ++ show expr) $
          case expr of
            Expr _ (Apply (Expr _ (Var "Normal")) _) -> False
            _ -> True
      Right p -> counterexample ("Unexpected program structure: " ++ show p) False
      Left err -> counterexample (errorBundlePretty err) False

-- "Real" in a neural's "of ..." annotation parses to MultiContinuous.
prop_neuralRealParsesAsContinuous :: Property
prop_neuralRealParsesAsContinuous =
  let src = "neural f :: (Symbol -> Float) of Real\nmain sym = f sym\n"
  in case tryParseProgram "" src of
       Right (Program _ [("f", _, tag)] _ _ _) -> tag === Just MultiContinuous
       Right p -> counterexample ("Unexpected program structure: " ++ show p) False
       Left err -> counterexample (errorBundlePretty err) False

-- "_" placeholders in a neural's "of (...)" annotation parse to MultiAuto.
prop_neuralUnderscoreParsesAsAuto :: Property
prop_neuralUnderscoreParsesAsAuto =
  let src = "neural f :: (Symbol -> (Bool, Float)) of (_, _)\nmain sym = f sym\n"
  in case tryParseProgram "" src of
       Right (Program _ [("f", _, tag)] _ _ _) -> tag === Just (MultiTuple MultiAuto MultiAuto)
       Right p -> counterexample ("Unexpected program structure: " ++ show p) False
       Left err -> counterexample (errorBundlePretty err) False

-- "_" and "Real" can be mixed with explicit enumerations within the same annotation.
prop_neuralMixedExplicitAndPlaceholders :: Property
prop_neuralMixedExplicitAndPlaceholders =
  let src = "neural f :: (Symbol -> (Int, Float)) of ([0, 1, 2], Real)\nmain sym = f sym\n"
  in case tryParseProgram "" src of
       Right (Program _ [("f", _, tag)] _ _ _) ->
         tag === Just (MultiTuple (MultiDiscretes [VInt 0, VInt 1, VInt 2]) MultiContinuous)
       Right p -> counterexample ("Unexpected program structure: " ++ show p) False
       Left err -> counterexample (errorBundlePretty err) False

-- An identifier starting with "_" (e.g. a recursive type reference) still parses as
-- a MultiTypeRef, not as the "_" auto-placeholder.
prop_underscorePrefixedIdentifierIsTypeRef :: Property
prop_underscorePrefixedIdentifierIsTypeRef =
  let src = "neural f :: (Symbol -> Bool) of _foo\nmain sym = f sym\n"
  in case tryParseProgram "" src of
       Right (Program _ [("f", _, tag)] _ _ _) -> tag === Just (MultiTypeRef "_foo")
       Right p -> counterexample ("Unexpected program structure: " ++ show p) False
       Left err -> counterexample (errorBundlePretty err) False

-- "neural writeLogits :: T of M" registers a standalone PartitionPlan annotation for T in
-- Program.writeLogitsDecls (see SPLL.Lang.Types.writeLogitsDecls), without declaring a callable
-- neural network -- "writeLogits" is a reserved name and contributes nothing to 'neurals'.
prop_neuralWriteLogitsRegistersPartitionPlan :: Property
prop_neuralWriteLogitsRegistersPartitionPlan =
  let src = "neural writeLogits :: Int of [0, 1, 2]\nmain = 0\n"
  in case tryParseProgram "" src of
       Right (Program _ neuralDecls _ enc _) ->
         counterexample ("Unexpected neurals: " ++ show neuralDecls) (null neuralDecls)
         .&&. (enc === [(TInt, MultiDiscretes [VInt 0, VInt 1, VInt 2])])
       Left err -> counterexample (errorBundlePretty err) False

-- Every NeuralDecl's "of" clause is sugar that also registers its target type's
-- MultiValue into Program.writeLogitsDecls -- this is what lets a later read-logits
-- network for the same RType, declared without its own "of" clause, pick up the same
-- PartitionPlan.
prop_neuralOfClauseRegistersSugar :: Property
prop_neuralOfClauseRegistersSugar =
  let src = "neural decA :: (Symbol -> Int) of [0, 1, 2]\nmain sym = decA sym\n"
  in case tryParseProgram "" src of
       Right (Program _ _ _ enc _) -> enc === [(TInt, MultiDiscretes [VInt 0, VInt 1, VInt 2])]
       Left err -> counterexample (errorBundlePretty err) False

-- "observe base (\v -> pred)" is surface sugar: it desugars to the hand-written
-- Maybe idiom, with the lambda beta-reduced so that the condition mentions the
-- binder directly (an occurrence left under an Apply/Lambda is not invertible,
-- see SPLL.Parser.pObserve). Just x = right x, Nothing = left ().
prop_observeLambdaDesugarsToLetIdiom :: Property
prop_observeLambdaDesugarsToLetIdiom =
  let src1 = "main = observe Normal (\\v -> v > 0.0)"
      src2 = "main = draw v = Normal in if v > 0.0 then right v else left ()"
  in case (tryParseProgram "" src1, tryParseProgram "" src2) of
       (Right p1, Right p2) -> p1 =~= p2
       (Left err, _) -> counterexample ("src1 failed: " ++ errorBundlePretty err) False
       (_, Left err) -> counterexample ("src2 failed: " ++ errorBundlePretty err) False

-- A predicate that is not a literal lambda (a named function, say) keeps the
-- application, and the binder gets a generated name instead. That name,
-- @p_ob0@, is reserved (SPLL.ReservedNames) precisely so that no user binder
-- can meet it, so the expected program is written with an ordinary name and
-- renamed afterwards.
prop_observeNamedPredicateDesugarsToApply :: Property
prop_observeNamedPredicateDesugarsToApply =
  let src1 = "isPos v = v > 0.0\nmain = observe Normal isPos"
      src2 = "isPos v = v > 0.0\nmain = draw q = Normal in if isPos q then right q else left ()"
      renameQ (Expr ti (Var "q")) = Expr ti (Var "p_ob0")
      renameQ (Expr ti (Lambda "q" b)) = Expr ti (Lambda "p_ob0" (renameQ b))
      renameQ (Expr ti e) = Expr ti (fmap renameQ e)
      renamed p = p { functions = [ (n, renameQ e) | (n, e) <- functions p ] }
  in case (tryParseProgram "" src1, tryParseProgram "" src2) of
       (Right p1, Right p2) -> p1 =~= renamed p2
       (Left err, _) -> counterexample ("src1 failed: " ++ errorBundlePretty err) False
       (_, Left err) -> counterexample ("src2 failed: " ++ errorBundlePretty err) False

-- ADT constructor values in the value grammar (not the expression grammar):
-- what lets a .tst expectation or a CLI @-x@ name an ADT-valued query point.
-- Fields are juxtaposed, so a nested constructor application needs parens.
parseVal :: String -> Either String Value
parseVal src = case runParser (runStateT (pValue <* eof) (0 :: Int)) "" src of
  Right (v, _) -> Right v
  Left err     -> Left (errorBundlePretty err)

prop_parsesNullaryConstructorValue :: Property
prop_parsesNullaryConstructorValue = parseVal "Leaf" === Right (VADT "Leaf" [])

prop_parsesAppliedConstructorValue :: Property
prop_parsesAppliedConstructorValue =
  parseVal "Node Leaf Leaf" === Right (VADT "Node" [VADT "Leaf" [], VADT "Leaf" []])

prop_parsesNestedConstructorValue :: Property
prop_parsesNestedConstructorValue =
  parseVal "Node (Node Leaf Leaf) 0.5"
    === Right (VADT "Node" [VADT "Node" [VADT "Leaf" [], VADT "Leaf" []], VFloat 0.5])

-- A deep parenthesised value parses in linear time: each parenthesis is read
-- once, not once as a tuple's opening and again as a grouping (task
-- python-nesting-limits-stress-test; a 210-deep one never finished).
prop_parsesDeepParenthesisedValue :: Property
prop_parsesDeepParenthesisedValue = once $ within 10000000 $
  let n = 300 :: Int
      src = concat (replicate n "S (") ++ "Z" ++ replicate n ')'
      want = iterate (\v -> VADT "S" [v]) (VADT "Z" []) !! n
      tup = foldr (\i acc -> "(" ++ show i ++ ", " ++ acc ++ ")") "True" [1 .. n]
      wantT = foldr (\i acc -> VTuple (VInt i) acc) (VBool True) [1 .. n]
  in parseVal src === Right want .&&. parseVal tup === Right wantT
       .&&. parseVal "(Node Leaf Leaf, ())" === Right (VTuple (VADT "Node" [VADT "Leaf" [], VADT "Leaf" []]) VUnit)

-- The value keywords keep winning over the constructor rule.
prop_constructorValueYieldsToKeywords :: Property
prop_constructorValueYieldsToKeywords =
  conjoin [ parseVal "True" === Right (VBool True)
          , parseVal "ANY" === Right VAny
          , parseVal "Left 1.0" === Right (VEither (Left (VFloat 1.0)))
          ]

-- | Task opaque-user-facing-errors: '(~=)' must be exactly today's derived
-- 'Eq' on values that carry no spans, so switching a test to it weakens
-- nothing. 'Arbitrary' builds every 'TypeInfo' through 'makeTypeInfo', whose
-- 'srcPos' is 'Nothing', so these draws are precisely the spanless case.
prop_EquivAgreesWithEqWithoutSpans :: Expr -> Expr -> Property
prop_EquivAgreesWithEqWithoutSpans x y =
  conjoin
    [ counterexample "(~=) is not reflexive" (x ~= x)
    , counterexample "(~=) disagreed with (==)" ((x ~= y) === (x == y))
    ]

-- | And the other half: on a *parsed* program, where spans are populated,
-- '(~=)' must ignore them where '(==)' does not -- otherwise the parser tests
-- that switched to it would be vacuous.
prop_EquivIgnoresSpans :: Property
prop_EquivIgnoresSpans = once $
  case tryParseProgram "prog.spll" "main = 1.0 + 2.0" of
    Left err -> counterexample (errorBundlePretty err) False
    Right p ->
      let stripped = p { functions = [ (n, stripSpans e) | (n, e) <- functions p ] }
      in conjoin
           [ counterexample "the parsed program carried no spans to ignore" (p /= stripped)
           , counterexample "(~=) did not ignore spans" (p ~= stripped)
           ]
  where
    stripSpans = tMap (\e -> (ann e) { srcPos = Nothing })

-- Design let-binding-semantics: two binding forms, differing only for a
-- stochastic right-hand side.

-- Parse two programs and compare them structurally.
sameProgram :: String -> String -> Property
sameProgram src1 src2 = case (tryParseProgram "" src1, tryParseProgram "" src2) of
  (Right p1, Right p2) -> p1 =~= p2
  (Left err, _) -> counterexample ("src1 failed: " ++ errorBundlePretty err) False
  (_, Left err) -> counterexample ("src2 failed: " ++ errorBundlePretty err) False

-- `draw` is the eager, single-sample binding: exactly the Apply-of-a-Lambda that
-- `let` desugared to, so the argument is evaluated once.
prop_drawDesugarsToAppliedLambda :: Property
prop_drawDesugarsToAppliedLambda =
  sameProgram "main = draw u = Uniform in u + u" "main = (\\u -> u + u) Uniform"

-- `define` is the lazy binding: it leaves no binding behind at all, only the
-- definition written out at each use -- so each use is its own draw.
prop_defineSubstitutesEveryUse :: Property
prop_defineSubstitutesEveryUse =
  sameProgram "main = define u = Uniform in u + u" "main = Uniform + Uniform"

prop_defineUnusedVanishes :: Property
prop_defineUnusedVanishes =
  sameProgram "main = define u = Normal in 1.0" "main = 1.0"

-- An inner binder of the same name shadows the definition.
prop_defineRespectsShadowing :: Property
prop_defineRespectsShadowing =
  sameProgram "main = define x = Uniform in (x, (\\x -> x) 1.0)"
              "main = (Uniform, (\\x -> x) 1.0)"

-- Capture avoidance: the definition mentions the parameter `y`, and is used
-- under a lambda that binds another `y`. That inner binder is renamed, so the
-- substituted copy still reads the outer `y`.
prop_defineAvoidsCapture :: Property
prop_defineAvoidsCapture =
  sameProgram "f y = define x = y + Uniform in (\\y -> x + y)\nmain = f 1.0 2.0"
              "f y = \\y_s0 -> (y + Uniform) + y_s0\nmain = f 1.0 2.0"

-- The definition is scoped like `draw`'s: a free occurrence of the bound name
-- inside it refers to the outer binding, not to itself.
prop_defineIsNotRecursive :: Property
prop_defineIsNotRecursive =
  sameProgram "f x = define x = x + Uniform in x * x\nmain = f Uniform"
              "f x = (x + Uniform) * (x + Uniform)\nmain = f Uniform"

-- A deterministic definition -- total operators over locally bound values --
-- denotes one value, so it is bound like `draw`: its law is enumerated once
-- instead of jointly at every use (task
-- define-bound-sums-compared-enumerate-jointly). Not recursive either: the
-- `x` in the definition is the parameter.
prop_defineDeterministicBindsLikeDraw :: Property
prop_defineDeterministicBindsLikeDraw = once $ conjoin
  [ sameProgram "f x = define x = x + 1.0 in x * x\nmain = f Uniform"
                "f x = draw x = x + 1.0 in x * x\nmain = f Uniform"
  , sameProgram "main a b = draw x = Uniform in draw y = Uniform in define r = x + y in define s = r < a in s && (r > b)"
                "main a b = draw x = Uniform in draw y = Uniform in draw r = x + y in draw s = r < a in s && (r > b)"
    -- The ticket's program (test/cases/let-bindings/defineBoundSumsCompared):
    -- spelled with define it was one joint enumeration of all six reads.
  , sameProgram (sumsCompared "define") (sumsCompared "draw")
  ]
  where
    sumsCompared kw = unlines
      [ "neural readD :: (Symbol -> Int) of [0, 1, 2]"
      , "main a b c d e f ="
      , "  draw x1 = readD a in draw x2 = readD b in draw x3 = readD c in"
      , "  draw x4 = readD d in draw x5 = readD e in draw x6 = readD f in"
      , "  " ++ kw ++ " r1 = x1 + x2 in " ++ kw ++ " r2 = x3 + x4 in " ++ kw ++ " r3 = x5 + x6 in"
      , "  if r1 < r2 then r2 < r3 else False" ]

-- A definition reading a top-level declaration (each read of it a fresh
-- call), applying anything, or using a partial operator stays substituted,
-- and so does a bare alias.
prop_defineNonDeterministicStaysSubstituted :: Property
prop_defineNonDeterministicStaysSubstituted = once $ conjoin
  [ sameProgram "c = Uniform\nmain = define r = c + 1.0 in r * r"
                "c = Uniform\nmain = (c + 1.0) * (c + 1.0)"
  , sameProgram "g y = y\nmain x = define r = g x + 1.0 in r * r"
                "g y = y\nmain x = (g x + 1.0) * (g x + 1.0)"
  , sameProgram "main xs = define h = head xs in if isNull xs then 0 else h + h"
                "main xs = if isNull xs then 0 else head xs + head xs"
  , sameProgram "main x = define r = x in r * r"
                "main x = x * x"
  ]

-- `let` is retired: it is refused, at the `let` itself, with both
-- replacements spelled out -- and every `let` in the file is reported.
prop_letIsRefusedWithBothForms :: Property
prop_letIsRefusedWithBothForms =
  case tryParseProgram "" "f y = let a = y in a\nmain = let u = Uniform in u" of
    Right _ -> counterexample "a `let` binding parsed" False
    Left err ->
      let msg = errorBundlePretty err
      in counterexample msg $ conjoin
           [ property ("draw x = e in body" `isInfixOf` msg)
           , property ("define x = e in body" `isInfixOf` msg)
           , property ("1:7:" `isInfixOf` msg)
           , property ("2:8:" `isInfixOf` msg)
           ]

-- Both new keywords are reserved.
prop_drawAndDefineAreReserved :: Property
prop_drawAndDefineAreReserved = conjoin
  [ counterexample kw (isLeft (tryParseProgram "" ("main = " ++ kw)))
  | kw <- ["draw", "define", "let"] ]
  where isLeft = either (const True) (const False)

return []

parserTests :: TestTree
parserTests = testProperties "Parser" $(allProperties)

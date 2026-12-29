{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE PatternSynonyms #-}
module TestRejection (rejectionTests) where

-- Exercises the compiler's *unhappy* paths: programs that must be rejected, and
-- the reason they are rejected. Three rejection stages are covered:
--
--   * Validator    -- validateProgram (structural / scoping checks, pre-typing)
--   * Compile      -- the full SPLL.Prelude.compile pipeline must surface the
--                     validator rejection as a Left rather than crash
--   * TypeInference -- programs that pass the validator but are ill-typed
--
-- The initial corpus of invalid programs is drawn from SPLL.Examples (the
-- invalid* family). Unlike the aggregate QuickCheck property in Spec.hs (which
-- only samples one invalid program per run), each program here gets its own
-- HUnit case asserting both that it is rejected and *why* -- so a regression
-- that changes which rule fires is pinpointed to the offending program.

import Data.Char (isUpper)
import SPLL.Lang.Lang
import SPLL.Lang.Types (makeTypeInfo, GenericValue(..), GenericList(..), GenericMultiValue(..), CompilerError, ADTDecl(..), TypeInfo(..))
import SPLL.Typing.RType (RType(..), Extent(..))
import Control.Monad.Random (evalRand, mkStdGen)
import SPLL.Examples
import SPLL.Validator (validateProgram)
import SPLL.Prelude (compile, letIn, var, frontEnd, typedStages, runProb, runInteg, runGen, uniform, constB, constF, (#+#), (#<#))
import SPLL.IntermediateRepresentation (VariantRefusal(..), firstAnyExceptIR, anyExceptCodegenRefusal, IRValue, genFun, lookupIREnv, IREnv(..), IRFunGroup(..), IRExpr(..), Distribution(..))
import SPLL.IR.PResult (pattern VProbDim)
import SPLL.CompilerConfig (CompilerConfig(..), defaultCompilerConfig)
import SPLL.IRCompiler (requireNoGenerateBacked, envToIRUnoptimized, symbolCdfMessage)
import SPLL.Typing.Typing (setPType)
import SPLL.Typing.PType (PType(..))
import SPLL.IRTypeCheck (CheckedIR, checkedEnv, pattern CheckedEnv)
import TestSupport (expectVariantRefused, partialReads)
import Data.Maybe (isJust, isNothing)
import SPLL.Typing.Infer (addTypeInfo)
import SPLL.Parser (tryParseProgram)
import SPLL.IR.ADT (anyCtorTestMessage, accessorMismatchMessage)
import SPLL.Typing.AlgebraicDataTypes (adtCdfMessage)
import qualified SPLL.CodeGenPyTorch
import SPLL.CodeGenPyTorch (pyMangle, pythonKeywords)
import SPLL.CodeGenJulia (juliaMangle, juliaKeywords)
import SPLL.ReservedNames (pythonReservedIdentifiers, juliaReservedIdentifiers)
import qualified SPLL.CodeGenJulia

import Control.Exception (try, evaluate, SomeException)
import Control.Monad (forM_)
import Data.List (isInfixOf, nub)
import Data.Either (isLeft)
import System.Timeout (timeout)
import Text.Megaparsec (errorBundlePretty)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, assertBool, assertEqual, assertFailure, Assertion)

rejectionTests :: TestTree
rejectionTests = testGroup "Rejection"
  [ validatorTests
  , sharedFieldNameTests
  , compileRejectsTests
  , queryTypeGuardTests
  , typeInferenceTests
  , anyCtorTestTests
  , accessorMismatchTests
  , adtCumulativeTests
  , symbolCumulativeTests
  , generateBackedTests
  , parameterEqualityConjunctTests
  , generateBackedReadNNSymbolTests
  , centralGenerateBackedGuardTests
  , generateBackedProjectionTests
  , refusedVariantTests
  , vAnyExceptCodegenTests
  , injectedWildcardArithmeticTests
  , eqSetWitnessTests
  , intractableComparisonTests
  , noGenerateSuppressedGeneratorTests
  , namedRandomClosureDeclTests
  , setWitnessNestedLetTests
  , setWitnessSharedLatentTests
  , setWitnessTransportTests
  , gatedContinuousFeedsFreshDrawTests
  , typeErrorDiagnosticTests
  , knownHeadArityTests
  , parseErrorLocationTests
  , neuralAnnotationTests
  , tensorTypeTests
  ]

-- ----------------------------------------------------------------------------
-- Validator stage
-- ----------------------------------------------------------------------------

-- A program with no 'main' entry point: not reachable via the invalid* family
-- (those all declare main), so it is constructed locally here.
noMainProg :: Program
noMainProg = Program [("notMain", uniform)] [] [] [] []

-- ANY is a marginal-query sentinel and must never appear in a source program.
anyInProgramProg :: Program
anyInProgramProg = Program [("main", Expr makeTypeInfo (Constant VAny))] [] [] [] []

-- Two PartitionPlan annotations for the same RType (Int) that disagree must be
-- rejected as a conflicting registration -- not reachable via the invalid* family,
-- so it is constructed locally here (see SPLL.Validator.validateWriteLogitsDecls).
writeLogitsCollisionProg :: Program
writeLogitsCollisionProg = Program [("main", constF 1.0)] [] []
  [ (TInt, MultiDiscretes [VInt 0, VInt 1])
  , (TInt, MultiDiscretes [VInt 0, VInt 1, VInt 2])
  ] []

-- An ADT constructor's auto-generated `is<Ctor>` predicate can spell the name
-- of an existing predefined function: `data X = Null | ...` generates
-- `isNull`, colliding with the predefined list-emptiness test. Left
-- unchecked, the predefined function silently won the slot and the ADT's own
-- test typechecked against list semantics instead (task
-- adt-accessor-name-collision-unchecked; the concrete example the task was
-- filed from).
adtCtorCollidesWithPredefinedProg :: Program
adtCtorCollidesWithPredefinedProg =
  Program [("main", constB True)] []
    [ADTDecl "X" [("Null", []), ("Other", [("v", TFloat)])] Nothing] [] []

-- Two different ADTs declaring the same constructor name: the second ADT's own
-- constructor of that name would be unreachable. (A shared *field* name is
-- rejected for the same reason -- see 'sharedFieldNameTests' below.)
adtCtorNameSharedAcrossAdtsProg :: Program
adtCtorNameSharedAcrossAdtsProg =
  Program [("main", constB True)] []
    [ADTDecl "A" [("Shared", [])] Nothing, ADTDecl "B" [("Shared", [])] Nothing] [] []

-- An ADT constructor whose generated name matches a user-defined top-level
-- function.
adtCtorCollidesWithUserFunctionProg :: Program
adtCtorCollidesWithUserFunctionProg =
  Program [("main", constB True), ("Foo", constB True)] []
    [ADTDecl "X" [("Foo", [])] Nothing] [] []

-- The reverse (source -> Symbol) neural declaration shape has been removed: it used to
-- name an external network (NN2) with no SPLL call site. Such a declaration must be
-- rejected at validation, pointing the user at the registry syntax ("neural writeLogits ::
-- T of M").
reversedNeuralShapeProg :: Program
reversedNeuralShapeProg = Program [("main", constB True)] [("ren", TArrow TBool TSymbol, Nothing)] [] [] []

-- A neural declaration whose type is not an arrow at all (nor the reversed-shape
-- arrow above): must be rejected at validation for the same reason -- neural
-- declarations must have the form (Symbol -> target). Previously this fell through
-- validateNeuralShape's catch-all (Right ()) and crashed later, deep in AutoNeural's
-- makeAutoNeural, instead of being rejected here.
malformedNeuralDeclProg :: Program
malformedNeuralDeclProg = Program [("main", constB True)] [("ren", TBool, Nothing)] [] [] []

-- Each entry: (case name, program, distinctive substring of the expected error).
-- The substring identifies *which* validation rule should fire, so we catch both
-- "should have been rejected but wasn't" and "rejected for the wrong reason".
validatorCases :: [(String, Program, String)]
validatorCases =
  [ ("missingDecl",      invalidMissingDecl,     "used without declaration")
  , ("missingInjF",      invalidMissingInjF,     "Cannot find InjF")
  , ("wrongArgCount",    invalidWrongArgCount,   "Wrong number of arguments")
  , ("duplicateDecl1",   invalidDuplicateDecl1,  "possibly declared multiple times")
  , ("duplicateDecl2",   invalidDuplicateDecl2,  "Shawdowing is not allowed")
  , ("duplicateDecl3",   invalidDuplicateDecl3,  "already a function name")
  , ("duplicateDecl4",   invalidDuplicateDecl4,  "Shawdowing is not allowed")
  , ("duplicateDecl5",   invalidDuplicateDecl5,  "already a function name")
  , ("reservedName",     invalidReservedName,    "already used by an InjF")
  , ("reservedName2",    invalidReservedName2,   "already used by an InjF")
  , ("noMain",           noMainProg,             "no 'main' function")
  , ("anyInProgram",     anyInProgramProg,       "ANY may not be used")
  , ("writeLogitsCollision", writeLogitsCollisionProg, "conflicting PartitionPlan annotations")
  , ("reversedNeuralShapeDecl", reversedNeuralShapeProg, "neural writeLogits")
  , ("malformedNeuralDecl", malformedNeuralDeclProg, "must have the form (input -> target)")
  , ("adtCtorCollidesWithPredefined", adtCtorCollidesWithPredefinedProg, "claimed by more than one declaration")
  , ("adtCtorNameSharedAcrossAdts", adtCtorNameSharedAcrossAdtsProg, "claimed by more than one declaration")
  , ("adtCtorCollidesWithUserFunction", adtCtorCollidesWithUserFunctionProg, "claimed by more than one declaration")
  ]

validatorTests :: TestTree
validatorTests = testGroup "Validator"
  [ testCase name $ case validateProgram prog of
      Right () -> assertFailure "Program validated even though it should be rejected"
      Left err -> assertBool
        ("Rejected, but for the wrong reason. Expected substring: " ++ show needle
          ++ "\nGot: " ++ err)
        (needle `isInfixOf` err)
  | (name, prog, needle) <- validatorCases ]

-- A field name declared by two constructors is rejected (task
-- adt-sibling-shared-field-accessor-unreachable). The runtimes emit exactly
-- one accessor per field name, guarded on a single owning constructor, so the
-- other constructor's values could be sampled but never scored: probability
-- mode threw on every one of them. The shape used to be accepted here, as a
-- positive control; the decision was to prohibit it instead of making the
-- accessor dispatch over several owners. The check is per *name*: whether the
-- two constructors belong to one ADT or two, and whether they share every
-- field or just one.
fieldSharedWithinAdtProg, fieldSharedAcrossAdtsProg, fieldPartlySharedProg :: Program
fieldSharedWithinAdtProg =
  Program [("main", constB True)] []
    [ADTDecl "T" [("A", [("v", TFloat)]), ("B", [("v", TFloat)])] Nothing] [] []
fieldSharedAcrossAdtsProg =
  Program [("main", constB True)] []
    [ADTDecl "A" [("MkA", [("v", TFloat)])] Nothing, ADTDecl "B" [("MkB", [("v", TFloat)])] Nothing] [] []
-- `A` and `B` share `w` but not `u`/`x`: only `w` may be named.
fieldPartlySharedProg =
  Program [("main", constB True)] []
    [ADTDecl "T" [("A", [("u", TFloat), ("w", TFloat)]), ("B", [("x", TFloat), ("w", TFloat)])] Nothing] [] []

-- The natural binary expression tree, exactly as the task's repro spelled it:
-- `B`'s fields used to be unreadable, so p(B L L) threw at query time. Its
-- renamed twin must still compile and score both operators.
siblingFieldsTreeSrc, siblingFieldsTreeRenamedSrc :: String
siblingFieldsTreeSrc = unlines
  [ "data T = L | A l::T, r::T | B l::T, r::T"
  , "genT = if Uniform < 0.6 then L else if Uniform < 0.5 then A genT genT else B genT genT"
  , "main = genT"
  ]
siblingFieldsTreeRenamedSrc = unlines
  [ "data T = L | A al::T, ar::T | B bl::T, br::T"
  , "genT = if Uniform < 0.6 then L else if Uniform < 0.5 then A genT genT else B genT genT"
  , "main = genT"
  ]

sharedFieldNameTests :: TestTree
sharedFieldNameTests = testGroup "SharedFieldName"
  [ testCase "a field name shared by two constructors of one ADT is rejected, naming both" $
      expectCollision fieldSharedWithinAdtProg "v" ["'A'", "'B'"]
  , testCase "a field name shared by constructors of two different ADTs is rejected, naming both" $
      expectCollision fieldSharedAcrossAdtsProg "v" ["'MkA' of data A", "'MkB' of data B"]
  , testCase "a partial overlap is rejected, naming only the shared field" $
      case validateProgram fieldPartlySharedProg of
        Right () -> assertFailure "a partially shared field name validated"
        Left err -> do
          assertBool ("does not name the shared field: " ++ err) ("the name 'w'" `isInfixOf` err)
          assertBool ("names an unshared field: " ++ err)
            (not (any (`isInfixOf` err) ["'u'", "'x'"]))
  , testCase "compile refuses the binary-tree repro rather than crashing at query time" $
      withParsed siblingFieldsTreeSrc $ \prog ->
        case compile defaultCompilerConfig prog of
          Right _  -> assertFailure "the shared-field tree ADT compiled"
          Left err -> assertBool ("rejected, but not for the shared field: " ++ show err)
                                 ("claimed by more than one declaration" `isInfixOf` show err)
  , testCase "per-constructor field names score every constructor (the required spelling)" $
      withParsed siblingFieldsTreeRenamedSrc $ \prog ->
        forM_ ["A", "B"] $ \c -> do
          let q = VADT c [VADT "L" [], VADT "L" []]
          res <- forced (runProb defaultCompilerConfig prog [] q)
          case (res, runProb defaultCompilerConfig prog [] q) of
            (Left e, _) -> assertFailure ("p(" ++ c ++ " L L) failed: " ++ show e)
            (_, Right (VProbDim p d)) -> do
              -- 0.4 (not L) * 0.5 (this operator) * 0.6 * 0.6 (two L leaves)
              assertBool ("p(" ++ c ++ " L L) = " ++ show p ++ ", expected 0.072")
                         (abs (p - 0.072) < 1e-9)
              assertEqual "dim" 0 d
            (_, other) -> assertFailure ("unexpected result: " ++ show other)
  ]
  where
    expectCollision prog name owners = case validateProgram prog of
      Right () -> assertFailure "a shared field name validated"
      Left err -> do
        assertBool ("not the name-collision refusal: " ++ err)
                   (("the name '" ++ name ++ "' is claimed by more than one declaration") `isInfixOf` err)
        forM_ owners $ \o ->
          assertBool ("the diagnostic does not name " ++ o ++ ": " ++ err) (o `isInfixOf` err)

-- ----------------------------------------------------------------------------
-- Compile stage: the public entry point must propagate the rejection as a Left.
-- ----------------------------------------------------------------------------

compileRejectsTests :: TestTree
compileRejectsTests = testGroup "CompileRejects"
  [ testCase name $
      assertBool "compile should return Left for an invalid program"
        (isLeft (compile defaultCompilerConfig prog))
  | (name, prog, _) <- validatorCases ]

-- ----------------------------------------------------------------------------
-- Type-inference stage: well-formed (passes the validator) but ill-typed.
-- ----------------------------------------------------------------------------

-- plus on two Bools: structurally fine (plus is a known 2-ary InjF) so the
-- validator accepts it, but RType inference rejects the class-constraint.
boolPlusBoolProg :: Program
boolPlusBoolProg = Program [("main", constB True #+# constB False)] [] [] [] []

typeInferenceCases :: [(String, Program)]
typeInferenceCases =
  [ ("boolPlusBool", boolPlusBoolProg)
  ]

typeInferenceTests :: TestTree
typeInferenceTests = testGroup "TypeInference"
  [ testCase name $ case addTypeInfo prog of
      Left _  -> return ()
      Right _ -> assertFailure "Ill-typed program was accepted by type inference"
  | (name, prog) <- typeInferenceCases ]

-- ----------------------------------------------------------------------------
-- Query-type guard: a query value whose type does not match the program's return
-- type (e.g. p(0.5) against a Bool-returning program) must fail with a clear
-- diagnostic rather than a silent bogus number (guard folded away by the
-- optimizer) or a deep "not a boolean" panic. The guard is emitted into the IR
-- (IRConformsTo) and evaluated by the interpreter, so the failure surfaces as a
-- thrown error we catch here. --noTypeCheck (checkQueryType=False) removes it.
-- ----------------------------------------------------------------------------

-- main = Uniform < 0.5 : a Bool-returning program. Symmetric threshold so that,
-- without the guard, the optimizer would fold the sample check away and return a
-- plausible-but-meaningless 0.5 -- the silent case the guard is meant to catch.
boolProg :: Program
boolProg = Program [("main", uniform #<# constF 0.5)] [] [] [] []

-- Fully forces the query result, propagating any error thrown by the guard.
forced :: (Show e, Show a) => Either e a -> IO (Either SomeException Int)
forced = try . evaluate . length . show

-- | The refusal text for a compile that is expected to fail, whichever channel
-- carries it: 'Nothing' means it did not fail at all.
--
-- 'requireNoGenerateBacked' used to refuse by throwing and now returns a
-- 'Left CompilerError' (task compiler-throws-instead-of-returning-left,
-- defect 2). The groups below that assert on a refusal's *text* care that the
-- refusal happens and that it says what is wrong -- not which mechanism
-- carries it -- so they read it through here and keep working across that
-- change. Where the channel itself is the point (TestInternals'
-- 'expectMarginalRefusal', which distinguishes a data-dependent runtime
-- refusal from a compile-time rejection), the test still pins the channel.
refusal :: (Show e, Show a) => Either e a -> IO (Maybe String)
refusal (Left e)  = return (Just (show e))
refusal (Right v) = do
  r <- try (evaluate (length (show v))) :: IO (Either SomeException Int)
  return $ case r of
    Left ex -> Just (show ex)
    Right _ -> Nothing

queryTypeGuardTests :: TestTree
queryTypeGuardTests = testGroup "QueryTypeGuard"
  [ testCase "p() rejects a float query against a Bool program" $ do
      res <- forced (runProb defaultCompilerConfig boolProg [] (VFloat 0.5))
      case res of
        Left e  -> assertBool ("expected conformance diagnostic, got: " ++ show e)
                              ("does not conform to return type TBool" `isInfixOf` show e)
        Right _ -> assertFailure "float query against a Bool program was silently accepted"
  , testCase "cdf() rejects a float query against a Bool program" $ do
      res <- forced (runInteg defaultCompilerConfig boolProg [] (VFloat 0.5))
      case res of
        Left e  -> assertBool ("expected conformance diagnostic, got: " ++ show e)
                              ("does not conform to return type TBool" `isInfixOf` show e)
        Right _ -> assertFailure "float cdf query against a Bool program was silently accepted"
  , testCase "p(Nothing) is rejected on a program that does not return a Maybe" $ do
      -- Nothing is Left (), task no-partial-functions-maybe-helpers. The message
      -- is what the CLI prints, so it carries no Haskell call stack.
      res <- forced (runProb defaultCompilerConfig boolProg [] (VEither (Left VUnit)))
      case res of
        Left e  -> do
          assertBool ("expected conformance diagnostic, got: " ++ show e)
                     ("does not conform to return type TBool" `isInfixOf` show e)
          assertBool ("the diagnostic carries a call stack: " ++ show e) (not ("CallStack" `isInfixOf` show e))
        Right _ -> assertFailure "p(Nothing) against a Bool program was silently accepted"
  , testCase "p() accepts a well-typed Bool query" $ do
      res <- forced (runProb defaultCompilerConfig boolProg [] (VBool True))
      case res of
        Left e  -> assertFailure ("well-typed Bool query was rejected: " ++ show e)
        Right _ -> return ()
  , testCase "--noTypeCheck disables the guard" $ do
      let conf = defaultCompilerConfig { checkQueryType = False }
      res <- forced (runProb conf boolProg [] (VFloat 0.5))
      case res of
        Left e  -> assertBool ("guard should be off, but a conformance error was raised: " ++ show e)
                              (not ("does not conform" `isInfixOf` show e))
        Right _ -> return ()
  ]


-- ----------------------------------------------------------------------------
-- Constructor test on a marginal wildcard. A hole has no constructor, so both
-- answers are wrong; the two scalar backends used to answer False (silently
-- deleting that branch's mass) while the interpreter crashed, so the same
-- program gave different numbers depending on where it ran (task
-- is-ctor-on-any-slot-diverges-across-backends). All three must now refuse with
-- the same message.
--
-- The runtime half can only be pinned on the interpreter: the failing shape
-- needs a neural ADT latent, and neural programs are filtered out of the Julia
-- and Python query groups (End2EndTesting.nonNeuralsQueries). The other two
-- backends are pinned at the codegen level instead -- that the emitted
-- predicate carries the refusal and does not fall through to a bare
-- isinstance/isa. Batched mode is out of scope: pythonLibBatched.py has no
-- isAny at all, because batched mode has no marginal-wildcard representation.
-- ----------------------------------------------------------------------------

-- A neural ADT latent observed through a non-point-invertible test (isRed), so
-- the reconstruction carries a hole in the colour slot and the compiled code
-- reaches isRed(ANY).
--
-- The second slot is an affine image of a continuous leaf because that is what
-- keeps this program on the point-inversion path the test is about. With a
-- discrete second slot (@f :: Bool@, observed as @f o@) the plan-guided engine
-- answers the whole tuple exactly since task
-- plan-path-coverage-for-over-budget-bodies, and never tests a hole. Since task
-- scene-rebuild-with-float-leaf-loses-probability it also transports the
-- observation through a monotone chain at the observed position (@f o + 1.0@),
-- so the scale is a non-literal deterministic operand: the plan engine declines
-- a product whose direction it cannot read statically, and point inversion
-- does not mind.
anyCtorProgSrc :: String
anyCtorProgSrc = unlines
  [ "data Color = Red | Green | Blue"
  , "data Obj = Mk c :: Color, f :: Float"
  , "neural readObj :: (Symbol -> Obj)"
  , "main sym = draw o = readObj sym in (if isRed (c o) then 0 else 1, f o * (1.0 + 1.0))"
  ]

-- A constructor named after a Python keyword. Emitting it verbatim produced
-- @class None:@, a SyntaxError (task
-- codegen-adt-name-collides-with-target-keyword); the backends now mangle it.
-- The corpus (test/cases/data-structures/adtKeywordNames*) pins that the emitted code runs; what
-- it cannot pin is the invariant below -- that mangling the *identifier* leaves
-- the *diagnostic* still naming what the user wrote, so all three backends and
-- the interpreter keep saying the same words.
keywordCtorProgSrc :: String
keywordCtorProgSrc = unlines
  [ "data Flag = None | Some end::Float"
  , "main = if Uniform < 0.3 then None else Some Uniform"
  ]

-- A plain two-constructor ADT: enough to pin what the backends emit for
-- is<Ctor>, which does not depend on the rest of the program.
adtCodegenProgSrc :: String
adtCodegenProgSrc = unlines
  [ "data Coin = Heads | Tails"
  , "main = isHeads (if Uniform < 0.3 then Heads else Tails)"
  ]

withParsed :: String -> (Program -> IO ()) -> IO ()
withParsed src k = case tryParseProgram "" src of
  Left err -> assertFailure ("test program failed to parse: " ++ show err)
  Right p  -> k p

anyCtorTestTests :: TestTree
anyCtorTestTests = testGroup "AnyConstructorTest"
  [ testCase "interpreter refuses a constructor test on an ANY slot" $
      withParsed anyCtorProgSrc $ \prog -> do
        let conf = defaultCompilerConfig { noIntegrate = True }
            args = [VTuple (VInt 2) (constructVList [ VFloat v | v <- [0.5, 0.3, 0.2, 0.4, 0.6] ])]
        res <- forced (runProb conf prog args (VTuple (VInt 0) (VFloat 1.5)))
        case res of
          Left e  -> assertBool ("expected the ANY constructor-test refusal, got: " ++ show e)
                                (anyCtorTestMessage "Red" `isInfixOf` show e)
          Right _ -> assertFailure
            "a constructor test on an ANY slot silently produced a number"
  , testCase "emitted Python refuses rather than answering False" $
      withParsed adtCodegenProgSrc $ \prog ->
        case compile defaultCompilerConfig prog of
          Left err -> assertFailure ("compile failed: " ++ show err)
          Right env -> do
            let src = unlines (SPLL.CodeGenPyTorch.generateFunctions True env)
            assertBool "emitted isHeads carries no ANY refusal"
                       (anyCtorTestMessage "Heads" `isInfixOf` src)
  , testCase "emitted Julia refuses rather than answering False" $
      withParsed adtCodegenProgSrc $ \prog ->
        case compile defaultCompilerConfig prog of
          Left err -> assertFailure ("compile failed: " ++ show err)
          Right env -> do
            let src = unlines (SPLL.CodeGenJulia.generateFunctions env)
            assertBool "emitted isHeads carries no ANY refusal"
                       (anyCtorTestMessage "Heads" `isInfixOf` src)
  , testCase "a keyword constructor is mangled in Python identifiers but not in its diagnostic" $
      withParsed keywordCtorProgSrc $ \prog ->
        case compile defaultCompilerConfig prog of
          Left err -> assertFailure ("compile failed: " ++ show err)
          Right env -> do
            let src = unlines (SPLL.CodeGenPyTorch.generateFunctions True env)
            assertBool "Python identifier for constructor None was not mangled"
                       ("class None_(ADTValue):" `isInfixOf` src)
            assertBool "a bare `class None(...)` survived; the emitted file cannot parse"
                       (not ("class None(" `isInfixOf` src))
            -- The refusal must still quote the source name, or Python says
            -- isNone_ where the interpreter says isNone.
            assertBool "the ANY refusal names the mangled identifier instead of the source constructor"
                       (anyCtorTestMessage "None" `isInfixOf` src)
  , testCase "a keyword field is mangled in Julia identifiers" $
      withParsed keywordCtorProgSrc $ \prog ->
        case compile defaultCompilerConfig prog of
          Left err -> assertFailure ("compile failed: " ++ show err)
          Right env -> do
            let src = unlines (SPLL.CodeGenJulia.generateFunctions env)
            -- `end` closes the struct; unmangled, the module was mis-parsed
            -- rather than rejected at the offending token.
            assertBool "the field accessor was not emitted under a mangled name"
                       ("function end_(x" `isInfixOf` src)
            assertBool "an unmangled `end` accessor is still emitted"
                       (not ("function end(x" `isInfixOf` src))
  , testCase "mangling a keyword does not collide with a name already spelled that way" $ do
      -- The naive rule (mangle exact keywords only) sends the distinct source
      -- names None and None_ both to None_, emitting two `class None_:` where
      -- the second silently shadows the first. Escaping the whole
      -- keyword-plus-underscores family keeps the map injective.
      assertBool "None and None_ collapse onto one Python identifier"
                 (pyMangle "None" /= pyMangle "None_")
      assertBool "end and end_ collapse onto one Julia identifier"
                 (juliaMangle "end" /= juliaMangle "end_")
      assertBool "the escape does not shift a name that needs no mangling"
                 (pyMangle "Some" == "Some" && juliaMangle "fld" == "fld")
      -- Injectivity over the family the escape exists for. Mangling is
      -- deliberately *not* idempotent here: re-mangling shifts one more
      -- underscore along, which is what keeps the members apart.
      assertBool "the keyword-plus-underscores family is not mangled injectively"
                 (length (nub (map pyMangle ["None", "None_", "None__"])) == 3)
      -- No output is itself a keyword, so nothing needs a second round.
      assertBool "a mangled name is still a Python keyword"
                 (not (any ((`elem` pythonKeywords) . pyMangle) pythonKeywords))
      assertBool "a mangled name is still a Julia keyword"
                 (not (any ((`elem` juliaKeywords) . juliaMangle) juliaKeywords))
  , testCase "a runtime-library or builtin name is mangled, and injectively" $ do
      -- Task python-runtime-name-shadowing: the escaped set grew from the
      -- keywords to every name the emitted module already has in scope.
      assertEqual "Python: runtime function" "randn_" (pyMangle "randn")
      assertEqual "Python: math re-export" "pi_" (pyMangle "pi")
      assertEqual "Python: builtin" "len_" (pyMangle "len")
      assertEqual "Julia: Base function emitted code calls" "randn_" (juliaMangle "randn")
      assertEqual "Julia: Base function rank-1 tensor heads call" "collect_" (juliaMangle "collect")
      assertEqual "Julia: juliaLib export" "head_" (juliaMangle "head")
      assertEqual "Python: family shifts along" ["randn_", "randn__", "randn___"]
                  (map pyMangle ["randn", "randn_", "randn__"])
      -- No image of a reserved name is itself reserved.
      assertBool "a mangled Python name is still reserved"
                 (not (any ((`elem` pythonReservedIdentifiers) . pyMangle) pythonReservedIdentifiers))
      assertBool "a mangled Julia name is still reserved"
                 (not (any ((`elem` juliaReservedIdentifiers) . juliaMangle) juliaReservedIdentifiers))
  , testCase "a constructor whose derived test is reserved is mangled" $ do
      -- Task adt-constructor-name-shadows-runtime: a constructor Any derived
      -- isAny, which the emitted module defined over the runtime's wildcard
      -- test, and Base redefined Julia's Base module.
      assertEqual "Python: derives isAny" "Any_" (pyMangle "Any")
      assertEqual "Python: derives isPossible" "Possible_" (pyMangle "Possible")
      assertEqual "Julia: derives isAny" "Any_" (juliaMangle "Any")
      assertEqual "Julia: module name" "Base_" (juliaMangle "Base")
      assertEqual "Python: family shifts along" ["Any_", "Any__"] (map pyMangle ["Any", "Any_"])
      assertEqual "a lowercase name derives nothing (isclose is reserved)" "close" (juliaMangle "close")
      -- The class, not the instances: no capitalised name derives a test that
      -- is reserved once the name is mangled.
      let derivedStillReserved mangle reserved =
            [ c | ('i':'s':c@(h:_)) <- reserved, isUpper h
                , ("is" ++ mangle c) `elem` reserved ]
      assertEqual "Python: a mangled constructor still derives a reserved test" []
                  (derivedStillReserved pyMangle pythonReservedIdentifiers)
      assertEqual "Julia: a mangled constructor still derives a reserved test" []
                  (derivedStillReserved juliaMangle juliaReservedIdentifiers)
  , testCase "a collision mangling cannot see is refused, not silently emitted" $
      -- Residue of the name-local design: pyMangle sees one name at a time, so
      -- a field named isNone_ colliding with constructor None's derived
      -- predicate is invisible to it. 'adtIdentifierRenaming' has the whole
      -- declaration set and refuses.
      withParsed collidingNamesProgSrc $ \prog -> do
        res <- forced (Right (compileToPython prog) :: Either String String)
        case res of
          Left e  -> assertBool ("expected the mangling-collision refusal, got: " ++ show e)
                                ("mangling collided" `isInfixOf` show e)
          Right _ -> assertFailure
            "two ADT identifiers were emitted under one name instead of being refused"
  ]

-- A field whose name is what constructor @None@'s predicate mangles to. The two
-- are distinct in the source and indistinguishable in the output.
collidingNamesProgSrc :: String
collidingNamesProgSrc = unlines
  [ "data T = None | Mk isNone_::Float"
  , "main = Mk Uniform"
  ]

compileToPython :: Program -> String
compileToPython prog = case compile defaultCompilerConfig prog of
  Left err  -> error ("compile failed: " ++ show err)
  Right env -> unlines (SPLL.CodeGenPyTorch.generateFunctions True env)


-- ----------------------------------------------------------------------------
-- cdf() on an ADT-valued program. An ADT is an unordered sum, so there is no
-- order for a cumulative distribution to integrate along; the compiler refuses
-- rather than inventing one out of declaration order (task
-- adt-valued-query-corpus-sweep, the "cdf" axis -- pin the refusal, do not
-- silently omit it). The corpus cannot express this: a .tst cdf row asserts a
-- number, and this query has none.
--
-- p() on the same program is unaffected and stays covered by the corpus
-- (test/cases/data-structures/recursiveAdtMultiCtor and friends); the third case here guards
-- against the refusal creeping from the cumulative path onto the point one.
-- ----------------------------------------------------------------------------

-- A two-constructor recursive ADT returned directly by main -- the smallest
-- program whose query type is a TADT.
adtValuedProgSrc :: String
adtValuedProgSrc = unlines
  [ "data DTree = Leaf | Node l::DTree, r::DTree"
  , "genT = if Uniform < 0.6 then Leaf else Node genT genT"
  , "main = genT"
  ]

-- ----------------------------------------------------------------------------
-- cdf() over a Symbol (task symbol-selected-by-helper-crashes-cdf-compile)
--
-- A Symbol has no order, like an ADT. But a Symbol-valued node is routine
-- where an ADT-valued program is not: a helper that picks a board image by
-- index gets an integrate variant like every other function. Building that
-- variant used to hit 'compareValueExpr''s catch-all 'error' and crash the
-- whole compile, though main's own CDF is over an ordered type.
-- ----------------------------------------------------------------------------

symbolByHelperSrc :: String
symbolByHelperSrc = unlines
  [ "neural see :: (Symbol -> Bool)"
  , "neural pick :: (Symbol -> Int) of [0, 1]"
  , "main p board = draw s = pick p in draw t = (case nth s board of { Just img -> see img; Nothing -> False }) in (s, t)"
  , "nth k xs = case xs of { [] -> Nothing; h : t -> if k == 0 then Just h else nth (k - 1) t }"
  ]

-- There is no Symbol literal and no signature syntax, so a Symbol type is only
-- ever learnt from a neural input: main returns pick's own input. (A bare
-- @if Uniform < 0.25 then a else b@ stays polymorphic and never reaches the
-- TSymbol case.)
symbolValuedProgSrc :: String
symbolValuedProgSrc = unlines
  [ "neural pick :: (Symbol -> Int) of [0, 1]"
  , "main p = if pick p == 0 then p else p"
  ]

-- A literal mock-network input (MockNN's @(2, [logits])@ form). It stands in
-- for a Symbol handle, so the query-type guard, which would reject a tuple as
-- a Symbol query, is off for these queries.
symbolCfg :: CompilerConfig
symbolCfg = defaultCompilerConfig { checkQueryType = False }

symbolArg :: IRValue
symbolArg = VTuple (VInt 2) (VList (ListCont (VFloat 0.25) (ListCont (VFloat 0.75) EmptyList)))

symbolCumulativeTests :: TestTree
symbolCumulativeTests = testGroup "SymbolCumulative"
  [ testCase "a Symbol-returning helper does not crash the compile" $
      withParsed symbolByHelperSrc $ \prog -> do
        res <- forced (compile defaultCompilerConfig prog)
        case res of
          Left e  -> assertFailure ("compile crashed: " ++ show e)
          Right _ -> assertBool "compile returned Left"
                       (either (const False) (const True) (compile defaultCompilerConfig prog))
  , testCase "cdf() on a Symbol-valued program refuses with a diagnostic" $
      withParsed symbolValuedProgSrc $ \prog -> do
        res <- forced (runInteg symbolCfg prog [symbolArg] symbolArg)
        case res of
          Left e  -> assertBool ("expected the Symbol-cdf refusal, got: " ++ show e)
                                (symbolCdfMessage `isInfixOf` show e)
          Right _ -> assertFailure
            "cdf() on a Symbol-valued program produced a number; a Symbol has no order to integrate along"
  , testCase "p() on the same program is unaffected" $
      withParsed symbolValuedProgSrc $ \prog ->
        case runProb symbolCfg prog [symbolArg] symbolArg of
          Left e  -> assertFailure ("point query on a Symbol-valued program was rejected: " ++ show e)
          Right (VProbDim pr _) -> assertBool ("expected P(main = p) = 1, got " ++ show pr) (abs (pr - 1) < 1e-9)
          Right v -> assertFailure ("expected a (prob, dim) result, got " ++ show v)
  ]

-- ----------------------------------------------------------------------------
-- Field accessor applied to the wrong constructor
-- ----------------------------------------------------------------------------

-- `color` is a field of `Obj` only, so `color Nil` is undefined -- yet it
-- typechecks, because the accessor's RType is `TADT "Object" -> TFloat` and
-- `Nil` is an `Object`. The type system is not being changed (see
-- 'accessorMismatchMessage'); what is pinned here is that all four runtimes
-- fail the same way, and say what went wrong.
accessorMismatchProgSrc :: String
accessorMismatchProgSrc = unlines
  [ "data Object = Nil | Obj color::Float"
  , "main = color Nil"
  ]

accessorMismatchTests :: TestTree
accessorMismatchTests = testGroup "AccessorMismatch"
  [ testCase "the interpreter names the accessor and its owning constructor" $
      withParsed accessorMismatchProgSrc $ \prog -> do
        res <- forced (runProb defaultCompilerConfig prog [] (VFloat 0.5))
        case res of
          Left e  -> assertBool ("expected the accessor-mismatch refusal, got: " ++ show e)
                                (accessorMismatchMessage "color" "Obj" `isInfixOf` show e)
          Right _ -> assertFailure
            "reading a field off the wrong constructor silently produced a number"
  , testCase "the refusal names both the accessor and the constructor it belongs to" $ do
      let msg = accessorMismatchMessage "color" "Obj"
      assertBool "the diagnostic does not name the accessor" ("color" `isInfixOf` msg)
      assertBool "the diagnostic does not name the owning constructor" ("Obj" `isInfixOf` msg)
  , testCase "emitted Python guards the accessor rather than raising AttributeError" $
      withParsed accessorMismatchProgSrc $ \prog ->
        case compile defaultCompilerConfig prog of
          Left err -> assertFailure ("compile failed: " ++ show err)
          Right env -> do
            let src = unlines (SPLL.CodeGenPyTorch.generateFunctions True env)
            assertBool "emitted color() carries no constructor guard"
                       ("if not isinstance(x, Obj): throw(" `isInfixOf` src)
            assertBool "emitted color() carries no accessor-mismatch diagnostic"
                       (accessorMismatchMessage "color" "Obj" `isInfixOf` src)
  , testCase "emitted Julia guards the accessor rather than relying on MethodError" $
      withParsed accessorMismatchProgSrc $ \prog ->
        case compile defaultCompilerConfig prog of
          Left err -> assertFailure ("compile failed: " ++ show err)
          Right env -> do
            let src = unlines (SPLL.CodeGenJulia.generateFunctions env)
            assertBool "emitted color() carries no constructor guard"
                       ("if !(x isa Obj) throw(" `isInfixOf` src)
            assertBool "emitted color() carries no accessor-mismatch diagnostic"
                       (accessorMismatchMessage "color" "Obj" `isInfixOf` src)
  ]

adtCumulativeTests :: TestTree
adtCumulativeTests = testGroup "AdtCumulative"
  [ testCase "cdf() refuses an ADT-valued program with a diagnostic" $
      withParsed adtValuedProgSrc $ \prog -> do
        res <- refusal (runInteg defaultCompilerConfig prog [] (VADT "Leaf" []))
        case res of
          Just e  -> assertBool ("expected the ADT-cdf refusal, got: " ++ e)
                                (adtCdfMessage "DTree" `isInfixOf` e)
          Nothing -> assertFailure
            "cdf() on an ADT-valued program produced a number; an ADT has no order to integrate along"
  , testCase "an ADT-valued program has no integrate variant, with the cdf reason recorded" $
      withParsed adtValuedProgSrc $ \prog ->
        case compile defaultCompilerConfig prog of
          Left err -> assertFailure ("compile failed: " ++ show err)
          Right (CheckedEnv (IREnv groups _ _)) -> case filter ((== "main") . groupName) groups of
            (g : _) -> do
              assertBool "integrate variant was compiled" (isNothing (integFun g))
              assertBool "refusal reason not recorded"
                (any (\(l, r) -> l == "integ" && adtCdfMessage "DTree" `isInfixOf` refusalReason r)
                     (refusedVariants g))
              assertBool "probability variant lost" (isJust (probFun g))
            [] -> assertFailure "no main group"
  , testCase "the refusal names the ADT, not a generic placeholder" $
      assertBool "adtCdfMessage does not mention the type it was given"
                 ("DTree" `isInfixOf` adtCdfMessage "DTree")
  , testCase "p() on the same program is unaffected" $
      withParsed adtValuedProgSrc $ \prog -> do
        res <- forced (runProb defaultCompilerConfig prog [] (VADT "Leaf" []))
        case res of
          Left e  -> assertFailure ("point query on an ADT-valued program was rejected: " ++ show e)
          Right _ -> return ()
  ]

-- ----------------------------------------------------------------------------
-- Generate-backed inference: 'toIREnumerate' compiles an enumerated conditional's
-- operands forward, which measures the query correctly only while they are
-- deterministic given the enumerated latents. A branch that is not -- an
-- unbounded self-recursive call with no decreasing argument -- used to compile
-- to `main.generate() == sample`, a "probability" that returns a different
-- number on every call with the same query value, with no crash and no
-- diagnostic on the Python and Julia backends. It must be refused instead: NeST
-- does exact inference (task self-recursive-prob-nondeterministic-fallback).
-- ----------------------------------------------------------------------------

-- "resample both grammars and try again if they disagree". Terminates almost
-- surely under sampling (the recursion is geometric in the disagreement
-- probability) but has no static bound, unlike dice.ppl's `x + (-1.0)`.
selfRecursiveAgreeSrc :: String
selfRecursiveAgreeSrc = unlines
  [ "data Sym = A | B"
  , "genA = if Uniform < 0.7 then A else B"
  , "genB = if Uniform < 0.4 then A else B"
  , "main = draw a = genA in"
  , "       draw b = genB in"
  , "       if a == b then a else main"
  ]

-- The same enumeration with a constant else branch: deterministic given the
-- enumerated latents, so the forward-and-compare premise holds and it must
-- still compile. Guards the refusal against firing on the shape it was
-- written to leave alone.
enumeratedConstantElseSrc :: String
enumeratedConstantElseSrc = unlines
  [ "data Sym = A | B"
  , "genA = if Uniform < 0.7 then A else B"
  , "genB = if Uniform < 0.4 then A else B"
  , "main = draw a = genA in"
  , "       draw b = genB in"
  , "       if a == b then a else A"
  ]

-- The recursion reaches back through a helper rather than naming @main@
-- directly, and the enumeration is a single latent rather than the agreement
-- shape, so this reaches 'toIREnumerate''s own equations and not the agreement
-- fusion's arm check. A fresh draw under an enumeration is otherwise handed to
-- the ordinary inference rules (task enum-let-latent-gates-fresh-draw); a draw
-- through a function on a call cycle must not be, since its probability call
-- re-enters this same enumeration with an unchanged argument.
recursiveHelperSrc :: String
recursiveHelperSrc = unlines
  [ "data Sym = A | B"
  , "genA = if Uniform < 0.7 then A else B"
  , "retry x = if x then main else main"
  , "main = draw a = genA in"
  , "       if a == A then a else retry True"
  ]

-- Mutual recursion through a helper (task neural-read-mutual-recursion-refused):
-- @pick@ re-enters itself through @other@. When the chain changes the counter
-- (@other (n - 1)@), each probability function measures a different
-- invocation and the program compiles; when every call passes its parameter
-- along unchanged (@other n@), @pick_prob@ would re-enter its own enumeration,
-- and that stays refused.
mutualDecreasingSrc :: String
mutualDecreasingSrc = unlines
  [ "data Sym = A | B"
  , "genA = if Uniform < 0.7 then A else B"
  , "pick n = draw a = genA in if a == A then a else (if n == 0 then B else other (n - 1))"
  , "other m = pick m"
  , "main = pick 2"
  ]

mutualUnchangedSrc :: String
mutualUnchangedSrc = unlines
  [ "data Sym = A | B"
  , "genA = if Uniform < 0.7 then A else B"
  , "pick n = draw a = genA in if a == A then a else (if n == 0 then B else other n)"
  , "other m = pick m"
  , "main = pick 2"
  ]

-- A fresh soft guard conjoined with an equality between a parameter and a
-- neural read (task uniform-conjunct-with-param-equality-refused, the shape
-- the llm-decoding-operator-stack experiment needs). The equality had no
-- DiscreteValues tag, since the parameter lists no values, so the `and` found
-- no rule and the program was generate-only. The plain-parameter twin is the
-- corpus program conditionals/uniformConjunctParamEquality; this one stays out
-- of the corpus because the neural corpus harness passes only Symbol
-- arguments, not a plain Float and Int beside one.
paramEqualityNeuralSrc :: String
paramEqualityNeuralSrc = unlines
  [ "neural lmAnti :: (Symbol -> Int) of [0, 1, 2, 3, 4]"
  , "main ctxC cut t = draw c = lmAnti ctxC in (Uniform < cut) && (t == c)"
  ]

parameterEqualityConjunctTests :: TestTree
parameterEqualityConjunctTests = testGroup "ParameterEqualityConjunct"
  [ testCase "a soft guard conjoined with an equality against a neural read gets probability" $
      withParsed paramEqualityNeuralSrc $ \prog -> do
        let logits = VTuple (VInt 2) (VList (foldr (ListCont . VFloat) EmptyList [0.1, 0.2, 0.3, 0.25, 0.15]))
            at cut t x = runProb symbolCfg prog [logits, VFloat cut, VInt t] (VBool x)
            -- p(True | cut, t) = cut * P(lmAnti ctxC = t)
            rows = [ (0.5, 1, True, 0.1), (0.4, 3, True, 0.1), (0.5, 2, False, 0.85) ]
        forM_ rows $ \(cut, t, x, want) -> case at cut t x of
          Right (VProbDim pr 0) -> assertBool ("cut = " ++ show cut ++ ", t = " ++ show t ++ ", x = " ++ show x
                                               ++ ": expected " ++ show want ++ ", got " ++ show pr)
                                     (abs (pr - want) < 1e-9)
          Right v -> assertFailure ("expected a mass, got " ++ show v)
          Left e -> assertFailure ("refused: " ++ show e)
  ]

generateBackedTests :: TestTree
generateBackedTests = testGroup "GenerateBackedInference"
  -- The refusal is an absent probability variant with a recorded reason
  -- (task static-refusals-become-absent-variants): the query answers 'Left'
  -- naming it, and generate still compiles.
  [ testCase "unbounded recursion through a helper is still refused, naming the helper" $
      withParsed recursiveHelperSrc $ \prog -> do
        res <- forcedProb prog (VADT "A" [])
        case res of
          Right (Left e) -> assertBool ("expected the generate-backed refusal naming retry_gen, got: " ++ e)
                                ("generate-backed fallback" `isInfixOf` e && "retry_gen" `isInfixOf` e)
          Left ex -> assertFailure ("the refusal crashed instead of being recorded: " ++ show ex)
          Right (Right _) -> assertFailure
            "a probability function re-entering its own enumeration was accepted"
  , testCase "mutual recursion with every argument passed unchanged is refused" $
      withParsed mutualUnchangedSrc $ \prog -> do
        res <- forcedProb prog (VADT "B" [])
        case res of
          Right (Left e) -> assertBool ("expected the generate-backed refusal naming other_gen, got: " ++ e)
                                ("generate-backed fallback" `isInfixOf` e && "other_gen" `isInfixOf` e)
          Left ex -> assertFailure ("the refusal crashed instead of being recorded: " ++ show ex)
          Right (Right _) -> assertFailure
            "a probability function re-entering its own enumeration through a helper was accepted"
  , testCase "mutual recursion that changes an argument on the cycle is measured" $
      withParsed mutualDecreasingSrc $ \prog -> do
        res <- forcedProb prog (VADT "B" [])
        case res of
          -- B needs three misses of genA: 0.3^3.
          Right (Right (VProbDim pr _)) -> assertBool ("expected p(B) = 0.027, got " ++ show pr)
                                              (abs (pr - 0.027) < 1e-9)
          Right (Right v) -> assertFailure ("expected a probability, got " ++ show v)
          Right (Left e) -> assertFailure ("a mutual recursion with a changed argument was refused: " ++ e)
          Left ex -> assertFailure ("compilation crashed: " ++ show ex)
  , testCase "unbounded self-recursion in an enumerated branch is refused" $
      withParsed selfRecursiveAgreeSrc $ \prog -> do
        res <- forcedProb prog (VADT "A" [])
        case res of
          Right (Left e) -> assertBool ("expected the generate-backed refusal, got: " ++ e)
                                ("generate-backed fallback" `isInfixOf` e)
          Left ex -> assertFailure ("the refusal crashed instead of being recorded: " ++ show ex)
          Right (Right _) -> assertFailure
            "a probability function that draws fresh randomness on every call was accepted"
  , testCase "the refusal names the generator it would have called" $
      withParsed selfRecursiveAgreeSrc $ \prog -> do
        res <- forcedProb prog (VADT "A" [])
        assertBool "the refusal does not name main_gen, so it does not say what is wrong"
                   (either (const False) (either ("main_gen" `isInfixOf`) (const False)) res)
  , testCase "the refused shape keeps its generate function" $
      withParsed selfRecursiveAgreeSrc $ \prog ->
        assertBool "generate was taken down with the refused probability variant"
          (either (const False) (isJust . genFun . lookupIREnv "main") (compile defaultCompilerConfig prog))
  , testCase "a deterministic else branch under the same enumeration still compiles" $
      withParsed enumeratedConstantElseSrc $ \prog -> do
        res <- forced (runProb defaultCompilerConfig prog [] (VADT "A" []))
        case res of
          Left e  -> assertFailure ("a deterministic enumerated branch was refused: " ++ show e)
          Right _ -> return ()
  ]

-- ----------------------------------------------------------------------------
-- A random 'Symbol' argument to 'ReadNN': the two 'toIRGenerate' calls in the
-- 'ReadNN' inference equation and in 'toIRNormalParams' have no guard that
-- their argument is 'Deterministic', so 'readMNist(if Uniform < 0.5 then s
-- else t)' used to compile a probability function that drew the coin *inside*
-- the compiled body -- a different network input, and hence a different
-- number, on every call with the same query (task
-- readnn-random-symbol-generate-backed). That was first caught by the central
-- generate-backed guard (task central-generate-backed-prob-body-guard).
--
-- Since task tensor-type-shaped-neural-inputs it is caught one stage earlier:
-- 'ModalityInfer' types a read of a random, unwitnessed input sample-only
-- ('Bottom'), so no probability or integrate function is compiled at all and
-- generate survives. This group pins that verdict; the central guard's own
-- message, which this program used to be the only route to, is pinned
-- white-box by 'centralGenerateBackedGuardTests'.
-- ----------------------------------------------------------------------------

-- The symbol argument to readMNist is itself the result of a coin flip
-- between the two program parameters.
readNNRandomSymbolSrc :: String
readNNRandomSymbolSrc = unlines
  [ "neural readMNist :: (Symbol -> Int) of [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]"
  , "main s t = readMNist(if Uniform < 0.5 then s else t) ++ 1"
  ]

-- Not affected: the symbol argument is a bound parameter with no random
-- choice above it, so the guard must not fire here.
readNNDeterministicSymbolSrc :: String
readNNDeterministicSymbolSrc = unlines
  [ "neural readMNist :: (Symbol -> Int) of [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]"
  , "main s = readMNist(s) ++ 1"
  ]

-- | Whether @main@ got a probability, an integrate and a generate function.
mainVariants :: Either CompilerError CheckedIR -> IO (Bool, Bool, Bool)
mainVariants (Left e) = assertFailure ("compile refused: " ++ e) >> return (False, False, False)
mainVariants (Right (CheckedEnv (IREnv groups _ _))) = case filter ((== "main") . groupName) groups of
  (g : _) -> return (isJust (probFun g), isJust (integFun g), isJust (genFun g))
  [] -> assertFailure "no main group" >> return (False, False, False)

-- These exercise 'compile' directly rather than 'runProb'/'runInteg': the
-- verdict is in which variants the 'IREnv' has, before any query value or
-- MockNN-formatted argument would be needed.
generateBackedReadNNSymbolTests :: TestTree
generateBackedReadNNSymbolTests = testGroup "GenerateBackedReadNNSymbol"
  -- This used to pin the variants' /absence/, the safe stand-in for "never
  -- sample which input to read" while no exact path existed. CalleeNormalize
  -- now distributes the read into the if's arms (task
  -- symbol-chosen-by-inline-coin-refused), so the variants exist and are the
  -- exact mixture; what is still pinned is that no inference body samples.
  [ testCase "a randomly-chosen Symbol argument to ReadNN gets an exact, non-sampling probability and integrate function" $
      withParsed readNNRandomSymbolSrc $ \prog -> do
        res <- forced (compile defaultCompilerConfig prog)
        case res of
          Left ex -> assertFailure ("compile crashed: " ++ show ex)
          Right _ -> return ()
        (hasProb, hasInteg, hasGen) <- mainVariants (compile defaultCompilerConfig prog)
        assertBool "a randomly-chosen Symbol argument lost its probability function" hasProb
        assertBool "a randomly-chosen Symbol argument lost its integrate function" hasInteg
        assertBool "generate was lost" hasGen
        case compile defaultCompilerConfig prog >>= requireNoGenerateBacked defaultCompilerConfig . checkedEnv of
          Left e  -> assertFailure ("an inference body samples which network input to read: " ++ e)
          Right _ -> return ()
  , testCase "a deterministic Symbol argument to ReadNN still compiles" $
      withParsed readNNDeterministicSymbolSrc $ \prog -> do
        res <- forced (compile defaultCompilerConfig prog)
        case res of
          Left e  -> assertFailure ("a bound, non-random Symbol argument was refused: " ++ show e)
          Right _ -> return ()
        (hasProb, _, _) <- mainVariants (compile defaultCompilerConfig prog)
        assertBool "a deterministic Symbol argument lost its probability function" hasProb
  ]

-- | A compiled environment whose @main@ probability and integrate bodies draw
-- a fresh 'IRUniform': what the central guard exists to refuse. Built by hand
-- because no source program is known to reach it any more (the last one, a
-- random 'ReadNN' input, is now distributed into exact per-arm reads -- see
-- above).
generateBackedEnv :: IREnv
generateBackedEnv = IREnv
  [ IRFunGroup { groupName = "main"
               , genFun = Just (IRSample IRUniform, "")
               , probFun = Just (IRLambda "sample" (IRSample IRUniform), "")
               , integFun = Just (IRLambda "sample" (IRSample IRUniform), "")
               , writeLogitsFun = Nothing, normalFun = Nothing
               , groupDoc = "", sampleDomain = Nothing
               , refusedVariants = [], maskVariantOf = Nothing } ]
  [] []

centralGenerateBackedGuardTests :: TestTree
centralGenerateBackedGuardTests = testGroup "CentralGenerateBackedGuard"
  [ testCase "a probability body that draws randomness is refused" $
      case requireNoGenerateBacked defaultCompilerConfig generateBackedEnv of
        Left e -> assertBool ("expected the central generate-backed refusal, got: " ++ e)
                             ("central-generate-backed-prob-body-guard" `isInfixOf` e)
        Right _ -> assertFailure "a generate-backed probability body was accepted"
  , testCase "the refusal names the offending functions and their randomness source" $
      assertBool "the refusal does not name main.prob, main.integ and IRUniform, so it does not say what is wrong"
        (either (\e -> "main.prob" `isInfixOf` e && "main.integ" `isInfixOf` e && "IRUniform" `isInfixOf` e)
                (const False)
                (requireNoGenerateBacked defaultCompilerConfig generateBackedEnv))
  , testCase "genuine randomness under --noGenerate keeps the generic message, not the flag-specific one" $
      case requireNoGenerateBacked noGenerateConf generateBackedEnv of
        Left e -> do
          assertBool ("expected the generic generate-backed refusal, got: " ++ e)
                     ("central-generate-backed-prob-body-guard" `isInfixOf` e)
          assertBool ("the --noGenerate-specific message fired for genuine randomness: " ++ e)
                     (not ("nogenerate-dangling-cross-function-generate-call" `isInfixOf` e))
        Right _ -> assertFailure "a generate-backed probability body was accepted under --noGenerate"
  , testCase "envToIRUnoptimized itself applies the guard (wiring, not just the check)" $ do
      -- No source program reaches the guard through 'compile' (every route is
      -- refused earlier, as a missing variant), so the typed program is
      -- tampered with: every node of @main = let x = Uniform in x@ is relabelled
      -- 'Deterministic', so the inference translator compiles the density as
      -- "equal to the forward value", and the forward value of Uniform
      -- samples. Deleting
      -- 'requireNoGenerateBacked' from 'envToIRUnoptimized' makes this Right.
      let prog = Program [("main", letIn "x" uniform (var "x"))] [] [] [] []
      case frontEnd defaultCompilerConfig prog >>= typedStages defaultCompilerConfig of
        Left e -> assertFailure ("typed stages failed: " ++ show e)
        Right (typed, fc, laws) -> do
          let tamper (n, ex) = (n, tMap (\e -> setPType (getTypeInfo e) Deterministic) ex)
              typed' = typed { functions = map tamper (functions typed) }
          case envToIRUnoptimized defaultCompilerConfig fc laws typed' of
            Left e -> assertBool ("expected the central generate-backed refusal, got: " ++ e)
                                 ("central-generate-backed-prob-body-guard" `isInfixOf` e)
            Right _ -> assertFailure "envToIRUnoptimized accepted a generate-backed probability body"
  ]

-- ----------------------------------------------------------------------------
-- 'fst'/'snd' discarding an intractable ('Bottom') sibling. ModalityInfer's
-- 'projFst'/'projSnd' are the only pType-*raising* constructs in the
-- language: 'fst (Uniform, Uniform * Uniform)' types 'Integrate' at the
-- projection even though the discarded second component is 'Bottom'.
-- 'toIRInference's "no probabilistic parameter" 'InjF' clauses used to test
-- this via 'countProbParams params == 0', which only counts the three
-- tractable rungs (Integrate/PNormal/PLogNormal) and so treated a 'Bottom'
-- sibling exactly like an absent one -- falling through to 'toIRGenerate'
-- and comparing a *fresh* random draw against the query sample: silently
-- wrong on every call, not a crash, on the Python and Julia backends (task
-- projection-discards-intractable-sibling-generate-backed). Both "count == k"
-- guards (0 and 1 probabilistic parameters) now additionally require every
-- parameter to be measurable (no 'Bottom' among them); a 'fst'/'snd' node
-- with a 'Bottom' sibling then matches no 'InjF' clause at all and falls to
-- 'toIRInference's own catch-all ("found no way to convert to IR"),
-- refusing the program at compile time instead of silently miscompiling it.
-- ----------------------------------------------------------------------------

fstBottomSiblingSrc :: String
fstBottomSiblingSrc = "main = fst (Uniform, Uniform * Uniform)"

sndBottomSiblingSrc :: String
sndBottomSiblingSrc = "main = snd (Uniform * Uniform, Uniform)"

-- Not affected: the discarded sibling is itself measurable (Normal), so
-- every parameter really is either Deterministic or tractable and the fixed
-- guard still fires.
fstNormalSiblingSrc :: String
fstNormalSiblingSrc = "main = fst (Uniform, Normal)"

-- Not affected for a different reason: here it is the *projected* side that
-- is Bottom, not the discarded sibling, so the whole 'fst' node's own pType
-- is Bottom (the meet) and ModalityInfer emits no probability function for
-- 'main' at all -- a clean, pre-existing "no compiled variant for this mode"
-- refusal, not the no-clause-matches crash the buggy predicate produced.
fstProjectedBottomSrc :: String
fstProjectedBottomSrc = "main = fst (Uniform * Uniform, Uniform)"

-- ----------------------------------------------------------------------------
-- Task static-refusals-become-absent-variants: an unsupported shape is an
-- absent variant with a recorded reason, never a compile-killing error, and a
-- caller of a refused variant is refused too rather than left calling a
-- function that is never written.
-- ----------------------------------------------------------------------------

-- 'f' is refused by the set-witness engine (sqrt is outside the monotone
-- transport table); 'main' is perfectly tractable apart from calling it.
-- The binding is of a call's random /leading/ argument: a @draw@ no engine
-- applies to is typed Bottom (task engine-applicability-as-data), and so is a
-- call binding its last argument (task named-callee-binding-not-floored, which
-- moved this fixture off @f u = g u Normal@), so 'f' would not be admitted at
-- all, while a leading argument's binding ('IRCompiler.leadingArgBinding') is
-- still admitted and refused (docs task
-- leading-argument-binding-not-floored).
refusedHelperSrc :: String
refusedHelperSrc = unlines
  [ "g x u = if sqrt x > u then 1.0 else 0.0"
  , "f u = g Normal u"
  , "main = if Uniform < 0.5 then f 0.5 else 3.0"
  ]

refusedVariantTests :: TestTree
refusedVariantTests = testGroup "RefusedVariant"
  [ testCase "a refused helper refuses its caller, naming the helper and its reason" $
      withParsed refusedHelperSrc $ \prog -> do
        let compiled = compile defaultCompilerConfig prog
        expectVariantRefused "f" "prob" setWitnessDiagnostic' compiled
        expectVariantRefused "main" "prob" "calls f_prob, the probability function of 'f'" compiled
        expectVariantRefused "main" "prob" setWitnessDiagnostic' compiled
  , testCase "the query reports the recorded reason" $
      withParsed refusedHelperSrc $ \prog -> do
        res <- forcedProb prog (VFloat 3.0)
        case res of
          Right (Left e) -> assertBool ("expected main's refusal naming f_prob, got: " ++ e)
                              ("NeST refused to compile it" `isInfixOf` e && "f_prob" `isInfixOf` e)
          Left ex -> assertFailure ("crashed: " ++ show ex)
          Right (Right v) -> assertFailure ("main answered " ++ show v ++ " through a refused helper")
  , testCase "a named callee's binding no engine applies to is Bottom, with the reason" $
      -- Task named-callee-binding-not-floored: the engines of the binding a
      -- call makes are asked at the call, so @g Normal@ (sqrt is outside the
      -- monotone transport table) is typed Bottom, as a @draw@ is, rather
      -- than admitted and refused at codegen.
      withParsed (unlines [ "g x = if sqrt x > 0.5 then 1.0 else 0.0", "main = g Normal" ]) $ \prog -> do
        let compiled = compile defaultCompilerConfig prog
        expectVariantRefused "main" "prob" "no inference engine applies to the parameter bound by the call of 'g'" compiled
        expectVariantRefused "main" "integ" "no inference engine applies to the parameter bound by the call of 'g'" compiled
        assertBool "generate went down with the refused variants"
          (either (const False) (isJust . genFun . lookupIREnv "main") compiled)
  , testCase "a draw-free helper applied to a closure parameter is not floored" $
      -- Task named-callee-floor-drops-recursive-walk-probability: @wrap acc@
      -- draws nothing fresh where @acc@ is a point, so the binding the
      -- recursive call makes needs no engine. It counted as random for
      -- calling a top-level declaration, floored the closure at the other
      -- arm's random @acc@, and the fixpoint left go and main generate-only.
      -- The Int-counting spelling, which batched mode does not take; the
      -- corpus holds the list walk (higher-order/namedCalleeInRecursiveArm).
      withParsed (unlines
          [ "wrap acc = acc + 1"
          , "go k acc = if k == 0 then acc == 1 else (draw t = (if Uniform < 0.3 then 0 else 1) in (if t == 0 then go (k - 1) (wrap acc) else go (k - 1) (acc + t + 1)))"
          , "main = go 1 0" ]) $ \prog -> case compile defaultCompilerConfig prog of
        Left e -> assertFailure ("compile refused outright: " ++ e)
        Right env -> forM_ ["go", "main"] $ \f -> do
          let g = lookupIREnv f env
          assertBool (f ++ " lost its probability variant") (isJust (probFun g))
          assertBool (f ++ " lost its integrate variant") (isJust (integFun g))
  , testCase "generate survives on both the helper and its caller" $
      withParsed refusedHelperSrc $ \prog -> do
        let compiled = compile defaultCompilerConfig prog
        assertBool "generate went down with the refused variants"
          (either (const False) (\env -> all (isJust . genFun . (`lookupIREnv` env)) ["f", "main"]) compiled)
  , testCase "neither text backend references the refused f_prob" $
      withParsed refusedHelperSrc $ \prog -> case compile defaultCompilerConfig prog of
        Left e -> assertFailure ("compile refused outright: " ++ e)
        Right env -> do
          let py = unlines (SPLL.CodeGenPyTorch.generateFunctions True env)
              jl = unlines (SPLL.CodeGenJulia.generateFunctions env)
          assertBool "the Python module calls f's forward" (not ("f.forward" `isInfixOf` py || "f_prob" `isInfixOf` py))
          assertBool "the Julia module calls f_prob" (not ("f_prob" `isInfixOf` jl))
  , testCase "a neural pair read plus a Normal keeps generate (pipeline-coherence regression)" $
      -- The program that sank comparison-closed-form-verdict-for-plan-leaves'
      -- option 1: an eager refusal there took generate down with it.
      withParsed (unlines [ "neural readPair :: (Symbol -> (Float, Float))"
                          , "main sym = draw p = readPair sym in Normal + fst p" ]) $ \prog ->
        case compile defaultCompilerConfig prog of
          Left e -> assertFailure ("compile refused outright: " ++ e)
          Right env -> do
            assertBool "generate is missing" (isJust (genFun (lookupIREnv "main" env)))
            case runProb defaultCompilerConfig prog [VSymbol "a"] (VFloat 0.5) of
              Left e -> assertBool ("the probability refusal gives no reason: " ++ e) ("no compiled probability function" `isInfixOf` e)
              Right v -> assertFailure ("expected no probability function, got " ++ show v)
  , testCase "a bound turned around inside a value whose fields do not show is refused" $
      -- Task cdf-of-negatively-scaled-field-complements-the-sibling: a
      -- recursive function's result, and a draw read by two fields.
      forM_ [ unlines [ "f p = ((-0.5) * fst p, snd p + 1.0)"
                      , "rec n = if n == 0 then (Normal, Uniform) else (draw p = rec (n - 1) in f p)"
                      , "main = rec 4" ]
            , unlines [ "f p = ((-2.0) * fst p, (-1.0) * snd p)"
                      , "rec n = if n == 0 then (Normal, Uniform) else (draw p = rec (n - 1) in f p)"
                      , "main = rec 3" ]
            , unlines [ "f p = ((-2.0) * fst p, snd p + 1.0)"
                      , "mk z = (z, z + Uniform)"
                      , "main = draw p = mk Normal in f p" ] ] $ \src -> withParsed src $ \prog ->
        expectVariantRefused "main" "integ" "through a structured value a field of which is read with a decreasing step"
          (compile defaultCompilerConfig prog)
  , testCase "the same where the sign is known at run time only" $
      withParsed (unlines [ "f a p = (a * fst p, snd p + 1.0)"
                          , "rec n = if n == 0 then (Normal, Uniform) else (draw p = rec (n - 1) in f (case [-0.5, 0.5] of { h : _ -> h; [] -> 0.0 }) p)"
                          , "main = rec 1" ]) $ \prog -> do
        r <- forced (runInteg defaultCompilerConfig prog [] (VTuple (VFloat 0.05) (VFloat 1.3)))
        case r of
          Left ex -> assertBool ("another error: " ++ show ex) ("through a structured value a field of which is read with a decreasing step" `isInfixOf` show ex)
          Right _ -> assertFailure "a negative run-time factor was answered"
  , testCase "a cumulative query of a list-valued draw is refused, not folded as a list comparison" $
      -- Task optimizer-folds-comparison-on-lists (found by the admission
      -- oracle): the inverse of the (then partial) `head` handed the set-witness engine the interval
      -- (-inf, -5 : ANY] on the list, and the constant folder crashed
      -- comparing [-2] against it. An interval is a set of scalars; the
      -- structured CDF is refused, and generate survives.
      withParsed "main = (head ((\\v0 -> if v0 < -0.575 then [-2] else [4]) Normal)) < -5" $ \prog0 -> do
        let prog = partialReads prog0
        let compiled = compile defaultCompilerConfig prog
        expectVariantRefused "main" "integ" "set-valued witness construction failed for the binding of 'v0'" compiled
        assertBool "generate went down with the refused variants"
          (either (const False) (isJust . genFun . lookupIREnv "main") compiled)
  ]
  -- The leading argument's binding names a fresh variable for the parameter.
  where setWitnessDiagnostic' = "set-valued witness construction failed for the binding of"

generateBackedProjectionTests :: TestTree
generateBackedProjectionTests = testGroup "GenerateBackedProjection"
  [ testCase "fst discarding a Bottom sibling is refused, not generate-backed" $
      withParsed fstBottomSiblingSrc $ \prog -> do
        res <- forcedProb prog (VFloat 0.5)
        case res of
          Right (Left e) -> assertBool ("expected the no-clause-matches refusal, got: " ++ e)
                                ("found no way to convert to IR" `isInfixOf` e)
          Left ex -> assertFailure ("the refusal crashed instead of being recorded: " ++ show ex)
          Right (Right _) -> assertFailure
            "fst (Uniform, Uniform * Uniform) compiled to a probability function -- \
            \it must be refused, not silently generate-backed"
  , testCase "snd discarding a Bottom sibling is refused, not generate-backed" $
      withParsed sndBottomSiblingSrc $ \prog -> do
        res <- forcedProb prog (VFloat 0.5)
        case res of
          Right (Left e) -> assertBool ("expected the no-clause-matches refusal, got: " ++ e)
                                ("found no way to convert to IR" `isInfixOf` e)
          Left ex -> assertFailure ("the refusal crashed instead of being recorded: " ++ show ex)
          Right (Right _) -> assertFailure
            "snd (Uniform * Uniform, Uniform) compiled to a probability function -- \
            \it must be refused, not silently generate-backed"
  , testCase "fst over a tractable (Normal) sibling still compiles" $
      withParsed fstNormalSiblingSrc $ \prog -> do
        res <- forced (runProb defaultCompilerConfig prog [] (VFloat 0.5))
        case res of
          Left e  -> assertFailure ("fst (Uniform, Normal) was refused: " ++ show e)
          Right _ -> return ()
  , testCase "fst projecting the Bottom side is refused for intractability, not a clause-match crash" $
      -- Deliberately not routed through 'forced': that helper only tells crash
      -- from no-crash (both an ordinary Left and an ordinary Right show without
      -- throwing), and the point of this case is to tell apart two different
      -- *Left*s -- the pre-existing, graceful "no compiled variant" answer from
      -- the buggy no-clause-matches crash the other cases in this group pin.
      withParsed fstProjectedBottomSrc $ \prog ->
        case runProb defaultCompilerConfig prog [] (VFloat 0.5) of
          Left e  -> assertBool ("expected the ordinary Bottom/no-compiled-variant refusal, got: " ++ e)
                                ("has no compiled probability function" `isInfixOf` e)
          Right v -> assertFailure
            ("fst (Uniform * Uniform, Uniform) compiled to a probability function (" ++ show v
              ++ "), but the whole node is Bottom and should have none")
  , testCase "a projection out of a list with a continuous sibling is declined, not a clause-match crash" $
      -- Task toirinference-fallthrough-throws: the shrunk typed-fuzz draw.
      -- The modality engine used to claim a closed density for this @plus@
      -- (a finite-support over-claim on the list's outer summary), and
      -- toIRInference, which has no equation for it, hit its catch-all
      -- `error`. It must now be the ordinary Bottom-root refusal.
      withParsed "main = Normal + fst (head [(-4.159874869840349, [Uniform])])" $ \prog ->
        case runProb defaultCompilerConfig (partialReads prog) [] (VFloat 0.5) of
          Left e  -> assertBool ("expected the ordinary Bottom/no-compiled-variant refusal, got: " ++ e)
                                ("has no compiled probability function" `isInfixOf` e)
          Right v -> assertFailure
            ("the list-projection repro compiled to a probability function (" ++ show v
              ++ "), but it is Normal plus a continuous-support value and should have none")
  ]

-- ----------------------------------------------------------------------------
-- VAnyExcept codegen refusal. 'eqInv1'/'eqInv2' (the False-branch witness of an
-- == inverse) and the ADT is<Ctor> inverse materialise 'VAnyExcept' -- "any
-- value other than this one" -- a symbolic set with no runtime representation.
-- The optimizer normally consumes it before codegen; where it survives, the
-- two scalar text backends used to crash deep inside pyVal/juliaVal with an
-- internal IR variable name and a source line ("unknown pyVal for VAnyExcept
-- [...]"), while the interpreter answered the same program correctly. Both
-- scalar backends now refuse at compile time with a diagnostic naming the
-- construct instead (task vanyexcept-unrenderable-in-text-backends).
-- ----------------------------------------------------------------------------

-- Three lines, no neural network: a constructor test of a field (reached
-- through a list pattern and col) inverts to VAnyExcept on its False branch. The task's
-- original reproducer spelled the test `col o == Red`. Both
-- spellings once left the placeholder in the compiled IR; a point inversion
-- now declines a chain that holds it, and the set-witness engine answers the
-- complement (task point-inversion-vanyexcept-witness-crashes), so neither
-- does any more. The refusal stays as the codegen safety net, checked below
-- on an IR the placeholder is planted in.
vAnyExceptProgSrc :: String
vAnyExceptProgSrc = unlines
  [ "data Color = Red | Green"
  , "data Obj = Obj col :: Color"
  , "main = draw scene = [if Uniform < 0.5 then Obj Red else Obj Green] in case scene of { o : _ -> isRed (col o); [] -> False }"
  ]

-- | The original reproducer above, spelled with ==.
eqSetWitnessSrc :: String
eqSetWitnessSrc = unlines
  [ "data Color = Red | Green"
  , "data Obj = Obj col :: Color"
  , "main = draw scene = [if Uniform < 0.5 then Obj Red else Obj Green] in case scene of { o : _ -> col o == Red; [] -> False }"
  ]

-- | Both polarities of a reproducer answer 0.5 at dim 0, and its module
-- carries no placeholder.
answersBothPolarities :: String -> [TestTree]
answersBothPolarities src =
  [ testCase ("p(" ++ show b ++ ") answers 0.5") $
      withParsed src $ \prog ->
        case runProb defaultCompilerConfig prog [] (VBool b) of
          Right (VProbDim p 0) | abs (p - 0.5) < 1e-9 -> return ()
          other -> assertFailure ("expected (0.5, dim 0), got " ++ show other)
  | b <- [False, True] ] ++
  [ testCase "both text backends compile it" $
      withParsed src $ \prog ->
        case compile defaultCompilerConfig prog of
          Left err -> assertFailure ("compile failed: " ++ show err)
          Right env -> assertEqual "a VAnyExcept survived" Nothing (firstAnyExceptIR env)
  ]

eqSetWitnessTests :: TestTree
eqSetWitnessTests = testGroup "EqSetWitness" $
  answersBothPolarities eqSetWitnessSrc ++
  -- The shrunk program of Slow prop_Fuzz_BackendsAgree
  -- --quickcheck-replay=129863: the same == under `right`, its operand a
  -- mixture, beside a dead neural binding.
  [ testCase "the fuzz seed's program compiles to both text backends" $
      withParsed (unlines
        [ "neural nn :: (Symbol -> Bool)"
        , "main v0 = (\\v1 -> (\\v2 -> right (v2 == 0)) (if Uniform < 0.5 then 2 else 1)) (nn v0)" ]) $ \prog ->
        case compile defaultCompilerConfig prog of
          Left err -> assertFailure ("compile failed: " ++ show err)
          Right env -> assertEqual "a VAnyExcept survived" Nothing (firstAnyExceptIR env)
  ]

vAnyExceptCodegenTests :: TestTree
vAnyExceptCodegenTests = testGroup "VAnyExceptCodegenRefusal" $
  answersBothPolarities vAnyExceptProgSrc ++
  [ testCase ("the " ++ lang ++ " codegen refusal names VAnyExcept, not a value-rendering panic") $
      withParsed vAnyExceptProgSrc $ \prog ->
        case compile defaultCompilerConfig prog of
          Left err -> assertFailure ("compile failed: " ++ show err)
          Right (CheckedEnv (IREnv groups decls consts)) -> do
            let plant g = g { probFun = Just (IRConst (VAnyExcept [IRConst (VBool True)]), "") }
            case anyExceptCodegenRefusal lang (IREnv (map plant groups) decls consts) of
              Left msg -> assertBool ("diagnostic does not name VAnyExcept: " ++ msg)
                                      ("VAnyExcept" `isInfixOf` msg)
              Right () -> assertFailure "expected a VAnyExcept refusal, none was raised"
  | lang <- ["Python", "Julia"] ]

-- | A wildcard the inversion chain makes up itself (fst's inverse answers
-- @(s, ANY)@) and an arithmetic step then reads (task
-- fuzz-unconsumed-vanyexcept-reaches-codegen). The chain passes it on as an
-- unconstrained witness and says it read one, so the query is refused by
-- name -- at every optimisation level alike. Before, the interpreter took a
-- Normal density at ANY (both levels); with the wildcard only passed on, -O2
-- answered while -O0 evaluated @h + 1.0@ at ANY in the body and died.
--
-- The first field is a random 'Uniform': with the literal @0@ it was until
-- task dirac-law-point-lost-under-plus-or-helper, which made @fst@ of a pair
-- whose first field is a known point that point, so no inversion runs (the
-- last case below).
injectedWildcardArithmeticSrc :: String
injectedWildcardArithmeticSrc = "main = draw h = Normal in fst (Uniform, h + 1.0)\n"

injectedWildcardArithmeticTests :: TestTree
injectedWildcardArithmeticTests = testGroup "InjectedWildcardArithmetic" $
  [ testCase ("refused by name, not a type error, at -O" ++ show lvl) $
      withParsed injectedWildcardArithmeticSrc $ \prog -> do
        let res = runProb defaultCompilerConfig{optimizerLevel = lvl} prog [] (VFloat 0.5)
        outcome <- try (evaluate (length (show res)))
        case outcome of
          Right _ -> assertFailure ("expected a runtime refusal, got " ++ show res)
          Left (ex :: SomeException) -> do
            assertBool ("expected the unobserved-binding refusal, got: " ++ show ex)
              ("is unobserved" `isInfixOf` show ex)
            assertBool ("a type error leaked through: " ++ show ex)
              (not ("Type error" `isInfixOf` show ex))
  | lvl <- [0, 2] ] ++
  [ testCase ("a known point in the projected field is that point, at -O" ++ show lvl) $
      withParsed "main = draw h = Normal in fst (0, h + 1.0)\n" $ \prog ->
        case runProb defaultCompilerConfig{optimizerLevel = lvl} prog [] (VInt 0) of
          Right (VTuple (VFloat p) (VTuple (VInt 0) (VBool False))) | abs (p - 1.0) < 1e-9 -> return ()
          other -> assertFailure ("expected (1.0, dim 0), got " ++ show other)
  | lvl <- [0, 2 :: Int] ]

-- ----------------------------------------------------------------------------
-- Comparisons with no closed form (task
-- ircompiler-integrate-comparison-no-conversion-crash)
-- ----------------------------------------------------------------------------

-- Two operands that each own a CDF, whose *difference* has no closed form.
-- ModalityInfer used to call this pair integral-ready and type the comparison
-- 'Integrate'; IRCompiler, which has an equation only for a fixed bound, two
-- Gaussians, or two enumerable domains, then fell through to its catch-all
-- @error "found no way to convert to IR"@ -- a compiler crash on a well-typed
-- program, and the shape TestFuzz's typed generator kept rediscovering.
--
-- The fix is a typing verdict, not a codegen one: the comparison is
-- sampling-only, so the program keeps its generate function and a probability
-- query is declined by name.
intractableComparisonSrc :: String
intractableComparisonSrc = "main = Uniform > exp(Uniform)\n"

-- The Gaussian-difference case, which *is* closed-form ('normalDiffComparison').
-- The positive control: it guards the narrowing against over-refusing, which
-- would be just as wrong and much quieter.
gaussianComparisonSrc :: String
gaussianComparisonSrc = "main = Normal > Normal\n"

-- | Run a probability query, forcing it fully so a lazy 'error' surfaces here
-- rather than escaping the assertion. @Left@ is a crash, @Right@ the (declined
-- or answered) result -- a distinction the tests below turn on, since the whole
-- point is that this shape must reach the /declined/ side.
forcedProb :: Program -> IRValue -> IO (Either SomeException (Either CompilerError IRValue))
forcedProb prog x = do
  let res = runProb defaultCompilerConfig prog [] x
  outcome <- try (evaluate (length (show res)))
  return (fmap (const res) outcome)

intractableComparisonTests :: TestTree
intractableComparisonTests = testGroup "IntractableComparison"
  [ testCase "a comparison with no closed form is declined, not crashed" $
      withParsed intractableComparisonSrc $ \prog -> do
        res <- forcedProb prog (VBool True)
        case res of
          Left ex -> assertFailure
            ("the query crashed instead of being declined: " ++ show ex)
          Right (Left e) -> assertBool
            ("expected the missing-variant diagnostic, got: " ++ e)
            ("has no compiled probability function" `isInfixOf` e)
          Right (Right _) -> assertFailure
            "a comparison with no closed-form answer was accepted for probability mode"
  , testCase "the decline is not the found-no-way-to-convert crash" $
      -- Pins the *manner* of the refusal as well as its existence: this string
      -- is the IRCompiler catch-all, i.e. the bug itself.
      withParsed intractableComparisonSrc $ \prog -> do
        res <- forcedProb prog (VBool True)
        assertBool "the IRCompiler catch-all fired instead of a typing verdict"
                   (not ("found no way to convert to IR" `isInfixOf` show res))
  , testCase "the Gaussian-difference comparison is still accepted" $
      withParsed gaussianComparisonSrc $ \prog -> do
        res <- forcedProb prog (VBool True)
        case res of
          Left ex        -> assertFailure ("the closed-form comparison crashed: " ++ show ex)
          Right (Left e) -> assertFailure ("the closed-form comparison was refused: " ++ e)
          Right (Right _) -> return ()
  ]

-- ----------------------------------------------------------------------------
-- Task forward-chaining-named-function-returns-selected-lambda: a nullary
-- declaration whose value is a randomly selected closure, bound by a @draw@.
-- ForwardChaining's top-level equivalence clauses required every
-- function-typed declaration to be one lambda and panicked ("expected chain
-- name ast0 to be a Lambda"); it now gives such a declaration no equivalence,
-- as the bound-value branch already did. Whatever the compile then answers, it
-- answers without throwing. (The answer itself, p((2,3)) = p((4,6)) = 0.5, is
-- pinned as a known issue: test/cases/known-issues/sharedFunctionValueFromHelper.)
-- ----------------------------------------------------------------------------

namedRandomClosureDeclTests :: TestTree
namedRandomClosureDeclTests = testGroup "NamedRandomClosureDecl"
  [ testCase ("compiles without throwing: " ++ body) $
      withParsed (unlines [pickSrc, body]) $ \prog -> do
        res <- forced (compile defaultCompilerConfig prog)
        case res of
          Left ex -> assertFailure ("the compile threw instead of answering or refusing: " ++ show ex)
          Right _ -> return ()
  | body <- [ "main = draw h = pick in (h 1.0, h 2.0)"
            , "main = draw h = pick in h 1.0"
            , "main = draw h = pick in h Normal" ]
  ]
  where
    pickSrc = "pick = if Uniform < 0.5 then (\\x -> x + 1.0) else (\\x -> x * 3.0)"

-- ----------------------------------------------------------------------------
-- Task nogenerate-dangling-cross-function-generate-call: under --noGenerate,
-- every 'IRFunGroup''s genFun is Nothing regardless of whether that
-- function's own generate body would have been pure, so a probability body
-- calling another function's now-absent generator is caught by the same
-- central guard as genuine randomness ('generateBackedTests' /
-- 'generateBackedReadNNSymbolTests' above) -- correctly refused already, but
-- with the generic "draws randomness" message, which is misleading here: 'f'
-- is fully deterministic, and the only real defect is that --noGenerate
-- deleted a method 'main' still calls. 'requireNoGenerateBacked' now names
-- --noGenerate as the cause whenever every randomness source of every
-- offending function is exactly such a suppressed reference.
-- ----------------------------------------------------------------------------

-- 'f's only randomness is a query-independent addition; its generate body
-- would be pure if compiled, but --noGenerate deletes it anyway. Matches
-- test/cases/higher-order/hoTopLevel.ppl.
hoTopLevelSrc :: String
hoTopLevelSrc = unlines
  [ "f g = g 1.0"
  , "main = f (\\x -> Uniform + x)"
  ]

-- Not affected: no cross-function generator dependency at all, so the guard
-- (under either message) must not fire.
noCrossFunctionGenSrc :: String
noCrossFunctionGenSrc = "main = Uniform + 1.0"

noGenerateConf :: CompilerConfig
noGenerateConf = defaultCompilerConfig { noGenerate = True }

noGenerateSuppressedGeneratorTests :: TestTree
noGenerateSuppressedGeneratorTests = testGroup "NoGenerateSuppressedGenerator"
  [ testCase "a cross-function generate call suppressed by --noGenerate is still refused" $
      withParsed hoTopLevelSrc $ \prog -> do
        res <- refusal (compile noGenerateConf prog)
        case res of
          Just _  -> return ()
          Nothing -> assertFailure
            "main.prob calling f's now-absent generator was accepted under --noGenerate"
  , testCase "the refusal blames --noGenerate by name, not the generic randomness message" $
      withParsed hoTopLevelSrc $ \prog -> do
        res <- refusal (compile noGenerateConf prog)
        case res of
          Just e -> do
            assertBool ("expected the --noGenerate-specific refusal, got: " ++ e)
                       ("nogenerate-dangling-cross-function-generate-call" `isInfixOf` e)
            assertBool ("the misleading generic message leaked through: " ++ e)
                       (not ("central-generate-backed-prob-body-guard" `isInfixOf` e))
          Nothing -> assertFailure "expected a compile-time refusal"
  , testCase "the refusal names the suppressed function and the call sites reaching it" $
      withParsed hoTopLevelSrc $ \prog -> do
        res <- refusal (compile noGenerateConf prog)
        assertBool "the refusal does not name f, main.prob and main.integ"
                   (maybe False (\e -> "of f" `isInfixOf` e
                                    && "main.prob" `isInfixOf` e
                                    && "main.integ" `isInfixOf` e)
                          res)
  , testCase "a program with no cross-function generate dependency still compiles under --noGenerate" $
      withParsed noCrossFunctionGenSrc $ \prog ->
        case compile noGenerateConf prog of
          Left err -> assertFailure ("unaffected program was refused under --noGenerate: " ++ show err)
          Right _  -> return ()
  ]

-- ----------------------------------------------------------------------------
-- Task set-witness-nested-let-classifier: 'invertToWorlds' inverts THROUGH a
-- nested let (`Apply (Lambda y b) e`) in two stages -- body onto y, then the
-- right-hand side onto x with each y-set as target. The corpus
-- (test/cases/set-witness/setWitnessNestedLet*) pins the shapes that now compile; this
-- group pins the two shapes the case deliberately still refuses. The shared
-- occurrence refuses with the engine's existing diagnostic rather than a new
-- crash; the fresh-randomness one the engine still cannot invert, but its
-- affine Gaussian fallback answers it exactly.
-- ----------------------------------------------------------------------------

-- x occurs in BOTH the inner right-hand side and the inner body: x-sets from
-- `e` and y-sets from `b` would have to be mixed in one intersection.
nestedLetSharedOccurrenceSrc :: String
nestedLetSharedOccurrenceSrc =
  "main = draw x = Normal in draw y = x + 1.0 in if y > x then 1.0 else 0.0"

-- The inner right-hand side draws fresh randomness between the outer binding
-- and the comparison: 'transportDirect' finds no seeded inverse through the
-- second draw, exactly as it does not for the flattened `(x + Normal) > 0.0`.
-- Since task affine-gaussian-closure-lost-across-let-bindings, x is then
-- integrated out as an affine Gaussian form instead of refused: y ~ N(0, sqrt 2)
-- and the engine measures `y > 0` against that, P = 1/2 either way.
nestedLetFreshRandomnessSrc :: String
nestedLetFreshRandomnessSrc =
  "main = draw x = Normal in draw y = x + Normal in if y > 0.0 then 1.0 else 0.0"

-- Positive control from the task's probes: the same comparison one let-level
-- down compiles and agrees with its flattened twin (Phi(1)).
nestedLetShiftSrc :: String
nestedLetShiftSrc =
  "main = draw x = Normal in draw y = x + 1.0 in if y > 0.0 then 1.0 else 0.0"

-- | Task world-residual-factor-delegation (and cps-list-witness-construction-
-- failure's G1 soundness caveat): an x-free random condition is weighted by
-- its own polarity masses, which is only sound if its randomness is
-- independent of the bound value's. Here both read the enclosing draw @z@, so
-- the true density is 1 on (1, 1.5) and (11.5, 12), where the independent
-- weighting would answer 0.5 on (1, 2) and (11, 12).
sharedSourceConditionSrc :: String
sharedSourceConditionSrc =
  "main = draw z = Uniform in draw x = z + 1.0 in if z < 0.5 then x else x + 10.0"

-- | The answer for a @draw@ of @x@ no inference engine applies to: the
-- modality engine binds it sample-only, so the function is Bottom and its
-- probability variant absent, with that reason recorded (task
-- engine-applicability-as-data). A thrown exception would be a crash, and a
-- number a silent measure of what no engine measures.
assertNoEngine :: String -> Either SomeException (Either CompilerError IRValue) -> Assertion
assertNoEngine what res = case res of
  Right (Left e) -> assertBool
    ("expected the no-engine refusal for " ++ what ++ ", got: " ++ e)
    ("no inference engine applies to the binding of 'x'" `isInfixOf` e)
  Left ex -> assertFailure (what ++ " crashed instead of recording a refusal: " ++ show ex)
  Right (Right v) -> assertFailure (what ++ " was accepted and answered " ++ show v)

setWitnessNestedLetTests :: TestTree
setWitnessNestedLetTests = testGroup "SetWitnessNestedLet"
  [ testCase "x occurring in both the inner binding and its body is still refused" $
      -- No engine applies, so the binding is sample-only and the function
      -- Bottom (task engine-applicability-as-data), with the reason recorded.
      withParsed nestedLetSharedOccurrenceSrc $ \prog -> do
        res <- forcedProb prog (VFloat 1.0)
        assertNoEngine "a shared occurrence across the inner let" res
  , testCase "an inner binding drawing fresh randomness is marginalised, not refused" $
      withParsed nestedLetFreshRandomnessSrc $ \prog -> do
        res <- forcedProb prog (VFloat 1.0)
        case res of
          Left ex -> assertFailure ("the fresh-randomness nested let crashed: " ++ show ex)
          Right (Left e) -> assertFailure ("the fresh-randomness nested let was refused: " ++ e)
          Right (Right (VTuple (VFloat p) _)) ->
            assertBool ("expected P(y > 0) = 0.5, got " ++ show p) (abs (p - 0.5) < 1e-12)
          Right (Right v) -> assertFailure ("unexpected result shape: " ++ show v)
  , testCase "a random condition sharing an enclosing draw with the bound value is never weighted as independent" $
      withParsed sharedSourceConditionSrc $ \prog -> forM_ [(1.2, 1.0), (11.7, 1.0), (1.7, 0.0)] $ \(y, truth) -> do
        res <- forcedProb prog (VFloat y)
        case res of
          -- a refusal (either channel) is sound; today the outer binding refuses
          Left _ -> return ()
          Right (Left _) -> return ()
          Right (Right (VTuple (VFloat p) _)) ->
            assertBool ("p(" ++ show y ++ ") answered " ++ show p ++ ", true density " ++ show truth)
              (abs (p - truth) < 1e-9)
          Right (Right v) -> assertFailure ("unexpected result shape: " ++ show v)
  , testCase "the plain shifted nested let compiles and matches Phi(1)" $
      withParsed nestedLetShiftSrc $ \prog -> do
        res <- forcedProb prog (VFloat 1.0)
        case res of
          Left ex -> assertFailure ("the nested let crashed: " ++ show ex)
          Right (Left e) -> assertFailure ("the nested let was refused: " ++ e)
          Right (Right (VTuple (VFloat p) _)) ->
            assertBool ("expected Phi(1) = 0.8413, got " ++ show p) (abs (p - 0.8413447460685429) < 1e-4)
          Right (Right v) -> assertFailure ("unexpected result shape: " ++ show v)
  , testCase "an InjF step whose operands both read x is not inverted as one step" $
      -- Task set-witness-walk-stops-at-identity-injf-wrapper inverts a step
      -- over the ONE operand that reads x (setWitnessThroughStepAbs). With
      -- two, the step's inverse would have to recover both operands from
      -- one value, which it cannot; the refusal stays.
      withParsed stepTwoReadersSrc $ \prog -> do
        res <- forcedProb prog (VFloat 0.49)
        assertNoEngine "a product of two x-reading mixtures" res
  ]

stepTwoReadersSrc :: String
stepTwoReadersSrc =
  "main = draw x = Normal in (if x < 0.0 then 0.0 - x else x) * (if x < 0.0 then 0.0 - x else x)"

-- ----------------------------------------------------------------------------
-- A shared Gaussian latent: the joint affine engine (design affine-gaussian-forms M2)
-- ----------------------------------------------------------------------------

-- These pinned a defect for as long as nothing in the compiler represented a
-- bivariate Gaussian (task correlated-gaussian-let-shares-latent): first a
-- compile-time crash, then, after affine-form-as-law-certificate, a missing
-- variant ('JSharedLatent'). Design affine-gaussian-forms M2's joint affine
-- engine answers the first program for real: @(a, b)@ is bivariate normal
-- with covariance @[[2,1],[1,2]]@, so at the origin the density is the
-- correlated @1/(2*pi*sqrt 3) = 0.0918882@, never the decorrelated
-- @1/(4*pi) = 0.0795775@ a rewrite substituting @x@ at each use would give.
-- (The corpus pins the same number, @let-bindings/correlatedGaussianLetSharesLatent@.)
--
-- The second shares the sum itself: @(x + y, x + y)@ has the singular
-- covariance @[[2,2],[2,2]]@, a degenerate law the engine does not measure
-- (the rank is milestone M4). It must stay a recorded refusal, with generate
-- intact, rather than a number from a covariance it cannot invert.

-- Two sums over one latent. Both slots read the same @x@, correlating them.
sharedLatentTwoSumsSrc :: String
sharedLatentTwoSumsSrc =
  "main = draw x = Normal in draw a = x + Normal in draw b = x + Normal in (a, b)"

-- The same shape with the sum itself shared rather than the latent.
sharedLatentTwoUsesSrc :: String
sharedLatentTwoUsesSrc =
  "main = draw x = Normal in draw y = Normal in (x + y, x + y)"

setWitnessSharedLatentTests :: TestTree
setWitnessSharedLatentTests = testGroup "SetWitnessSharedLatent"
  [ testCase "two sums over one latent answer the correlated density, never the decorrelated one" $
      withParsed sharedLatentTwoSumsSrc $ \prog -> do
        res <- forcedProb prog (VTuple (VFloat 0.0) (VFloat 0.0))
        case res of
          Left ex -> assertFailure ("two sums over one latent crashed: " ++ show ex)
          Right (Left e) -> assertFailure ("two sums over one latent were refused: " ++ e)
          Right (Right (VTuple (VFloat p) (VTuple (VInt d) _))) -> do
            assertBool ("expected the correlated 1/(2 pi sqrt 3) = 0.0918882 at the origin, got " ++ show p
                        ++ (if abs (p - 1 / (4 * pi)) < 1e-6 then " -- the decorrelated answer" else ""))
              (abs (p - 1 / (2 * pi * sqrt 3)) < 1e-9)
            assertEqual "dimension of a bivariate density" 2 d
          Right (Right v) -> assertFailure ("unexpected result shape: " ++ show v)
  , testCase "two uses of one sum are a recorded refusal (singular covariance), never a number" $
      withParsed sharedLatentTwoUsesSrc $ \prog -> do
        res <- forcedProb prog (VTuple (VFloat 0.0) (VFloat 0.0))
        case res of
          Right (Left e) -> assertBool ("expected the singular-covariance refusal, got: " ++ e)
            ("has no compiled probability function" `isInfixOf` e && "singular covariance" `isInfixOf` e)
          Left ex -> assertFailure ("two uses of one sum crashed instead of recording a refusal: " ++ show ex)
          Right (Right v) -> assertFailure ("two uses of one sum were ACCEPTED, returning " ++ show v
                                            ++ " -- the covariance [[2,2],[2,2]] is singular")
  , testCase "generate survives the refused probability variant" $
      withParsed sharedLatentTwoUsesSrc $ \prog -> do
        let compiled = compile defaultCompilerConfig prog
        assertBool "the probability variant of a singular shared-latent tuple was compiled"
          (either (const False) (isNothing . probFun . lookupIREnv "main") compiled)
        assertBool "generate was taken down with the refused probability variant"
          (either (const False) (isJust . genFun . lookupIREnv "main") compiled)
  ]

-- Task set-witness-interval-partial-inverse: interval transport through a
-- monotone InjF chain covers exactly 'ForwardChaining.stepMonotonicity's
-- table. Anything else must be REFUSED -- never a silent number. Since task
-- engine-applicability-as-data the set-witness predicate sees that too, so no
-- engine applies and the binding is sample-only: the function is Bottom, with
-- the no-engine reason recorded. These pin the refusal for the InjFs outside the
-- table (sqrt/recip/sq: partial domain or non-monotone on the line) and for
-- mult by an operand without a static sign -- here a closed constant that
-- folds to zero, which orders no endpoints. A closed constant of known sign
-- (@0.0 - 2.0@) certifies since task piecewise-nonmonotone-transform-no-cdf
-- ('ForwardChaining.staticFloat'), and is answered below.
--
-- The arms read x again: a body reading x once, with no binder on the way,
-- is the in-place engine's (task dispatch-on-law-certificates), which
-- compiles @if sqrt Normal > 0.5 ...@ exactly as that spelling compiles
-- (wrongly for recip, docs-repo task recip-comparison-ignores-sign-change,
-- and for sq, sq-inverse-drops-nonpositive-preimages).
setWitnessTransportTests :: TestTree
setWitnessTransportTests = testGroup "SetWitnessTransport"
  [ refused "sqrt on the spine" "main = draw x = Normal in if sqrt x > 0.5 then x else 0.0 - x"
  , refused "recip on the spine" "main = draw x = Normal in if recip x > 0.5 then x else 0.0 - x"
  , refused "sq on the spine" "main = draw x = Normal in if sq x > 0.5 then x else 0.0 - x"
  , refused "mult by a closed constant folding to zero"
      "main = draw x = Normal in if (x * (2.0 - 2.0)) > 1.0 then x else 0.0 - x"
  , testCase "mult by a negative closed constant transports the interval, endpoints swapped" $
      -- x * (0.0 - 2.0) > 1.0 is x < -0.5: at -1.0 both arms reach it
      -- (x = -1 below -0.5, and -x = -1 at x = 1 above it), 2 phi(1).
      withParsed "main = draw x = Normal in if (x * (0.0 - 2.0)) > 1.0 then x else 0.0 - x" $ \prog -> do
        res <- forcedProb prog (VFloat (-1.0))
        case res of
          Right (Right (VTuple (VFloat p) (VTuple (VInt 1) _))) ->
            assertBool ("expected 2 phi(1) = 0.48394145, got " ++ show p) (abs (p - 0.48394145) < 1e-6)
          Left ex -> assertFailure ("crashed: " ++ show ex)
          Right r -> assertFailure ("unexpected answer: " ++ show r)
  , recipCdfRefused "a pair read twice" "g p = (recip (fst p), snd p)\nmain = g (Normal, Uniform)" pairAtHalf
  , recipCdfRefused "a drawn function's leading argument" "main = draw f = (\\y a -> recip y + a) in f Normal 2.0" (VFloat 0.5)
  , recipCdfRefused "a helper that also squares" "g y = sq (recip y)\nmain = g Normal" (VFloat 0.5)
  , recipCdfRefused "a helper that also takes a root" "g y = recip (sqrt y)\nmain = g Uniform" (VFloat 0.5)
  , testCase "nested calls of a helper of two recips: answered, and refused at once in batched code" $
      -- Batched code can only copy an operand, 2.4 times per nested recip: five
      -- calls took 13 s to compile.
      withParsed ("g y = recip (recip y + 0.5)\nmain = g (g (g (g (g Normal))))") $ \prog -> do
        let res = runInteg defaultCompilerConfig prog [] (VFloat 0.5)
        case res of
          Right (VTuple (VFloat p) _) -> assertBool ("expected 0.678172, got " ++ show p) (abs (p - 0.6781718735585035) < 1e-6)
          other -> assertFailure ("unexpected answer: " ++ show other)
        let inBatched = runInteg defaultCompilerConfig{batched = True} prog [] (VFloat 0.5)
        refusedB <- timeout 5000000 (evaluate (length (show inBatched)) >> return inBatched)
        case refusedB of
          Just (Left e) -> assertBool ("expected the batched refusal, got: " ++ e) ("too large for batched code" `isInfixOf` e)
          Just (Right v) -> assertFailure ("was accepted and answered " ++ show v)
          Nothing -> assertFailure "the batched compile took more than 5 s"
  , testCase "a CDF through recip of a value that may be -0 is refused in a helper" $
      -- 1 / (-1.5 * 0) is -inf, below every bound; the split counts it as +inf.
      withParsed "g w = recip ((-1.5) * w)\nmain = g (if Uniform < 0.4 then 0.0 else Uniform)" $ \prog ->
        case runInteg defaultCompilerConfig prog [] (VFloat 0.5) of
          Left e -> assertBool ("expected the -0 refusal, got: " ++ e) ("1 / -0 is -inf" `isInfixOf` e)
          Right r -> assertFailure ("was answered: " ++ show r)
  , testCase "a CDF through nested recips in a helper is refused at 0 where a value may be 0, and only there" $
      -- cdf(0.0) = 0.4: recip of the atom at 0 is infinite, and 1 / inf = 0
      -- (task cdf-of-recip-at-zero-drops-an-atom-at-infinity).
      withParsed "g y = recip (recip y + 0.5)\nmain = g (if Uniform < 0.4 then 0.0 else Uniform)" $ \prog -> do
        let at s = try (evaluate (length (show r)) >> return r) where r = runInteg defaultCompilerConfig prog [] (VFloat s)
        zero <- at 0.0
        case zero of
          Left ex -> assertBool ("expected the refusal at 0, got: " ++ show ex)
                       ("distribution of recip at 0" `isInfixOf` show (ex :: SomeException))
          Right r -> assertFailure ("was answered: " ++ show r)
        half <- at 0.5
        case half of
          Right (Right (VTuple (VFloat p) _)) -> assertBool ("expected 0.8, got " ++ show p) (abs (p - 0.8) < 1e-9)
          Left ex -> assertFailure ("crashed: " ++ show (ex :: SomeException))
          Right r -> assertFailure ("unexpected answer: " ++ show r)
  ]
  where
    -- Task recip-comparison-ignores-sign-change: point inversion transports a
    -- CDF bound as if recip were decreasing on the whole line, so it answered
    -- P(x >= 2) = 0.0228 for P(1/x <= 0.5) = 0.5228. Where the application
    -- can be compiled as its body, the node rule splits at the pole; a chain
    -- stepping through recip's inverse anywhere else is refused. So is a helper
    -- through sq or sqrt, whose own CDFs are wrong at some bounds (tasks
    -- sq-inverse-drops-nonpositive-preimages, sqrt-cdf-at-zero-is-complemented).
    pairAtHalf = VTuple (VFloat 0.5) (VFloat 0.5)
    recipCdfRefused what src at = testCase ("a CDF through recip in " ++ what ++ " is refused, not measured one-sided") $
      withParsed src $ \prog -> do
        let res = runInteg defaultCompilerConfig prog [] at
        outcome <- try (evaluate (length (show res)))
        case fmap (const res) outcome of
          Right (Left e) -> assertBool ("expected the recip refusal, got: " ++ e)
                              ("read through recip" `isInfixOf` e)
          Left ex -> assertFailure ("crashed instead of refusing: " ++ show (ex :: SomeException))
          Right (Right v) -> assertFailure ("was accepted and answered " ++ show v)
    refused what src = testCase (what ++ " is refused, not silently measured") $
      withParsed src $ \prog -> forcedProb prog (VFloat 1.0) >>= assertNoEngine what

-- ----------------------------------------------------------------------------
-- Task continuous-recursive-gate-witness-failure: a continuous let-bound value
-- that gates an if AND feeds a fresh draw inside an arm. Inside the arm the
-- value is a truncated law, not a Normal, and its sum with a fresh Normal has
-- no closed form any engine implements. ModalityInfer now types these Bottom
-- (the arms are inferred under the conditioned law: 'conditionEnv'), so the
-- probability variant is *absent* -- the graceful missing-variant answer --
-- instead of being compiled and crashing eagerly in the set-witness engine,
-- which used to take `generate` down with it.
-- ----------------------------------------------------------------------------

gatedFreshDrawSrc :: String
gatedFreshDrawSrc = "main = draw s = Normal in if s < 0.0 then s + Normal else 0.0"

gatedUnrolledSrc :: String
gatedUnrolledSrc =
  "main = draw s1 = 3.0 + Normal in if s1 < 0.0 then 0.0 else \
  \draw s2 = s1 + Normal in if s2 < 0.0 then 0.0 else \
  \draw s3 = s2 + Normal in if s3 < 0.0 then 0.0 else s3"

gatedRecursiveSrc :: String
gatedRecursiveSrc =
  "walk s = draw s2 = s + Normal in if s2 < 0.0 then s2 else walk s2\n\
  \main = walk 3.0"

-- Curried: the recursive declaration takes two parameters. Its outer lambda
-- node used to read Deterministic whatever the body was, so the variant gate
-- compiled a probability function for it regardless.
gatedCurriedRecursiveSrc :: String
gatedCurriedRecursiveSrc =
  "sim s k = draw s2 = s + k * Normal in if s2 < 0.0 then s2 else sim s2 k\n\
  \main = sim 3.0 1.0"

gatedContinuousFeedsFreshDrawTests :: TestTree
gatedContinuousFeedsFreshDrawTests = testGroup "GatedContinuousFeedsFreshDraw"
  [ declined "a gated variable plus a fresh Normal in an arm" gatedFreshDrawSrc
  , declined "three manually unrolled gated steps" gatedUnrolledSrc
  , declined "a self-recursive gated walk" gatedRecursiveSrc
  , declined "a curried self-recursive gated walk" gatedCurriedRecursiveSrc
  ]
  where
    declined what src = testGroup what
      [ testCase "probability is a missing variant, not a crash" $
          withParsed src $ \prog -> do
            res <- forcedProb prog (VFloat 0.5)
            case res of
              Left ex -> assertFailure (what ++ " crashed the compiler: " ++ show ex)
              Right (Left e) -> assertBool
                ("expected the missing-variant answer, got: " ++ e)
                ("has no compiled probability function" `isInfixOf` e)
              Right (Right v) -> assertFailure
                (what ++ " compiled to a probability function (" ++ show v ++ ")")
      , testCase "the program still compiles (generate survives)" $
          withParsed src $ \prog -> do
            res <- forced (compile defaultCompilerConfig prog)
            case res of
              Left ex -> assertFailure ("compile crashed: " ++ show ex)
              Right _ -> return ()
      ]

-- ----------------------------------------------------------------------------
-- Task opaque-user-facing-errors: a type error is reported the way GHC reports
-- one -- a source position, the two types in the vocabulary the user writes,
-- and a context chain naming what they wrote -- rather than as a raw
-- @UnificationFail@ constructor followed by 88 lines of solver dump.
--
-- These pin the *shape* of the message, not its exact wording, because the
-- renderer is a general mechanism rather than a table of per-program strings:
-- what must not regress is that the position, both type names and the
-- originating construct are present, and that no machine-generated binder
-- reaches the user.
-- ----------------------------------------------------------------------------

-- The CLEVR shape the task was filed for: `:` destructures built-in lists, but
-- `Scene` is an ADT, so the built-in head/tail the pattern desugars to cannot
-- apply.
consPatternOnADTSrc :: String
consPatternOnADTSrc = unlines
  [ "data Color  = Red | Blue"
  , "data Object = Object color::Color"
  , "data Scene  = List hd::Object, tl::Scene depth 10"
  , "neural extractCLEVR :: (Symbol -> Scene)"
  , "main symbol = case extractCLEVR symbol of { h : t -> color h == Red; [] -> False }"
  ]

-- A cons pattern against a tuple, where the failing constraint is the
-- desugared head/tail InjF itself -- so the message additionally names the
-- pattern the user wrote rather than the binder the parser generated for it.
consPatternOnTupleSrc :: String
consPatternOnTupleSrc = "main = case (1.0, 2.0) of { h : t -> h; [] -> 0.0 }"

-- | The rejection message for an ill-typed program.
-- A real source name is passed, not "", because the position is rendered
-- through Megaparsec's 'sourcePosPretty' -- an empty name yields a bare
-- "5:27" and would not exercise the file:line:col shape a user actually sees.
typeErrorFor :: String -> IO String
typeErrorFor src = case tryParseProgram "prog.spll" src of
  Left err -> assertFailure ("test program failed to parse: " ++ show err)
  Right p  -> case addTypeInfo p of
    Right _ -> assertFailure "ill-typed program was accepted by type inference"
    Left e  -> return e

typeErrorDiagnosticTests :: TestTree
typeErrorDiagnosticTests = testGroup "TypeErrorDiagnostic"
  [ testCase "names both types in the user's own vocabulary" $ do
      msg <- typeErrorFor consPatternOnADTSrc
      assertBool ("expected the ADT's name in: " ++ msg) ("Scene" `isInfixOf` msg)
      assertBool ("expected list-of-Object written as [Object] in: " ++ msg)
        ("[Object]" `isInfixOf` msg)
      assertBool ("solver constructor names leaked into: " ++ msg)
        (not ("ListOf" `isInfixOf` msg) && not ("TADT" `isInfixOf` msg))

  , testCase "carries a source position" $ do
      msg <- typeErrorFor consPatternOnADTSrc
      -- The repro's only type error is on line 5.
      assertBool ("expected a file:line:col position in: " ++ msg)
        ("prog.spll:5:" `isInfixOf` msg)

  , testCase "never shows the binder the cons desugaring generated" $ do
      forM_ [consPatternOnADTSrc, consPatternOnTupleSrc] $ \src -> do
        msg <- typeErrorFor src
        assertBool ("a generated binder reached the user: " ++ msg)
          (not ("p_d" `isInfixOf` msg))

  , testCase "a failure inside a desugaring names the pattern, not the desugaring" $ do
      msg <- typeErrorFor consPatternOnTupleSrc
      assertBool ("expected the source pattern to be named in: " ++ msg)
        ("h : t" `isInfixOf` msg)

  , testCase "the solver dump is not in the default message" $ do
      msg <- typeErrorFor consPatternOnADTSrc
      assertBool ("the constraint dump is still being shown by default: " ++ msg)
        (not ("constraints = " `isInfixOf` msg))
      assertBool ("the message is still enormous (" ++ show (length (lines msg)) ++ " lines)")
        (length (lines msg) <= 10)

  , testCase "names the source of both sides, not just the failing constraint's" $ do
      -- Task type-error-blames-one-side-only: 'Scene' comes from the neural
      -- read at 5:20, '[Object]' from the cons pattern at 5:45. The pattern's
      -- constraints do not fail themselves; they bind the variable the read's
      -- constraint later meets, so the second site is the binder's origin.
      msg <- typeErrorFor consPatternOnADTSrc
      assertBool ("expected the neural read's position 5:20 in: " ++ msg)
        ("prog.spll:5:20" `isInfixOf` msg)
      assertBool ("expected the cons pattern's position 5:45 in: " ++ msg)
        ("prog.spll:5:45" `isInfixOf` msg)
      assertBool ("expected the cons pattern to be named in: " ++ msg)
        ("h : t" `isInfixOf` msg)

  , testCase "the mechanism is general, not keyed to the cons-pattern shape" $ do
      -- An unrelated ill-typed program must gain the same context chain.
      msg <- typeErrorFor "g x = x + 1.0\nmain = g True"
      assertBool ("expected both type names in: " ++ msg)
        ("Float" `isInfixOf` msg && "Bool" `isInfixOf` msg)
      assertBool ("expected a file:line:col position in: " ++ msg)
        ("prog.spll:2:" `isInfixOf` msg)
      assertBool ("expected a context chain in: " ++ msg) ("In " `isInfixOf` msg)
  ]

-- ----------------------------------------------------------------------------
-- Parser: arity of heads the parser treats specially
-- ----------------------------------------------------------------------------

-- A head that names a built-in operator function (multF, negate, ...), an InjF,
-- or an ADT-derived constructor/projector is not first-class: the parser
-- builds its node from exactly its arity's arguments. A mismatch used to be
-- reported by a 'fail' that the surrounding backtracking discarded, so the
-- author got "unexpected ... / expecting end of input" at an unrelated position
-- (or, for the operator functions, an uncaught `error` crashing the compiler).
-- It must be reported at the head, naming the arity (task
-- parser-injf-overapplication-error).

sceneADTs :: String
sceneADTs = unlines
  [ "data Color  = Red | Blue"
  , "data Object = Null | Object color::Color"
  , "data Scene  = List hd::Object, tl::Scene | Empty depth 10"
  , ""
  ]

-- | The rendered parse error for a program that must be rejected by the parser.
-- Forcing the rendering catches a crash hidden in a lazily built message.
parseErrorFor :: String -> IO String
parseErrorFor src = case tryParseProgram "prog.spll" src of
  Right _ -> assertFailure "program was accepted by the parser" >> return ""
  Left e -> do
    r <- try (evaluate (let m = errorBundlePretty e in length m `seq` m))
    case r of
      Left ex -> assertFailure ("rendering the parse error crashed: " ++ show (ex :: SomeException)) >> return ""
      Right m -> return m

knownHeadArityTests :: TestTree
knownHeadArityTests = testGroup "KnownHeadArity"
  [ testCase "an over-applied projector is blamed at its own position, naming the arity" $ do
      msg <- parseErrorFor (sceneADTs ++ unlines
        [ "existsRed scene = color hd scene"
        , "main scene = existsRed scene" ])
      assertBool ("expected the position of 'color' in: " ++ msg) ("prog.spll:5:19:" `isInfixOf` msg)
      assertBool ("expected the arity mismatch in: " ++ msg)
        ("'color' takes 1 argument, but is applied to 2" `isInfixOf` msg)

  , testCase "the same over-application nested under a keyword expression" $ do
      -- Previously blamed column 1 with a bare "expecting end of input": the
      -- failed application was reparsed as the bare name 'color'.
      msg <- parseErrorFor (sceneADTs ++ unlines
        [ "existsRed scene = if True then color hd scene else Red"
        , "main scene = existsRed scene" ])
      assertBool ("expected the position of 'color' in: " ++ msg) ("prog.spll:5:32:" `isInfixOf` msg)
      assertBool ("expected the arity mismatch in: " ++ msg)
        ("'color' takes 1 argument, but is applied to 2" `isInfixOf` msg)
      assertBool ("the error degraded to end-of-input: " ++ msg)
        (not ("expecting end of input" `isInfixOf` msg))

  , testCase "an over-application followed by further definitions does not blame a later line" $ do
      msg <- parseErrorFor (sceneADTs ++ unlines
        [ "existsRed scene = if True then color hd scene else Red"
        , "other scene = existsRed scene"
        , "main scene = other scene" ])
      assertBool ("expected line 5 in: " ++ msg) ("prog.spll:5:" `isInfixOf` msg)
      assertBool ("a later line was blamed: " ++ msg)
        (not ("prog.spll:6:" `isInfixOf` msg) && not ("prog.spll:7:" `isInfixOf` msg))

  , testCase "an over-applied built-in InjF is reported, not swallowed" $ do
      msg <- parseErrorFor "main = if True then plusI 1 2 3 else 0\n"
      assertBool ("expected the arity mismatch in: " ++ msg)
        ("'plusI' takes 2 arguments, but is applied to 3" `isInfixOf` msg)

  , testCase "a built-in operator function with the wrong argument count is a diagnostic, not a crash" $ do
      over <- parseErrorFor "main = negate 1.0 2.0\n"
      assertBool ("expected the arity mismatch in: " ++ over)
        ("'negate' takes 1 argument, but is applied to 2" `isInfixOf` over)
      under <- parseErrorFor "main = multF 1.0\n"
      assertBool ("expected the arity mismatch in: " ++ under)
        ("'multF' takes 2 arguments, but is applied to 1" `isInfixOf` under)
      assertBool ("expected the position of 'multF' in: " ++ under) ("prog.spll:1:8:" `isInfixOf` under)

  , testCase "exact and partial application of a known head still parse" $
      forM_ [ sceneADTs ++ "main scene = color (hd scene)\n"
            , sceneADTs ++ "f = color\nmain scene = f (hd scene)\n"
            , "main = multF 2.0 (negate 1.0)\n" ] $ \src ->
        case tryParseProgram "prog.spll" src of
          Left e -> assertFailure ("rejected: " ++ errorBundlePretty e)
          Right _ -> return ()
  ]

-- ----------------------------------------------------------------------------
-- Parser: an error inside a definition is reported inside that definition
-- ----------------------------------------------------------------------------

-- A definition that begins and then breaks -- an unclosed parenthesis, an 'if'
-- with no 'else', a binding with no 'in' -- used to be rewound by the 'try'
-- around each top-level declaration. The parse then stopped as if the program
-- had ended there, and the author was shown "expecting end of input" at
-- column 1 of the broken definition, a line with nothing wrong on it (task
-- parser-paren-error-misleading-location). The error must be reported where
-- the mistake is detectable, and a missing closing token must name the
-- construct it belongs to and where that was opened.

-- | Programs whose mistake is on a line after the definition's first, as in
-- the original report. Each: name, source, the expected error position, and
-- the fragments the message must contain.
brokenDefinitions :: [(String, String, String, [String])]
brokenDefinitions =
  [ ( "an unclosed parenthesis on a continuation line"
    , unlines [ "isEmpty xs = xs == []", ""
              , "exactlyOne b scene = if isEmpty (tl scene)"
              , "  then (b && (not (hd scene))"
              , "  else False", ""
              , "main = exactlyOne True [True]" ]
    , "prog.spll:5:3:", ["')'", "'('", "line 4, column 8", "'else'"] )
  , ( "a surplus closing parenthesis"
    , unlines [ "isEmpty xs = xs == []", ""
              , "exactlyOne b scene = if isEmpty (tl scene))"
              , "  then b", "  else False", ""
              , "main = exactlyOne True [True]" ]
    , "prog.spll:3:43:", ["'then'", "'if'", "line 3, column 22", "')'"] )
  , ( "an 'if' with no 'else'"
    , unlines [ "f b = if b", "  then 1.0", "", "main = f True" ]
    , "prog.spll:2:11:", ["'else'", "'if'", "line 1, column 7"] )
  , ( "a 'draw' with no 'in'"
    , unlines [ "f x = draw y = Uniform", "  y + x", "", "main = f 1.0" ]
    , "prog.spll:2:8:", ["'in'", "'draw'", "line 1, column 7"] )
  , ( "an unclosed parenthesis in an argument"
    , unlines [ "f x y = x + y", "", "main = f (1.0 + 2.0", "  3.0" ]
    , "prog.spll:4:6:", ["')'", "'('", "line 3, column 10"] )
  , ( "an unclosed list"
    , unlines [ "f = [1, 2", "main = f" ]
    , "prog.spll:1:10:", ["']'", "'['", "line 1, column 5"] )
  , ( "a lambda with no arrow"
    , unlines [ "f = \\x y x + y", "main = f 1 2" ]
    , "prog.spll:1:12:", ["'->'", "line 1, column 5", "'+'"] )
  ]

parseErrorLocationTests :: TestTree
parseErrorLocationTests = testGroup "ParseErrorLocation" $
  [ testCase name $ do
      msg <- parseErrorFor src
      assertBool ("expected the error at " ++ pos ++ " in: " ++ msg) (pos `isInfixOf` msg)
      assertBool ("the error degraded to end-of-input: " ++ msg)
        (not ("expecting end of input" `isInfixOf` msg))
      forM_ fragments $ \fragment ->
        assertBool ("expected " ++ show fragment ++ " in: " ++ msg) (fragment `isInfixOf` msg)
  | (name, src, pos, fragments) <- brokenDefinitions ]
  ++
  [ testCase "a broken definition is not blamed on its first column" $ do
      -- The report's exact symptom: the caret under column 1 of the definition.
      msg <- parseErrorFor (unlines [ "f x = if x", "  then (1.0", "  else 2.0", "main = f True" ])
      assertBool ("column 1 of the definition was blamed: " ++ msg)
        (not ("prog.spll:1:1:" `isInfixOf` msg))
      assertBool ("expected the continuation line in: " ++ msg) ("prog.spll:3:" `isInfixOf` msg)

  , testCase "an error inside a data declaration is reported there" $ do
      msg <- parseErrorFor (unlines [ "data Color = Red | Blue", "data Box = Box c::(Color", "main = Red" ])
      assertBool ("the error degraded to end-of-input: " ++ msg)
        (not ("expecting end of input" `isInfixOf` msg))
      assertBool ("expected line 2 in: " ++ msg) ("prog.spll:2:" `isInfixOf` msg)

  , testCase "constructs that relied on backtracking still parse" $
      -- '()' used to reach the unit literal only by a failed parenthesised
      -- expression; a keyword used to end an argument list only by a failed
      -- identifier; 'Left 1' is a literal that shares its start with nothing.
      forM_ [ "main = ()\n"
            , "f x = x\nmain = f ( )\n"
            , "main = Left 1\n"
            , "f x y = x\nmain = if f True False then f 1 2 else f 3 4\n"
            , "main = draw x = Uniform in x + 1.0\n"
            , "g x = x\nmain = (g 1.0, g 2.0)\n"
            , "main = [ ]\n"
            , "main = (\\x -> x) 1.0\n" ] $ \src ->
        case tryParseProgram "prog.spll" src of
          Left e -> assertFailure ("rejected " ++ show src ++ ": " ++ errorBundlePretty e)
          Right _ -> return ()
  ]

-- ----------------------------------------------------------------------------
-- A neural declaration's annotation is resolved once, up front, and a `_` (or
-- a missing `of`, which means `of _`) that auto-derivation refuses is a
-- graceful diagnostic naming the declaration and the slot -- not an uncaught
-- 'error' from wherever the plan happens to be forced first (task
-- of-annotation-and-auto-derived-enumeration-divergence).
-- ----------------------------------------------------------------------------

-- | The compile refusal for @src@, forced in full so a refusal thrown as an
-- exception rather than returned as a 'Left' fails the test.
annotationRefusal :: String -> IO String
annotationRefusal src = case tryParseProgram "prog.spll" src of
  Left err -> assertFailure ("test program failed to parse: " ++ errorBundlePretty err)
  Right p -> do
    r <- try (evaluate (either (\e -> length e `seq` Left e) (const (Right ())) (compile defaultCompilerConfig p)))
    case r of
      Left (ex :: SomeException) -> assertFailure ("refusal escaped as an exception: " ++ show ex)
      Right (Right ()) -> assertFailure "program with an unresolvable annotation compiled"
      Right (Left e) -> return e

neuralAnnotationTests :: TestTree
neuralAnnotationTests = testGroup "NeuralAnnotation"
  [ testCase "`of _` over an Int names the declaration" $ do
      msg <- annotationRefusal (unlines
        [ "neural digit :: (Symbol -> Int) of _"
        , "main s = digit s" ])
      assertBool ("expected the declaration and Int in: " ++ msg)
        ("'digit'" `isInfixOf` msg && "Int" `isInfixOf` msg)
  , testCase "a missing `of` over an Int is the same refusal" $ do
      msg <- annotationRefusal (unlines
        [ "neural digit :: (Symbol -> Int)"
        , "main s = digit s" ])
      assertBool ("expected the declaration and Int in: " ++ msg)
        ("'digit'" `isInfixOf` msg && "Int" `isInfixOf` msg)
  , testCase "a `_` inside a written clause names its slot" $ do
      msg <- annotationRefusal (unlines
        [ "neural pair :: (Symbol -> (Bool, Int)) of ([True, False], _)"
        , "main s = pair s" ])
      assertBool ("expected slot snd in: " ++ msg) ("at slot snd" `isInfixOf` msg)
  , testCase "a `_` over an ADT names the field" $ do
      msg <- annotationRefusal (unlines
        [ "data Obj = Obj n::Int, b::Bool"
        , "neural o :: (Symbol -> Obj)"
        , "main s = o s" ])
      assertBool ("expected slot n in: " ++ msg) ("at slot n" `isInfixOf` msg)
  , testCase "a recursive ADT with no depth asks for one" $ do
      msg <- annotationRefusal (unlines
        [ "data L = E | C h::Bool, t::L"
        , "neural l :: (Symbol -> L)"
        , "main s = l s" ])
      assertBool ("expected the depth hint in: " ++ msg) ("depth" `isInfixOf` msg)
  , testCase "mutually recursive ADTs are refused rather than looping" $ do
      msg <- annotationRefusal (unlines
        [ "data A = A1 | A2 b::B"
        , "data B = B1 | B2 a::A"
        , "neural n :: (Symbol -> A)"
        , "main s = isA1 (n s)" ])
      assertBool ("expected mutual recursion named in: " ++ msg) ("mutually recursive" `isInfixOf` msg)
  ]

-- ----------------------------------------------------------------------------
-- Task tensor-type-shaped-neural-inputs (tensors S1): the `Tensor[...] t` type,
-- its monomorphic shape unification, the widened neural input gate, and the
-- sample-only verdict for a neural read of a random, unwitnessed input.
-- ----------------------------------------------------------------------------

-- | The parsed declaration type of the first neural declaration in @src@.
neuralDeclType :: String -> IO RType
neuralDeclType src = case tryParseProgram "prog.spll" src of
  Left err -> assertFailure ("test program failed to parse: " ++ errorBundlePretty err)
  Right p -> case neurals p of
    ((_, ty, _) : _) -> return ty
    [] -> assertFailure "no neural declaration parsed"

-- | The validation refusal for @src@.
validationRefusal :: String -> IO String
validationRefusal src = case tryParseProgram "prog.spll" src of
  Left err -> assertFailure ("test program failed to parse: " ++ errorBundlePretty err)
  Right p -> case validateProgram p of
    Right () -> assertFailure "program validated although it should be rejected"
    Left e -> return e

-- | The repro of neural-output-tensor-check-misses-adt-fields, with the given
-- (possibly empty) @of@ clause on the neural declaration.
tensorAdtSrc :: String -> String
tensorAdtSrc ofClause =
  "data Img = Img pix::Tensor[3] Float\nneural n :: (Symbol -> Img)" ++ ofClause ++ "\nmain s = n s\n"

tensorTypeTests :: TestTree
tensorTypeTests =testGroup "TensorTypes"
  [ testCase "Tensor[e1, ..., en] t parses to a shaped type" $ do
      ty <- neuralDeclType "neural n :: (Tensor[28, 28] Float -> Int) of [0, 1]\nmain x = n x\n"
      assertEqual "" (TArrow (TTensor [EFixed 28, EFixed 28] TFloat) TInt) ty

  , testCase "a Tensor[783] argument at a Tensor[784] call site names both shapes" $ do
      msg <- typeErrorFor (unlines
        [ "neural a :: (Tensor[784] Float -> Int) of [0, 1]"
        , "neural b :: (Tensor[783] Float -> Int) of [0, 1]"
        , "main x = a x ++ b x" ])
      assertBool ("expected both shapes in: " ++ msg)
        ("Tensor[784] Float" `isInfixOf` msg && "Tensor[783] Float" `isInfixOf` msg)
      assertBool ("expected a position in: " ++ msg) ("prog.spll:3:" `isInfixOf` msg)

  , testCase "a Tensor[783] field passed to a Tensor[784] network names both shapes" $ do
      msg <- typeErrorFor (unlines
        [ "data Img = Img pix::Tensor[783] Float"
        , "neural a :: (Tensor[784] Float -> Int) of [0, 1]"
        , "main i = a (pix i)" ])
      assertBool ("expected both shapes in: " ++ msg)
        ("Tensor[784] Float" `isInfixOf` msg && "Tensor[783] Float" `isInfixOf` msg)

  , testCase "equal shapes with different element types do not unify" $ do
      msg <- typeErrorFor (unlines
        [ "neural a :: (Tensor[3] Float -> Int) of [0, 1]"
        , "neural b :: (Tensor[3] Int -> Int) of [0, 1]"
        , "main x = a x ++ b x" ])
      assertBool ("expected both tensor types in: " ++ msg)
        ("Tensor[3] Float" `isInfixOf` msg && "Tensor[3] Int" `isInfixOf` msg)

  , testCase "a nested tensor spelling is rejected, not normalized" $
      forM_ [ "neural n :: (Tensor[2] (Tensor[3] Float) -> Int) of [0, 1]\nmain x = n x\n"
            , "neural n :: (Tensor[2] Tensor[3] Float -> Int) of [0, 1]\nmain x = n x\n" ] $ \src -> do
        msg <- parseErrorFor src
        assertBool ("expected the nested-tensor diagnostic in: " ++ msg)
          ("nested tensor type" `isInfixOf` msg && "Tensor[2,3] Float" `isInfixOf` msg)

  , testCase "rank 0 is not a shape" $ do
      msg <- parseErrorFor "neural n :: (Tensor[] Float -> Int) of [0, 1]\nmain x = n x\n"
      assertBool ("expected the rank-0 diagnostic in: " ++ msg) ("rank 0" `isInfixOf` msg)

  , testCase "an extent must be positive" $ do
      msg <- parseErrorFor "neural n :: (Tensor[3, 0] Float -> Int) of [0, 1]\nmain x = n x\n"
      assertBool ("expected the extent diagnostic in: " ++ msg) ("must be positive" `isInfixOf` msg)

  , testCase "a tensor of tuples is rejected" $ do
      msg <- parseErrorFor "neural n :: (Tensor[3] (Float, Float) -> Int) of [0, 1]\nmain x = n x\n"
      assertBool ("expected the element-type diagnostic in: " ++ msg)
        ("element type must be a scalar" `isInfixOf` msg)

  , testCase "Tensor[3] Symbol parses and type-checks as a payload" $
      withParsed "neural n :: (Tensor[3] Symbol -> Int) of [0, 1]\nmain x = n x\n" $ \prog -> do
        assertEqual "declared type" [TArrow (TTensor [EFixed 3] TSymbol) TInt] [ty | (_, ty, _) <- neurals prog]
        case addTypeInfo prog of
          Left e -> assertFailure ("Tensor[3] Symbol failed to type-check: " ++ e)
          Right (typed, _) -> case lookup "main" (functions typed) of
            Just body -> assertEqual "main's type"
                           (TArrow (TTensor [EFixed 3] TSymbol) TInt) (rType (getTypeInfo body))
            Nothing -> assertFailure "no main"
        res <- forced (compile defaultCompilerConfig prog)
        case res of
          Left ex -> assertFailure ("compile crashed: " ++ show ex)
          Right _ -> assertBool "compile refused" (not (isLeft (compile defaultCompilerConfig prog)))

  -- Tensors S2 (task tensor-gaussian-heads-rd-diffusion): a rank-1 Float
  -- tensor is a diagonal Gaussian head, as the whole output or a tuple field.
  , testCase "a Float tensor neural output is admitted, whole or in a tuple field" $
      forM_ [ "neural n :: (Symbol -> Tensor[3] Float)\nmain s = n s\n"
            , "neural n :: (Symbol -> (Tensor[3] Float, Bool))\nmain s = n s\n" ] $ \src ->
        withParsed src $ \prog -> assertEqual src (Right ()) (validateProgram prog)

  , testCase "a Tensor[3] Bool neural output is refused: only Float tensors are probabilistic" $ do
      msg <- validationRefusal "neural n :: (Symbol -> Tensor[3] Bool)\nmain s = n s\n"
      assertBool ("expected the element-type refusal in: " ++ msg)
        ("Tensor[3] Bool has Bool elements. Only Float tensors are probabilistic outputs" `isInfixOf` msg)

  , testCase "a Tensor[3] Int neural output is refused, inside a tuple too" $ do
      msg <- validationRefusal "neural n :: (Symbol -> (Float, Tensor[3] Int))\nmain s = n s\n"
      assertBool ("expected the element-type refusal in: " ++ msg)
        ("Only Float tensors are probabilistic outputs" `isInfixOf` msg)

  , testCase "a rank-2 tensor neural output is refused" $ do
      msg <- validationRefusal "neural n :: (Symbol -> Tensor[2, 2] Float)\nmain s = n s\n"
      assertBool ("expected the rank refusal in: " ++ msg) ("must have rank 1" `isInfixOf` msg)

  , testCase "a tensor under an Either of a neural output is refused" $ do
      msg <- validationRefusal "neural n :: (Symbol -> Either Tensor[2] Float Float)\nmain s = n s\n"
      assertBool ("expected the placement refusal in: " ++ msg) (tensorPlacement `isInfixOf` msg)

  -- neural-output-tensor-check-misses-adt-fields: the output check looked
  -- through tuples and lists but not ADT fields, so a tensor field crashed
  -- AutoNeural.makePartitionPlan instead of being refused here.
  , testGroup "a tensor reached through an ADT field of a neural output is refused (tensors S2)"
      [ testCase "with an of clause" $ do
          msg <- validationRefusal (tensorAdtSrc " of {Img Real}")
          assertBool ("expected the tensor-output refusal in: " ++ msg)
            (tensorPlacement `isInfixOf` msg)
      , testCase "without an of clause" $ do
          msg <- validationRefusal (tensorAdtSrc "")
          assertBool ("expected the tensor-output refusal in: " ++ msg)
            (tensorPlacement `isInfixOf` msg)
      , testCase "through mutually recursive ADTs" $ do
          msg <- validationRefusal
            "data A = A0 | A1 b::B\ndata B = B0 | B1 a::A, t::Tensor[2] Float\nneural n :: (Symbol -> A)\nmain s = n s\n"
          assertBool ("expected the tensor-output refusal in: " ++ msg)
            (tensorPlacement `isInfixOf` msg)
      , testCase "a recursive ADT without a tensor field is still accepted" $
          withParsed "data Chain = End | Link hd::Float, tl::Chain\nneural n :: (Symbol -> Chain)\nmain s = n s\n" $ \prog ->
            assertEqual "" (Right ()) (validateProgram prog)
      ]

  , testCase "an input that is not Symbol, Float, a tensor or a tuple of those is refused" $ do
      msg <- validationRefusal "neural n :: (Int -> Float)\nmain s = n s\n"
      assertBool ("expected the input-type refusal in: " ++ msg)
        ("a network's input must be Symbol, Float" `isInfixOf` msg)

  , testCase "a tuple of admissible inputs is admitted" $
      withParsed "neural n :: ((Tensor[4] Float, (Float, Symbol)) -> Float)\nmain x = n x\n" $ \prog ->
        assertEqual "" (Right ()) (validateProgram prog)

  , testGroup "a neural read of a random, unwitnessed input is sample-only"
      [ testCase "probability is a missing variant, not a wrong density" $
          withParsed sampleOnlyReadSrc $ \prog -> do
            res <- forcedProb prog (VFloat 0.5)
            case res of
              Left ex -> assertFailure ("crashed the compiler: " ++ show ex)
              Right (Left e) -> assertBool
                ("expected the missing-variant answer, got: " ++ e)
                ("has no compiled probability function" `isInfixOf` e)
              Right (Right v) -> assertFailure ("compiled to a probability function (" ++ show v ++ ")")
      , testCase "generate still works" $
          withParsed sampleOnlyReadSrc $ \prog ->
            case runGen defaultCompilerConfig prog [] of
              Left e -> assertFailure ("generate refused: " ++ e)
              Right r -> case evalRand r (mkStdGen 1) of
                VFloat _ -> return ()
                v -> assertFailure ("generate returned a non-float: " ++ show v)
      ]

  -- The marginal of the final state of an R^d diffusion: no state is in the
  -- output, so every network input is random and unwitnessed and each read is
  -- a continuous mixture with no closed form (task
  -- tensor-gaussian-heads-rd-diffusion). Its trajectory twin is
  -- neural/tensorDiffusionTrajectory.
  , testGroup "the marginal of a diffusion's final state is sample-only"
      [ testCase "probability is a missing variant" $
          withParsed diffusionMarginalSrc $ \prog -> do
            res <- forcedProb prog (VTensor [EFixed 4] (map VFloat [0, 0, 0, 0]))
            case res of
              Left ex -> assertFailure ("crashed the compiler: " ++ show ex)
              Right (Left e) -> assertBool
                ("expected the missing-variant answer, got: " ++ e)
                ("has no compiled probability function" `isInfixOf` e)
              Right (Right v) -> assertFailure ("compiled to a probability function (" ++ show v ++ ")")
      , testCase "generate still draws a Tensor[4] Float" $
          withParsed diffusionMarginalSrc $ \prog ->
            case runGen defaultCompilerConfig prog [] of
              Left e -> assertFailure ("generate refused: " ++ e)
              Right r -> case evalRand r (mkStdGen 1) of
                VTensor [EFixed 4] xs | all isFloat xs -> return ()
                v -> assertFailure ("generate returned something else: " ++ show v)
      ]
  -- The scalar twin, spelled as design diffusion-models-wishlist's M2 wrote
  -- it (a Normal initial state). Its trajectory twin is neural/diffusionToy1D.
  , testGroup "the marginal of a scalar diffusion's final state is sample-only"
      [ testCase "probability is a missing variant" $
          withParsed scalarDiffusionMarginalSrc $ \prog -> do
            res <- forcedProb prog (VFloat 0.0)
            case res of
              Left ex -> assertFailure ("crashed the compiler: " ++ show ex)
              Right (Left e) -> assertBool
                ("expected the missing-variant answer, got: " ++ e)
                ("has no compiled probability function" `isInfixOf` e)
              Right (Right v) -> assertFailure ("compiled to a probability function (" ++ show v ++ ")")
      , testCase "generate still draws a Float" $
          withParsed scalarDiffusionMarginalSrc $ \prog ->
            case runGen defaultCompilerConfig prog [] of
              Left e -> assertFailure ("generate refused: " ++ e)
              Right r -> case evalRand r (mkStdGen 1) of
                VFloat _ -> return ()
                v -> assertFailure ("generate returned something else: " ++ show v)
      ]
  ]
  where
    scalarDiffusionMarginalSrc = unlines
      [ "neural mu :: ((Float, Float) -> Float)"
      , "step t x = if t < 0.5 then x else step (t - 1.0) (mu (x, t))"
      , "main = step 2.0 Normal" ]
    isFloat v = case v of { VFloat _ -> True; _ -> False }
    tensorPlacement = "may only be the whole output or a tuple field of it"
    diffusionMarginalSrc = unlines
      [ "neural mu :: ((Tensor[4] Float, Float) -> Tensor[4] Float)"
      , "neural prior :: (Float -> Tensor[4] Float)"
      , "step t x = if t < 0.5 then x else step (t - 1.0) (mu (x, t))"
      , "main = step 3.0 (prior 0.0)" ]
    sampleOnlyReadSrc = "neural mu :: (Float -> Float)\nmain = mu Normal\n"

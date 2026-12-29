{-# LANGUAGE RankNTypes #-}
-- | The admission-totality oracle (task @admission-totality-property@, phase P0
-- of design @pipeline-coherence@).
--
-- The mid-pipeline rests on one contract that two independent authorities
-- maintain by hand: **if the modality engine admits a function, the IR compiler
-- compiles it and the result evaluates; if the engine refuses it, @generate@
-- still works.** "Admits" is a top-level binding's own @pType@ being one of the
-- four rungs 'SPLL.IRCompiler.envToIRUnoptimized'' compiles a probability and
-- an integrate function for ('Deterministic', 'PNormal', 'PLogNormal',
-- 'Integrate'); "refuses" is 'Bottom'. Every row of @pipeline-coherence@'s F2
-- table is a violation of the first half: the lattice promised a closed form,
-- no IR equation builds it, and the compiler crashes (or the emitted function
-- does at run time).
--
-- 'admissionCheck' states that contract for one program. It reads the
-- verdicts from 'SPLL.Prelude.admissionTyped' -- the very program the variant
-- gate reads -- so it knows what was admitted even when the compile it then
-- checks throws. Each admitted function is evaluated in both inference modes
-- at a point drawn from its own @generate@, and each evaluation lands in one of
-- three buckets ('Outcome'): a value, a refusal through the error channel (a
-- @Left@, or an 'IRError' surfacing as a 'VError'), or a crash -- a Haskell
-- exception of any other kind. Crash is the contract violation. A refusal is
-- not: since @static-refusals-become-absent-variants@ an IR-compiler refusal is
-- an absent variant with a recorded reason, and an admitted function refusing
-- means the lattice over-promised -- the F2 class in its graceful form. That
-- is still a bug, just a different one, so it is its own outcome
-- ('PromisedAbsent', listed by 'overPromises'): the engine said CanDensity or
-- CanIntegrate and nothing produces it (task
-- @admission-oracle-promised-variants-present@). An admitted variant absent
-- with no recorded reason stays a violation.
--
-- Two callers share it: the fuzz property @prop_Fuzz_AdmissionTotality@
-- ('admissionCheckAt') and check 10 of the @sanity-check@ command
-- ("SPLL.SanityCheck"), which has its own compile at hand and bounds every
-- evaluation ('admissionReport').
--
-- Not in scope, deliberately: whether any value is *right*. The @.tst@ files
-- and @SamplingMatchesPDF@ own correctness; this is crash-freedom and
-- existence.
module SPLL.SanityCheck.Admission
  ( Mode(..)
  , Outcome(..)
  , Check(..)
  , AdmissionReport(..)
  , admitted
  , admissionCheck
  , admissionCheckAt
  , EvalLimit
  , AdmissionOpts(..)
  , admissionVerdicts
  , admissionReport
  , violations
  , ownRaises
  , overPromises
  , refusals
  , unfinished
  , outcomeBucket
  , canonicalValue
  , renderViolation
  , irErrorRaise
  , ownRaise
  , errorMessages
  , cutAtMadeUp
  ) where

import Control.Exception (evaluate, SomeException)
import Control.Monad.Random (evalRand)
import Data.List (find, isInfixOf, isPrefixOf, isSuffixOf)
import Data.Maybe (isJust, isNothing)
import System.Random (StdGen, mkStdGen, split)

import SPLL.Lang.Types
import SPLL.Lang.Lang (getSubExprs, getTypeInfo)
import SPLL.Typing.RType (RType(..))
import SPLL.Typing.PType (PType(..))
import SPLL.IntermediateRepresentation
import SPLL.IR.Value (thetaTreeTooSmall)
import SPLL.CompilerConfig
import SPLL.Prelude (compile, admissionTyped, runGenNamedC, runProbNamedC, runIntegNamedC)
import SPLL.IRTypeCheck (CheckedIR, checkedEnv)
import SPLL.TrySync (trySync)

-- | Which compiled variant a check exercised.
data Mode = ModeCompile | ModeGenerate | ModeProbability | ModeIntegrate
  deriving (Show, Eq, Ord)

-- | What one exercised variant did.
data Outcome
  = Value
    -- ^ Evaluated to a result.
  | Refusal String
    -- ^ Answered through the error channel: a @Left@ from a runner (including
    -- an admitted variant the IR compiler refused, with its recorded reason),
    -- a 'VError' result, or an admitted variant that is absent outright with
    -- no reason (the one refusal that is a violation, see 'violations').
  | PromisedAbsent String
    -- ^ The function is admitted, and the IR compiler refused to build this
    -- inference variant, recording this reason: a lattice over-promise. Not a
    -- crash and not a query-time refusal; see 'overPromises'.
  | Crash String
    -- ^ A Haskell exception (@error@, a failed pattern match, ...). The
    -- violation this oracle exists for.
  | OwnRaise String
    -- ^ The program itself failed at run time (a partial destructor out of its domain, or
    -- an @error@ that reaches @main@), with no made-up argument to blame. A well-typed program may, so it is
    -- no violation of this contract; what else it is, the caller decides ('ownRaises').
  | Skipped String
    -- ^ Nothing to check: no argument could be built for a parameter, or the
    -- program raised at one that was made up, or that may raise by design ('aoMayRaise',
    -- or an @error@ written into a helper).
  | Unfinished
    -- ^ Cut short by the caller's limit ('aoEval'), so nothing is known. A helper that
    -- does not finish at an argument made up for it is 'Skipped' instead: it may be one
    -- the helper never sees, where it recurses for ever.
  deriving (Show, Eq)

-- | One exercised variant of one top-level function.
data Check = Check
  { ckFunction :: String
  , ckPType    :: PType
  , ckMode     :: Mode
  , ckOutcome  :: Outcome
  } deriving (Show, Eq)

data AdmissionReport
  = NotTyped String
    -- ^ The program did not reach the modality engine's verdict: rejected
    -- (a @Left@ before IR compilation) or crashed before it. Neither is this
    -- contract's business -- @TypedCompileNeverCrashes@ owns the second.
  | Checked [(String, PType)] [Check]
    -- ^ The engine's verdict per top-level function, and every check made.
  deriving (Show)

-- | The four rungs 'SPLL.IRCompiler.envToIRUnoptimized'' compiles a
-- probability and an integrate function for.
admitted :: PType -> Bool
admitted pt = pt `elem` [Deterministic, PNormal, PLogNormal, Integrate]

-- | `show` forces every field, so a crash hidden in a lazy thunk surfaces here
-- rather than in whoever prints the value later.
forceShow :: Show a => a -> a
forceShow x = length (show x) `seq` x

-- | The violations in a report: every crash, plus an admitted variant that is
-- absent ('absentNote').
violations :: AdmissionReport -> [Check]
violations (NotTyped _) = []
violations (Checked _ cs) = [ c | c <- cs, isViolation (ckOutcome c) ]
  where isViolation (Crash _) = True
        isViolation (Refusal msg) = msg == absentNote
        isViolation _ = False

-- | The admitted inference variants the IR compiler refused to build
-- ('PromisedAbsent'): the lattice promised a density or an integral that
-- nothing produces.
overPromises :: AdmissionReport -> [Check]
overPromises (NotTyped _) = []
overPromises (Checked _ cs) = [ c | c@Check{ckOutcome = PromisedAbsent _} <- cs ]

-- | Where the program itself raised, though nothing was made up for it.
ownRaises :: AdmissionReport -> [Check]
ownRaises (NotTyped _) = []
ownRaises (Checked _ cs) = [ c | c@Check{ckOutcome = OwnRaise _} <- cs ]

refusals :: AdmissionReport -> [Check]
refusals (NotTyped _) = []
refusals (Checked _ cs) = [ c | c@Check{ckOutcome = Refusal msg} <- cs, msg /= absentNote ]

-- | The evaluations that were cut short.
unfinished :: AdmissionReport -> [Check]
unfinished (NotTyped _) = []
unfinished (Checked _ cs) = [ c | c@Check{ckOutcome = Unfinished} <- cs ]

-- | The tabulation bucket of an outcome.
outcomeBucket :: Outcome -> String
outcomeBucket Value       = "value"
outcomeBucket (Refusal _) = "refusal"
outcomeBucket (PromisedAbsent _) = "promised-absent"
outcomeBucket (Crash _)   = "crash"
outcomeBucket (OwnRaise _) = "raised"
outcomeBucket (Skipped _) = "skipped"
outcomeBucket Unfinished  = "unfinished"

absentNote :: String
absentNote = "admitted, but the compiled group has no such function"

renderViolation :: Check -> String
renderViolation (Check f pt m o) =
  "function " ++ show f ++ " (pType " ++ show pt ++ "), mode " ++ show m ++ ": " ++ firstLine o
  where
    -- The exception's text up to its call stack, which names only the
    -- interpreter's own recursion and buries the message.
    firstLine (Crash msg) = "Crash: " ++ takeWhile (/= '\n') msg
    firstLine (PromisedAbsent why) = "admitted, but the variant was refused: " ++ takeWhile (/= '\n') why
    firstLine (OwnRaise msg) = "raises, with no made-up argument to blame: " ++ takeWhile (/= '\n') msg
    firstLine other       = show other

-- | Check the admission contract on one program.
--
-- @args@ supplies @main@'s arguments (empty for a nullary @main@; a fuzz draw
-- with a neural declaration needs its mock-network symbol). Every other
-- function's parameters are filled with 'canonicalValue's of their types, and a
-- function with a parameter no value can be built for (an arrow, a symbol) is
-- checked for existence only. The seed is that of the draws.
admissionCheck :: CompilerConfig -> Int -> Program -> [IRValue] -> IO AdmissionReport
admissionCheck conf seed p mainArgs = admissionCheckAt conf seed p [mainArgs]

-- | 'admissionCheck' with @main@ checked at each of several argument tuples:
-- a parameterised @main@ is the conditional distribution @p(a | x)@, and the
-- contract holds at every @x@ (task fuzz-parameterised-main-generation). One
-- compile serves them all; @main@'s generate, probability and integrate
-- checks are made once per tuple. An empty list checks @main@ for existence
-- only, like a function with a parameter no value can be built for.
admissionCheckAt :: CompilerConfig -> Int -> Program -> [[IRValue]] -> IO AdmissionReport
admissionCheckAt conf seed p mainArgSets = do
  typed <- admissionVerdicts conf p
  case typed of
    Left why -> return (NotTyped why)
    Right tp -> trySync (evaluate (forceShow (compile conf p)))
                  >>= admissionReport (AdmissionOpts (fmap Just) (fmap Just) (mkStdGen seed) False False) conf p mainArgSets tp

-- | How to run something within a limit: 'Nothing' when it was cut short.
type EvalLimit = forall a. IO a -> IO (Maybe a)

data AdmissionOpts = AdmissionOpts
  { aoEval :: EvalLimit
    -- ^ For one evaluation of a compiled variant.
  , aoCompile :: EvalLimit
    -- ^ For the compile that tells which variant a crash of the compiler is in.
  , aoGen :: StdGen
    -- ^ Where the draws come from.
  , aoMayRaise :: Bool
    -- ^ May the program raise by design, in its sampler and its queries?
  , aoMainArgsPicked :: Bool
    -- ^ Are @main@'s arguments made up, like a helper's?
  }

-- | The program with the modality engine's verdicts on it ('admissionTyped'), or
-- why there are none.
admissionVerdicts :: CompilerConfig -> Program -> IO (Either String Program)
admissionVerdicts conf p = do
  typed <- trySync (evaluate (forceShow (admissionTyped conf p)))
  case typed of
    Left e -> Left . ("crashed before the verdict: " ++) <$> describe e
    Right (Left err) -> return (Left ("rejected: " ++ err))
    Right (Right tp) -> return (Right tp)

-- | The contract, given the verdicts ('admissionVerdicts') and what the compile
-- of the same program made of it. A variant the configuration switches off
-- (@noProbability@, @noIntegrate@) is not asked for.
admissionReport :: AdmissionOpts -> CompilerConfig -> Program -> [[IRValue]] -> Program
                -> Either SomeException (Either CompilerError CheckedIR) -> IO AdmissionReport
admissionReport opts conf p mainArgSets tp compiled = do
  let verdicts = [ (nm, pType (getTypeInfo b)) | (nm, b) <- functions tp ]
  checks <- case compiled of
    Left e -> describe e >>= compileCrash verdicts
    Right (Left err) ->
      -- Typing succeeded, so this refusal came from IR compilation itself.
      return [ Check nm pt ModeCompile (Refusal err) | (nm, pt) <- verdicts ]
    Right (Right env) -> concat <$> mapM (uncurry (checkFunction env)) (zip (gens (aoGen opts)) verdicts)
  return (Checked verdicts checks)
  where
    gens g = let (g1, g') = split g in g1 : gens g'

    -- A crash forcing the whole compile cannot be pinned to one function's
    -- variant directly: the generate-backed guard and the optimizer both walk
    -- every group. Recompiling generate-only separates the two halves of the
    -- contract: if that succeeds, an admitted function's inference variant is
    -- what crashed; if it does not, generate did.
    compileCrash verdicts msg = do
      genOnly <- aoCompile opts (trySync (evaluate (forceShow (compile conf { noProbability = True, noIntegrate = True } p))))
      let (modes, how) = case genOnly of
            Just (Right (Right _)) -> ([ (nm, pt, ModeProbability) | (nm, pt) <- verdicts, admitted pt ], "succeeds")
            Just _  -> ([ (nm, pt, ModeGenerate) | (nm, pt) <- verdicts ], "crashes too")
            -- Which half it is in stays open.
            Nothing -> ([ (nm, pt, ModeCompile) | (nm, pt) <- verdicts ], "ran into its limit")
      return [ Check nm pt m (Crash ("compile (generate-only " ++ how ++ "): " ++ msg)) | (nm, pt, m) <- modes ]

    checkFunction env gen (nm, pt) = case find ((== nm) . groupName) (groups (checkedEnv env)) of
      Nothing -> return [Check nm pt ModeCompile (Refusal "no compiled group")]
      Just grp
        -- An admitted variant absent WITH a recorded reason is the IR compiler
        -- refusing the shape (task static-refusals-become-absent-variants): the
        -- graceful form of a lattice over-promise, reported as 'PromisedAbsent'
        -- below. Absent with no reason would be the variant gate disagreeing
        -- with the verdict: a violation.
        | wanted ModeProbability, not (isJust (probFun grp)), unexplained "prob" grp -> return [Check nm pt ModeProbability (Refusal absentNote)]
        | wanted ModeIntegrate, not (isJust (integFun grp)), unexplained "integ" grp -> return [Check nm pt ModeIntegrate (Refusal absentNote)]
        | not (isJust (genFun grp)) -> return [Check nm pt ModeGenerate (Refusal "refused, and generate is absent too")]
        | otherwise -> (++ promised) <$> case argsFor nm of
            Nothing -> return [Check nm pt ModeGenerate (Skipped "no argument value for a parameter")]
            Just [] -> return [Check nm pt ModeGenerate (Skipped "no argument value for a parameter")]
            Just sets -> concat <$> mapM (uncurry checkAt) (zip (gens gen) sets)
        where
          checkAt g as = do
            sampled <- aoEval opts (trySync (evaluate (forceShow (evalRand (runGenNamedC p env nm as) g))))
            case sampled of
              Nothing -> return [Check nm pt ModeGenerate (cutShort as)]
              Just (Left e) -> do
                msg <- describe e
                return [Check nm pt ModeGenerate (thrown nm (mayRaise as) Skipped msg)]
              Just (Right (VError msg)) -> return [Check nm pt ModeGenerate (raised nm (mayRaise as) msg)]
              Just (Right x)
                | admitted pt -> do
                    pr <- infer as ModeProbability (runProbNamedC p env nm as x)
                    ig <- infer as ModeIntegrate (runIntegNamedC p env nm as x)
                    return ([Check nm pt ModeGenerate Value] ++ pr ++ ig)
                | otherwise -> return [Check nm pt ModeGenerate Value]
          -- Is an argument one that was made up, and that the function may never see?
          madeUp as = not (null as) && (nm /= "main" || aoMainArgsPicked opts)
          mayRaise as = madeUp as || aoMayRaise opts
          cutShort as
            | nm /= "main" && madeUp as = Skipped cutAtMadeUp
            | otherwise = Unfinished
          -- Existence is checked whether or not an argument can be built.
          promised = [ Check nm pt m (PromisedAbsent (showRefusal r))
                     | (m, lbl, present) <- variants, wanted m, not present
                     , Just r <- [lookup lbl (refusedVariants grp)] ]
          -- A per-value function (an @Enumerated@ signature) has no integrate
          -- variant by design; its @__point@ helper has the promised one.
          wanted m = admitted pt && case m of
            ModeProbability -> not (noProbability conf)
            ModeIntegrate   -> not (noIntegrate conf) && nm `notElem` perValue
            _               -> True
          variants = [ (ModeProbability, "prob", isJust (probFun grp))
                     , (ModeIntegrate, "integ", isJust (integFun grp)) ]
          -- An absent variant is already reported, or not wanted; querying it
          -- would only answer 'Left' with the reason.
          infer as m r
            | not (wanted m) || or [ not present | (m', _, present) <- variants, m' == m ] = return []
            | otherwise = (\o -> [Check nm pt m o]) <$> evalOutcome nm (mayRaise as) (cutShort as) r

    evalOutcome nm excused cut r = do
      out <- aoEval opts (trySync (evaluate (forceShow r)))
      case out of
        Nothing -> return cut
        Just (Left e) -> do
          msg <- describe e
          return (thrown nm excused Refusal msg)
        Just (Right (Left err))         -> return (answeredNot nm excused err)
        Just (Right (Right (VError m))) -> return (answeredNot nm excused m)
        Just (Right (Right _))          -> return Value

    -- What an exception means. The compiler's own 'IRError' is what @refusal@ makes of it.
    -- An accessor's raise without an excuse stays a crash: the interpreter throws it.
    thrown nm excused refusal msg
      | own msg, excused || isJust (irErrorRaise msg) = raised nm excused msg
      | Just m <- irErrorRaise msg = refusal m
      | otherwise = Crash msg
    -- An @error@ that the author wrote into a helper is meant, as for a case that no caller
    -- reaches. One that does reach @main@ is reported there.
    raised nm excused msg
      | excused || nm /= "main" && ownError p msg = Skipped ("raised: " ++ line)
      | otherwise = OwnRaise line
      where line = takeWhile (/= '\n') msg
    answeredNot nm excused msg = if own msg then raised nm excused msg else Refusal msg
    own = ownRaise p

    perValue = [ sigName sg | sg <- signatures p, not (null (sigEnumerated sg)) ]

    groups (IREnv gs _ _) = gs

    unexplained lbl grp = isNothing (lookup lbl (refusedVariants grp))

    argsFor nm
      | nm == "main" = Just mainArgSets
      | otherwise = do
          b <- lookup nm (functions tp)
          (: []) <$> mapM (canonicalValue (adts tp)) (paramTypes b)

-- | An exception's message, fully forced. The message of an @error@ is itself
-- a lazy string, and the compiler builds some of them by 'show'ing a value
-- that throws in turn, so rendering one can raise a second exception -- after
-- the 'trySync' that caught the first, where it would escape the oracle. A
-- message that throws is replaced by the one it throws (a few levels deep).
describe :: SomeException -> IO String
describe = go (3 :: Int)
  where
    go depth e = do
      r <- trySync (evaluate (forceShow (show e)))
      case r of
        Right msg -> return msg
        Left inner
          | depth > 0 -> ("(while rendering an exception) " ++) <$> go (depth - 1) inner
          | otherwise -> return "(an exception whose message keeps throwing)"

-- | An 'IRError' node the compiler emitted on purpose, raised by the
-- interpreter. 'IRInterpreter' deliberately throws it rather than answering
-- 'Left' (see its comment at the 'IRError' equation: a run-time failure of the
-- user's program, as the text backends render it with a raise), so this is the
-- one exception that is a refusal rather than a crash. Recognised by the
-- interpreter's own prefix, which nothing else produces.
irErrorRaise :: String -> Maybe String
irErrorRaise msg = case breakOn "Error during interpretation: " msg of
  Just rest -> Just (takeWhile (/= '\n') rest)
  Nothing   -> Nothing
  where
    breakOn needle hay
      | needle `isPrefixOf` hay = Just (drop (length needle) hay)
      | null hay = Nothing
      | otherwise = breakOn needle (tail hay)

-- | Why nothing is known of a helper that its limit cut short ('Unfinished').
cutAtMadeUp :: String
cutAtMadeUp = "did not finish at the argument made up for it"

-- | Is this message of an exception, or of a query without an answer, a raise that the
-- program means: a partial operation outside its domain, or its own @error@? A refusal
-- of the compiler's is not one, though an 'IRError' makes it too.
--
-- By the text, since that is all the interpreter gives (its @raise@ sites, and
-- 'SPLL.IR.ADT.accessorMismatchMessage'). The reads of an
-- empty list are here although the surface's are total: only the compiler can put one
-- where it raises, and a raise is reported where a refusal would pass. Its other two
-- raises, @fromLeft@ and @fromRight@ of the wrong side, are the compiler's too.
--
-- The message of an @error@ must match as a whole: it may be empty, or begin like one of
-- the compiler's.
ownRaise :: Program -> String -> Bool
ownRaise p = \msg -> any (`isInfixOf` takeWhile (/= '\n') msg) partial || ownError p msg
  where
    partial = [ "No match in field accessor ", "head of an empty list", "tail of an empty list", thetaTreeTooSmall ]

-- | Is it an @error@ of the program's?
ownError :: Program -> String -> Bool
ownError p msg = any (`isSuffixOf` takeWhile (/= '\n') msg) (map ("Error during interpretation: " ++) (errorMessages p))

-- | The messages of the program's @error@s, the first line of each.
errorMessages :: Program -> [String]
errorMessages p = concatMap (errorsIn . snd) (functions p)
  where errorsIn e = [ takeWhile (/= '\n') m | Constant (VError m) <- [node e] ] ++ concatMap errorsIn (getSubExprs e)

-- | The parameter types of a binding, read off its leading lambdas.
paramTypes :: Expr -> [RType]
paramTypes (Expr ti (Lambda _ body)) = case rType ti of
  TArrow a _ -> a : paramTypes body
  _          -> []
paramTypes _ = []

-- | A fixed, small value of a type, for a function parameter: the oracle needs
-- *a* point to run each variant at, not a representative one. 'Nothing' for a
-- type that has no first-order value to give (an arrow, a symbol, an
-- unresolved type variable).
canonicalValue :: [ADTDecl] -> RType -> Maybe (GenericValue a)
canonicalValue decls = go (3 :: Int)
  where
    go _ TFloat = Just (VFloat 0.5)
    go _ TInt   = Just (VInt 1)
    go _ TBool  = Just (VBool True)
    go _ TUnit  = Just VUnit
    go _ (ListOf _) = Just (VList EmptyList)
    go d (Tuple a b) = VTuple <$> go d a <*> go d b
    go d (TEither a _) = VEither . Left <$> go d a
    go d (TADT n)
      | d > 0
      , Just decl <- find ((== n) . dataName) decls
      = case [ v | (c, fs) <- constructors decl
                 , Just v <- [VADT c <$> mapM (go (d - 1) . snd) fs] ] of
          (v : _) -> Just v
          []      -> Nothing
    go _ _ = Nothing

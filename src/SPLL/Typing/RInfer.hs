
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE GeneralizedNewtypeDeriving #-}

module SPLL.Typing.RInfer (
  RTypeError (..)
, Provenance (..)
, addRTypeInfo
, addRTypeInfoAt
, renderRTypeError
, tryAddRTypeInfo
) where

import Control.Monad.Except
import Control.Monad.State
import Control.Monad.Reader
import Control.Monad.Identity

import qualified Data.Set as Set

import Data.Foldable (foldl')
import Data.List (intercalate)
import qualified Data.Map as Map


import SPLL.Lang.Lang
import SPLL.Typing.Typing
import SPLL.Typing.RType
import SPLL.ReservedNames (distributionPrimitiveNames, perValueHelperSuffixes)
--import SPLL.Typing.PType( PType(..) )
import SPLL.InferenceRule
import PredefinedFunctions (globalFEnv, FPair(..), FDecl(..))
import SPLL.Lang.Types (FnDecl, FnSignature(..), ADTDecl, CompilerError, SourceSpan(..), Ascription(..), spanPretty)
import SPLL.Typing.AlgebraicDataTypes
import SPLL.Typing.Monomorphize (monomorphize)
import Data.Bifunctor
import Data.Graph (stronglyConnComp, flattenSCC)
import Control.Monad (replicateM, foldM, forM_, unless)

-- changes: in infer and inferProg; also changed TypeSigs to remove RType of main expression.

-- The typing environment is a plain Data.Map from variable name to its Scheme.
type TEnv = Map.Map Name Scheme

-- | Where a constraint came from, in the user's terms.
--
-- The solver used to carry a 'Maybe String' here that only ever held the name
-- of the inference phase that emitted the constraint (@"Apply"@, @"Constant"@,
-- @"inferResultingType"@) -- true, and of no use to anyone who did not write
-- this module. What a diagnostic needs instead is the *source* each side came
-- from, which is what this records.
data Provenance = Provenance
  { provSpan :: Maybe SourceSpan
  -- | A context chain, innermost first, in the shape of GHC's
  -- @In the expression: ...@ lines.
  , provContext :: [String]
  } deriving (Show, Eq)

-- | Build provenance from the expression that produced a constraint.
provenanceOf :: Expr -> Maybe Provenance
provenanceOf e = Just (Provenance (srcPos (ann e)) [describeExpr e])

-- | Name an expression the way a user would refer to it.
describeExpr :: Expr -> String
describeExpr (Expr _ (InjF (Named n) _)) = "the function '" ++ n ++ "'"
describeExpr (Expr _ (Var n)) = "the variable '" ++ n ++ "'"
describeExpr (Expr _ (Apply _ _)) = "a function application"
describeExpr (Expr _ (Lambda n _)) = "the lambda '\\" ++ n ++ " -> ...'"
describeExpr (Expr _ (Constant _)) = "a literal"
describeExpr (Expr _ (IfThenElse {})) = "an if-then-else"
describeExpr (Expr _ (ReadNN n _)) = "the neural network read 'readNN " ++ n ++ "'"
describeExpr (Expr _ (ThetaI _ i)) = "the parameter 'theta ... @ " ++ show i ++ "'"
describeExpr (Expr _ (Subtree _ i)) = "the subtree 'subtree ... @ " ++ show i ++ "'"

data RTypeError
  -- | Two types that failed to reconcile, the provenance of the constraint
  -- that met the contradiction, and, for a side that reached that constraint
  -- through the substitution rather than being written in it, that side's
  -- type and the provenance of the constraint that bound it (task
  -- type-error-blames-one-side-only).
  = UnificationFail RType RType (Maybe Provenance) [(RType, Provenance)]
  | InfiniteType TVarR RType
  | UnboundVariable String
  | UnificationMismatch [RType] [RType]
  | ExprInfo [String]
  | FalseParameterFail String
  -- | A class constraint met a type outside the class, and where the
  -- constrained use is in the source.
  | ClassConstraintViolation ClassConstraint RType (Maybe Provenance)
  | AmbiguousClassConstraint ClassConstraint
  deriving (Show, Eq)

-- | Inference monad
type Infer a = (ReaderT
                  TEnv             -- Typing TEnvironment
                  (StateT         -- Inference state
                  InferState
                  (Except         -- Inference errors
                    RTypeError))
                  a)              -- Result

-- | Inference state
-- Each collected class constraint carries the provenance of the use that
-- emitted it, so a violation is reported at that use.
data InferState = InferState { var_count :: Int, collectedClassConstraints :: [(ClassConstraint, Maybe Provenance)] }

-- | Initial inference state
initInfer :: InferState
initInfer = InferState { var_count = 0, collectedClassConstraints = [] }

data Constraint = Constraint RType RType (Maybe Provenance)
  deriving (Eq, Show)

type Unifier = (Subst, [Constraint])

-- | Constraint solver monad
type Solve a = ExceptT RTypeError Identity a

newtype Subst = Subst (Map.Map TVarR RType)
  deriving (Eq, Show, Monoid, Semigroup)

class Substitutable a where
  apply :: Subst -> a -> a
  ftv   :: a -> Set.Set TVarR

instance Substitutable Program where
  apply s (Program decls nns adtsDecl enc sigs) = Program (zip (map fst decls) (map (apply s . snd) decls)) nns adtsDecl enc sigs
  ftv _ = Set.empty

instance Substitutable Expr where
  apply s = tMap (apply s . getTypeInfo)
  ftv _ = Set.empty

instance Substitutable TypeInfo where
  apply s ti@(TypeInfo {rType=rt}) = setRType ti (apply s rt)
  ftv _ = Set.empty

instance Substitutable RType where
  apply _ TBool = TBool
  apply _ TInt = TInt
  apply _ TSymbol = TSymbol
  apply _ TFloat = TFloat
  apply _ TUnit = TUnit
  apply _ NullList = NullList
  apply _ BottomTuple = BottomTuple
  apply _ TThetaTree = TThetaTree
  apply _ (TADT ty) = TADT ty 
  apply s (ListOf t) = ListOf $ apply s t
  apply s (Tuple t1 t2) = Tuple (apply s t1) (apply s t2)
  apply s (TEither t1 t2) = TEither (apply s t1) (apply s t2)
  apply s (TTensor sh t) = TTensor sh (apply s t)
  apply s (TArrow t1 t2) = apply s t1 `TArrow` apply s t2
  apply (Subst s) t@(TVarR a) = Map.findWithDefault t a s
  apply s (GreaterType t1 t2) = apply s t1 `GreaterType` apply s t2
  apply _ NotSetYet = NotSetYet

  ftv (ListOf t) = ftv t
  ftv (Tuple t1 t2) = Set.union (ftv t1) (ftv t2)
  ftv (TEither t1 t2) = Set.union (ftv t1) (ftv t2)
  ftv (TTensor _ t) = ftv t
  ftv (TVarR a)       = Set.singleton a
  ftv (t1 `TArrow` t2) = ftv t1 `Set.union` ftv t2
  ftv (t1 `GreaterType` t2) = ftv t1 `Set.union` ftv t2
  ftv _ = Set.empty

instance Substitutable Scheme where
  apply (Subst s) (Forall as cs t) = Forall as (map (applyCC s') cs) (apply s' t)
                            where s' = Subst $ foldr Map.delete s as
  ftv (Forall as _ t) = ftv t `Set.difference` Set.fromList as

-- Apply a substitution to the TVarR inside a ClassConstraint (rename only).
-- If the substitution maps the TV to a concrete type (not another TVarR), we
-- intentionally leave the constraint with the original TV. checkClassConstraints
-- will apply the final Subst again at check time to resolve the concrete type.
-- Do NOT try to "complete" the check here — that is the check pass's job.
applyCC :: Subst -> ClassConstraint -> ClassConstraint
applyCC (Subst s) cc = case Map.lookup (constraintTV cc) s of
  Just (TVarR tv') -> replaceTV tv' cc
  _                -> cc   -- TV resolved to concrete type or is absent: leave for check pass
  where
    replaceTV tv' (CNum _)        = CNum tv'
    replaceTV tv' (CFractional _) = CFractional tv'
    replaceTV tv' (COrd _)        = COrd tv'
    replaceTV tv' (CEq _)         = CEq tv'
    replaceTV tv' (CDiscrete _)   = CDiscrete tv'

instance Substitutable Constraint where
   apply s (Constraint t1 t2 c) = Constraint (apply s t1) (apply s t2) c
   ftv (Constraint t1 t2 _) = ftv t1 `Set.union` ftv t2

instance Substitutable a => Substitutable [a] where
  apply = map . apply
  ftv   = foldr (Set.union . ftv) Set.empty

showConstraint :: Constraint -> String
showConstraint (Constraint a b Nothing) = prettyRType a ++ " :==: " ++ prettyRType b
showConstraint (Constraint a b (Just c)) =
  prettyRType a ++ " :==: " ++ prettyRType b ++ " (from " ++ intercalate ", " (provContext c) ++ ")"

-- | Render a type error the way GHC renders one: the position, the two types
-- that failed to reconcile, and a context chain of what the user wrote.
--
-- This is deliberately *not* a table of special cases keyed on pairs of types.
-- A rule that recognised, say, an ADT meeting a list and emitted bespoke prose
-- about cons patterns would improve exactly one program shape and would have to
-- be re-derived at the next site. Naming the source instead improves every
-- unification failure in the compiler at once, and lets the reader draw the
-- conclusion -- which is the whole point of task @opaque-user-facing-errors@.
renderRTypeError :: RTypeError -> String
renderRTypeError (UnificationFail t1 t2 prov origins) =
  unlines (provenanceLocation prov ++ [header] ++ provenanceLines prov
           ++ concatMap originLines origins
           ++ maybeNote)
  where
    header = "    Couldn't match type '" ++ prettyRType t1
               ++ "' with '" ++ prettyRType t2 ++ "'"
    -- The other side of the failure: where the type that arrived by
    -- substitution was introduced.
    originLines (t, o) =
      ("    The type '" ++ prettyRType t ++ "' arises from"
         ++ maybe "" ((" " ++) . (++ ":") . spanPretty) (provSpan o))
      : provenanceLines (Just o)
    -- A Maybe prints as the Either it is, a type the user of a total `head` or
    -- accessor never wrote. So this explains a type, not a program shape.
    maybeNote
      | isMaybe t1 /= isMaybe t2 =
          [ "    A type 'Either () a' is a Maybe: the answer of 'head', 'tail', 'fromLeft', 'fromRight' and"
          , "    of a field that not every constructor has. Take it apart with"
          , "      case e of { Just x -> ...; Nothing -> ... }"
          , "    or give a default with `fromMaybe d e`. A plain `x` is made one by `Just x`." ]
      | otherwise = []
    isMaybe t = case t of
      TEither TUnit _ -> True
      _ -> False
renderRTypeError (ClassConstraintViolation cc t prov) =
  unlines (provenanceLocation prov
           ++ ["    No instance for (" ++ className cc ++ " " ++ prettyRType t ++ ")"]
           ++ provenanceLines prov)
  where
    className c = case c of
      CNum _ -> "Num"
      CFractional _ -> "Fractional"
      COrd _ -> "Ord"
      CEq _ -> "Eq"
      CDiscrete _ -> "Discrete"
renderRTypeError e = show e

provenanceLocation :: Maybe Provenance -> [String]
provenanceLocation prov = case prov >>= provSpan of
  Just sp -> [spanPretty sp ++ ":"]
  Nothing -> []

-- | The context chain of a diagnostic. A node the parser synthesized names
-- the construct it was desugared from, so the chain never mentions a binder
-- the user never wrote.
provenanceLines :: Maybe Provenance -> [String]
provenanceLines prov = map ("      In " ++) (maybe [] provContext prov) ++ desugarNote
  where
    desugarNote = case prov >>= provSpan >>= spanDesugaredFrom of
      Just phrase -> ["      In " ++ phrase]
      Nothing -> []


--build the basic type environment: Take all invertible functions; ignore their inverses
basicTEnv :: [ADTDecl] -> TEnv
basicTEnv adtsDecl = Map.fromList $ (adtRTs ++ injFRTs ++ distRTs)
  where
    adtRTs = map (Data.Bifunctor.second toScheme) (concatMap implicitFunctionRTypes adtsDecl)
    injFRTs = map (\(name, FPair FDecl {contract=ty} _) -> (name, ty)) (globalFEnv adtsDecl)
    -- Distribution primitives are reserved-name Vars bound in the prelude; both draw a Float.
    distRTs = map (Data.Bifunctor.second toScheme) [ (n, TFloat) | n <- distributionPrimitiveNames ]
    -- plain RTypes as they exist in globalFEnv are implicitly forall'd. Make it explicit.
    toScheme :: RType -> Scheme
    toScheme rty = Forall freeVars [] rty
      where
        freeVars :: [TVarR]
        freeVars = Set.toList $ ftv rty


-- | Whether a type is an instance of a class. A type that still holds type
-- variables is judged by the rest of it: 'inferGeneralized' then leaves the
-- variables to the check of the cloned program, where they are resolved.
satisfiesClass :: [ADTDecl] -> ClassConstraint -> RType -> Bool
satisfiesClass decls cc ty = case cc of
  CNum _        -> ty `elem` [TFloat, TInt]
  CFractional _ -> ty == TFloat
  COrd _        -> ty `elem` [TFloat, TInt]
  CEq _         -> hasEquality decls ty
  CDiscrete _   -> case ty of { TADT _ -> True; _ -> ty `elem` [TBool, TSymbol, TInt] }

-- | After solving, check that all emitted class constraints are satisfied.
-- For each constraint, resolve the TVarR using the final substitution.
-- A still-free TV after solving means the type is ambiguous.
checkClassConstraints :: [ADTDecl] -> Subst -> [(ClassConstraint, Maybe Provenance)] -> Either RTypeError ()
checkClassConstraints decls subst cs = mapM_ check cs
  where
    check (cc, prov) =
      let tv = constraintTV cc
          resolved = apply subst (TVarR tv)
      in case resolved of
           TVarR _ -> Right ()  -- still free = genuinely polymorphic, constraint is deferred
           t       -> if satisfiesClass decls cc t
                      then Right ()
                      else Left $ ClassConstraintViolation cc t prov

addRTypeInfo :: Program -> Either CompilerError Program
addRTypeInfo = addRTypeInfoAt 0

-- | 'addRTypeInfo', with the solver dump gated on verbosity.
--
-- Inference is Hindley-Milner with let-generalisation of top-level
-- declarations ('inferGeneralized'), followed by 'monomorphize', which clones
-- every polymorphic declaration once per type it is used at, followed by the
-- monomorphic inference of the cloned program ('addRTypeInfoMono'), which
-- annotates every node. A program that types with one shared type per
-- declaration comes out of the clone step unchanged, so the last step types
-- it exactly as a monomorphic checker would; every diagnostic is the
-- generalising pass's (task rinfer-generalise-unconditionally).
--
-- The dump -- the pretty-printed declarations, every constraint, and the
-- leftover constraints after simplification -- used to be appended to *every*
-- type error: 88 lines of solver internals for a five-line program, none of it
-- meaningful to a user. It is a real debugging aid for someone working on this
-- module, so it is kept and moved behind @-v@ rather than deleted.
addRTypeInfoAt :: Int -> Program -> Either CompilerError Program
addRTypeInfoAt verbosity p = case generalised p of
  Left (GenError err) -> Left (renderRTypeError err)
  Left (GenSolveFailure err cs members) -> Left (renderRTypeError err ++ dump)
    where
      (subst, leftoverConstraints) = simplify (emptySubst, cs)
      showDecls ds = unlines (prettyPrintProgRTyOnly p { functions = ds })
      dump
        | verbosity < 1 = ""
        | otherwise =
            "\nprog = \n" ++ showDecls members
            ++ "\n\nconstraints = \n" ++ (unlines $ map showConstraint cs)
            ++ "\n\nsimplified prog = \n" ++ showDecls [ (n, apply subst e) | (n, e) <- members ]
            ++ "\n\nleftover constraints = \n" ++ (unlines $ map showConstraint leftoverConstraints)
  Right cloned -> addRTypeInfoMono verbosity cloned

-- | The monomorphic inference: every top-level declaration has one type,
-- shared by all of its uses. Runs on the output of 'monomorphize', where that
-- holds by construction; a rejection here is never expected.
addRTypeInfoMono :: Int -> Program -> Either CompilerError Program
addRTypeInfoMono verbosity p =
  case runInfer (basicTEnv (adts p)) (inferProg p) of
    Left err -> Left (renderRTypeError err)
    Right (cs, classCs, p2) -> case runSolve cs of
      Left err -> Left (renderRTypeError err ++ dump)
          where
            (subst, leftoverConstraints) = simplify (emptySubst, cs)
            dump
              | verbosity < 1 = ""
              | otherwise =
                  "\nprog = \n" ++ (unlines $ prettyPrintProgRTyOnly p2)
                  ++ "\n\nconstraints = \n" ++ (unlines $ map showConstraint cs)
                  ++ "\n\nsimplified prog = \n" ++ (unlines $ prettyPrintProgRTyOnly (subst `apply` p2))
                  ++ "\n\nleftover constraints = \n" ++ (unlines $ map showConstraint leftoverConstraints)
      Right subst -> case checkClassConstraints (adts p) subst classCs of
        Left err -> Left (renderRTypeError err)
        Right () -> Right (apply subst p2)

tryAddRTypeInfo :: Program -> Either RTypeError Program
tryAddRTypeInfo p = case generalised p of
  Left (GenError err) -> Left err
  Left (GenSolveFailure err _ _) -> Left err
  Right cloned -> tryAddRTypeInfoMono cloned

tryAddRTypeInfoMono :: Program -> Either RTypeError Program
tryAddRTypeInfoMono p@(Program _ _ adtsDecl _ _) = do
  (cs, classCs, prog) <- runInfer (basicTEnv adtsDecl) (inferProg p)
  subst <- runSolve cs
  checkClassConstraints adtsDecl subst classCs
  return $ apply subst prog

-- | Why the generalising pass rejected a program.
data GenFailure
  -- | A component's constraints have no solution: the error, and (for the
  -- @-v@ dump) the component's constraints and its members' bodies.
  = GenSolveFailure RTypeError [Constraint] [(String, Expr)]
  -- | Anything else: an unbound name, a class constraint violated.
  | GenError RTypeError

-- | Generalise, then clone: the untyped program 'addRTypeInfoMono' types.
-- 'monomorphize' failing is an internal inconsistency between it and
-- 'inferGeneralized', never a user error.
generalised :: Program -> Either GenFailure Program
generalised p =
  case runExcept (evalStateT (runReaderT (inferGeneralized p) (basicTEnv (adts p))) initInfer) of
    Left err -> Left (GenError err)
    Right (Left failure) -> Left failure
    Right (Right typed) -> case monomorphize p (Map.fromList typed) of
      Left msg -> error ("RInfer: " ++ msg)
      Right cloned -> Right cloned

-- | Hindley-Milner inference with let-generalisation of top-level
-- declarations. Declarations are processed in dependency order, one strongly
-- connected component of the call graph at a time: within a component every
-- member is monomorphic (so mutual recursion is at one type, as HM has it),
-- and after solving the component each member's type is generalised over all
-- of its free variables -- the environment of earlier components is closed,
-- so there is nothing to exclude. Class constraints on a generalised variable
-- become part of the scheme and are re-emitted, renamed, at each use by
-- 'instantiate'; the rest are checked against the component's substitution.
--
-- There is no monomorphism restriction: a nullary declaration with a
-- class-constrained type is generalised like any other and cloned per use
-- type. Every reference to a nullary declaration is already a call of its own
-- (a random one draws afresh), so a clone per type changes no law.
--
-- Answers each declaration's scheme and its typed body, in which a reference
-- to a polymorphic declaration carries the type of that one use.
inferGeneralized :: Program -> Infer (Either GenFailure [(String, (Scheme, Expr))])
inferGeneralized p = do
  Program decls _ adtsDecl _ _ <- addTVarsEverywhere p
  let declNames = Set.fromList (map fst decls)
      neuralEnv = map (\(a, b, _) -> (a, Forall [] [] b)) (neurals p)
      components = stronglyConnComp
        [ (d, n, Set.toList (Set.intersection declNames (freeVarsExpr e))) | d@(n, e) <- decls ]
      component done members = do
        tvs <- mapM (const fresh) members
        modify (\s -> s { collectedClassConstraints = [] })
        let polyEnv = [ (n, sc) | (n, (sc, _)) <- done ]
            monoEnv = zip (map fst members) (map (Forall [] []) tvs)
        cts <- mapM ((inTEnvF (polyEnv ++ monoEnv ++ neuralEnv) . infer adtsDecl) . snd) members
        let equalities = zipWith (\t1 t2 -> Constraint t1 t2 Nothing) tvs (map fst3cts cts)
        sigCs <- signatureConstraints (signatures p) (zip (map fst members) tvs)
        let cs = equalities ++ concatMap snd3cts cts ++ sigCs
        case runSolve cs of
          Left err -> return (Left (GenSolveFailure err cs (zip (map fst members) (map trd3cts cts))))
          Right subst -> do
            classCs <- gets collectedClassConstraints
            let resolved = [ (applyCC subst cc, apply subst (TVarR (constraintTV cc)), prov) | (cc, prov) <- classCs ]
            forM_ resolved $ \(cc, t, prov) -> case t of
              TVarR _ -> return ()
              _ -> unless (satisfiesClass adtsDecl cc t) (throwError (ClassConstraintViolation cc t prov))
            let generalise ty =
                  let vs = Set.toList (ftv ty)
                  in Forall vs [ cc | (cc, TVarR v, _) <- resolved, v `elem` vs ] ty
                typedMembers = [ (n, (generalise (apply subst tv), apply subst (trd3cts ct)))
                               | ((n, _), tv, ct) <- zip3 members tvs cts ]
            return (Right (done ++ typedMembers))
      step (Left failure) _ = return (Left failure)
      step (Right done) scc = component done (flattenSCC scc)
  foldM step (Right []) components

rtFromScheme :: Scheme -> RType
rtFromScheme (Forall _ _ rt) = rt

--TODO: Simply give everything a fresh var as a unified first pass.
inferProg :: Program -> Infer ([Constraint], Program)
inferProg p = do
  Program decls nns adtsDecl enc sigs <- addTVarsEverywhere p

  -- init type variable for all function decls beforehand so we can build constraints for
  -- calls between these functions
  tv_rev <- freshVars (length decls) []
  let tvs = reverse tv_rev
  -- build env from neurals
  let neurals_tvs = map (\(a, b, _) -> (a, Forall [] [] b)) (neurals p)
  -- env building with (name, scheme) for infer methods
  let func_tvs = zip (map fst decls) (map (Forall [] []) tvs)
  let typeEnv = func_tvs ++ neurals_tvs
  -- infer the type and constraints of the declaration expressions
  cts <- mapM ((inTEnvF typeEnv . infer adtsDecl) . snd) decls
  -- building the constraints that the built type variables of the functions equal
  -- the inferred function type
  let tcs = zipWith (\t1 t2 -> Constraint t1 t2 Nothing) (map (rtFromScheme . snd) func_tvs) (map fst3cts cts)
  sigCs <- signatureConstraints sigs [ (n, rtFromScheme sc) | (n, sc) <- func_tvs ]
  -- combine all constraints
  return (tcs ++ concatMap snd3cts cts ++ sigCs, Program (zip (map fst decls) (map trd3cts cts)) nns adtsDecl enc sigs)

-- | A type signature constrains its definition's type to the declared one
-- (task per-value-query-over-enumerated-slot). A 'NotSetYet' in a signature
-- is a hole, a fresh variable: the compiler gives the helper definitions it
-- derives for a per-value function signatures that pin only what it knows.
-- A user-written signature has no holes (the parser cannot produce one).
-- These constraints go last, so a definition that disagrees with its
-- signature is reported at the signature rather than at whichever literal
-- happened to be solved second.
signatureConstraints :: [FnSignature] -> [(String, RType)] -> Infer [Constraint]
signatureConstraints sigs declTypes = sequence
  [ do declared <- fillHoles (sigType sig)
       return (Constraint t declared (Just (Provenance Nothing ["the type signature of '" ++ writtenBy (sigName sig) ++ "'"])))
  | sig <- sigs, Just t <- [lookup (sigName sig) declTypes] ]
  where
    -- A per-value helper's signature is derived from the user's signature of
    -- the marked function, so a clash with it is reported against that one:
    -- the helper's own component can be solved first, and its name is not one
    -- the user wrote.
    writtenBy n = case [ sigName s | s <- sigs, not (null (sigEnumerated s))
                                   , suffix <- perValueHelperSuffixes, n == sigName s ++ suffix ] of
      (user : _) -> user
      [] -> n

-- | A stated type with a fresh variable for each 'NotSetYet' in it.
fillHoles :: RType -> Infer RType
fillHoles ty = case ty of
  NotSetYet -> fresh
  TArrow a b -> TArrow <$> fillHoles a <*> fillHoles b
  Tuple a b -> Tuple <$> fillHoles a <*> fillHoles b
  TEither a b -> TEither <$> fillHoles a <*> fillHoles b
  ListOf a -> ListOf <$> fillHoles a
  other -> return other

addTVarsEverywhere :: Program -> Infer Program
addTVarsEverywhere (Program decls nns adtsDecl enc sigs) = do
    newdecls <- mapM addTVarsToDecl decls
    return (Program newdecls nns adtsDecl enc sigs)
  where
    addTVarsToDecl :: FnDecl -> Infer FnDecl
    addTVarsToDecl (name, expr) = do
      e2 <- tMapM replaceIfUnset expr
      return (name, e2)
    replaceIfUnset :: Expr -> Infer TypeInfo
    replaceIfUnset expr = case rType $ getTypeInfo expr  of
      NotSetYet -> do
        tvar <- fresh
        return $ setRType (getTypeInfo expr) tvar
      _ -> return $ getTypeInfo expr

specialTreatment :: Expr -> Bool
specialTreatment e = toStub e `elem` [StubConstant, StubLambda, StubVar, StubApply, StubInjF, StubReadNN]

-- | The type of an expression, the constraints on it, and the expression
-- annotated. A type the source states for it ('ascription') is one more
-- constraint.
infer :: [ADTDecl] ->  Expr -> Infer (RType, [Constraint], Expr)
infer adtsDecl expr = case ascription (ann expr) of
  Nothing -> inferNode adtsDecl expr
  Just (Ascription stated at) -> do
    (ty, cs, typed) <- inferNode adtsDecl expr
    declared <- fillHoles stated
    let c = Constraint declared ty (Just (Provenance (Just at) [describeExpr expr]))
    return (ty, c : cs, Expr (ann typed) { ascription = Nothing } (node typed))

--TODO: Error on ambiguous InferenceRule
inferNode :: [ADTDecl] ->  Expr -> Infer (RType, [Constraint], Expr)
--infer expr | trace (show expr ++ show (specialTreatment expr) ++ show (solvesSimply expr)) False = undefined
inferNode adtsDecl expr
    | specialTreatment expr =
      --we're dealing with StubConstant here.
      case expr of
        (Expr ty (Constant val)) -> do
          tVal <- freshenNullLists (getRType val)
          let constraint = Constraint (rType ty) tVal (provenanceOf expr)
          return (rType ty, [constraint], expr)
        (Expr ti (Lambda name inExpr)) -> do
          -- rare case of needing an extra TV, because the var doesn't get one initially
          tv <- fresh
          -- give the lambda var a tv, with that TEnv infer the lambda expression
          (functionTy, cs, inExprTy) <- inTEnvF [(name, Forall [] [] tv)] (infer adtsDecl inExpr)
          -- resulting type is tv -> functionTy; propagate constraints from inner Expr.
          return (tv `TArrow` functionTy, cs, Expr (setRType ti (tv `TArrow` functionTy)) (Lambda name inExprTy))
        (Expr ti (Var name)) -> do
          t <- lookupTEnv (provenanceOf expr) name
          return (t, [], Expr (setRType ti t) (Var name))
        (Expr ti (Apply func arg)) -> do
          (funcTy, c1, funcExprTy) <- infer adtsDecl func
          (argTy, c2, argExprTy) <- infer adtsDecl arg
          let argConstraint = Constraint funcTy (argTy `TArrow` (rType ti)) (provenanceOf expr)
          return (rType ti, [argConstraint] ++ c1 ++ c2, Expr ti (Apply funcExprTy argExprTy))
          --expr `usingScheme` (Forall [TV "a", TV "b"] (((TVarR $ TV "a") `TArrow` (TVarR $ TV "b")) `TArrow` (TVarR $ TV "a") `TArrow` (TVarR $ TV "b")))
        e@(Expr _ (InjF (Named name) _)) ->
          case lookup name (globalFEnv adtsDecl) of
            Just (FPair FDecl {contract=scheme} _) -> usingScheme adtsDecl e scheme
            Nothing -> throwError $ UnboundVariable ("InjF " ++ name)
        (Expr ti (ReadNN name sym)) -> do
          t <- lookupTEnv (provenanceOf expr) name
          (symTy, c1, symTyExpr) <- infer adtsDecl sym
          let argConstraint = Constraint t (symTy `TArrow` (rType ti)) (provenanceOf expr)
          return (rType ti, [argConstraint] ++ c1, Expr ti (ReadNN name symTyExpr))
        -- 'specialTreatment' is the guard on this branch; the two must list the
        -- same stubs, so a node reaching here means one of them was extended
        -- without the other.
        e -> error ("infer: " ++ show (toStub e) ++ " passes specialTreatment but has no case in it")
    | solvesSimply expr =
        let
          plausibleAlgs = filter (checkExprMatches expr) allAlgorithms
          --since we don't care about ambiguous inference rules (i.e. multiple plausible rules)
          -- we just make sure that they agree on resulting types.
          allSchemesEq = all (\alg -> assumedRType (head plausibleAlgs) == assumedRType alg) (tail plausibleAlgs)
          scheme = assumedRType (head plausibleAlgs)
        in
          if not allSchemesEq
            then error ("unviable Inference Rule configuration" ++ (show $ map algName plausibleAlgs))
            else
              -- use ForAll scheme from InferenceRule.
              usingScheme adtsDecl expr scheme
    | otherwise = error ("no inference implemented for " ++ show expr)

usingScheme :: [ADTDecl] ->  Expr -> Scheme -> Infer (RType, [Constraint], Expr)
usingScheme adtsDecl expr scheme = do
  -- use ForAll scheme from InferenceRule.
  let subexprs = getSubExprs expr
  tuples <- mapM (infer adtsDecl) subexprs
  let localConstraints = concatMap snd3cts tuples
  let subExprTypes = map fst3cts tuples
  let typedSubExprs = map trd3cts tuples
  rescoped <- rescope (provenanceOf expr) scheme
  (resultingtype, recursiveConstraints) <- inferResultingType (provenanceOf expr) rescoped subExprTypes
  return (resultingtype, recursiveConstraints ++ localConstraints, reformExpr expr typedSubExprs resultingtype)

solvesSimply :: Expr -> Bool
solvesSimply e = (not (null plausibleAlgs)) && (not ((toStub e) == StubConstant))
  where
    plausibleAlgs = filter (checkExprMatches e) allAlgorithms

--put all new TVars into a scheme
--TODO: could probably be reduced to instantiate, depending on context.
rescope :: Maybe Provenance -> Scheme -> Infer Scheme
rescope prov (Forall tvars cs rty) = do
  newTVars <- mapM (const fresh) tvars
  let newvars = map unwrap newTVars
  let substitution = Subst $ Map.fromList (zip tvars newTVars)
  let substituted = apply substitution rty
  let renamedCs = map (applyCC substitution) cs
  -- Emit class constraints so they can be checked post-solve
  modify (\s -> s { collectedClassConstraints = map (\cc -> (cc, prov)) renamedCs ++ collectedClassConstraints s })
  return (Forall newvars renamedCs substituted)
    where unwrap (TVarR tv) = tv
          -- 'fresh' only ever yields a type variable.
          unwrap t = error ("rescope: fresh produced " ++ show t ++ ", not a type variable")

-- instantiate a Scheme: Substitute each ForAll'd TV with a fresh var.
instantiate :: Maybe Provenance -> Scheme -> Infer RType
instantiate prov (Forall as cs t) = do
    as2 <- mapM (const fresh) as
    let s = Subst $ Map.fromList $ zip as as2
    -- Emit renamed class constraints so they can be checked post-solve
    let renamedCs = map (applyCC s) cs
    modify (\s' -> s' { collectedClassConstraints = map (\cc -> (cc, prov)) renamedCs ++ collectedClassConstraints s' })
    return $ apply s t

-- into an existing expression, replace a subexpresison and rtype.
reformExpr :: Expr -> [Expr] -> RType -> Expr
reformExpr original subexprs ownTy = tMapHead (const newTy) $ setSubExprs original subexprs
  where
    newTy = setRType (getTypeInfo original) ownTy

--take a scheme like Forall [a,b,c] (a -> b -> c) and apply a list of types Int, Float to the scheme.
-- should yield (c, [a=Int, b=Float])
inferResultingType :: Maybe Provenance -> Scheme -> [RType] -> Infer (RType, [Constraint])
inferResultingType _ (Forall _ _ rtype) [] = return (rtype, [])
inferResultingType prov (Forall vars _ (TArrow fromTy toTy)) (fstTy:rtypes2) =
  do
    let constraint = Constraint fromTy fstTy prov
    -- Class constraints (cs) are emitted by rescope before inferResultingType runs;
    -- the recursive Scheme here is for type application only, not re-emission.
    (resultingType, moreConstraints) <- inferResultingType prov (Forall vars [] toTy) rtypes2
    return (resultingType, constraint:moreConstraints)
inferResultingType prov (Forall vars _ fTy) (fstTy:rtypes2) = do
  --introduce a new TV for the result.
  resultingTV <- fresh
  let constraint = Constraint fTy (fstTy `TArrow` (resultingTV)) prov
  -- Class constraints (cs) are emitted by rescope before inferResultingType runs;
  -- the recursive Scheme here is for type application only, not re-emission.
  (resultingType, moreConstraints) <- inferResultingType prov (Forall vars [] resultingTV) rtypes2
  return (resultingType, constraint:moreConstraints)
--inferResultingType a b = error ("undefined inferResulting from " ++ show a ++ " //// " ++ show b)


-- | Extend type TEnvironment
inTEnvF :: [(Name, Scheme)] -> Infer a -> Infer a
inTEnvF bindings m = local (\env -> foldl' (\e (x, sc) -> Map.insert x sc e) env bindings) m

-- | Lookup type in the TEnvironment
lookupTEnv :: Maybe Provenance -> Name -> Infer RType
lookupTEnv prov x = do
  env <- ask
  case Map.lookup x env of
      Nothing   ->  throwError $ UnboundVariable x
      Just s    ->  do t <- instantiate prov s
                       return t

fst3cts ::  (RType, [Constraint], Expr) -> RType
fst3cts (t, _, _) = t
snd3cts ::  (RType, [Constraint], Expr) -> [Constraint]
snd3cts (_, cts, _) = cts
trd3cts ::  (RType, [Constraint], Expr) -> Expr
trd3cts (_, _, e) = e

-------------------------------------------------------------------------------
-- Type Variable management
-------------------------------------------------------------------------------
letters :: [String]
letters = [1..] >>= flip replicateM ['a'..'z']

fresh :: Infer RType
fresh = do
    s <- get
    put s{var_count = var_count s + 1}
    return $ TVarR $ TV (letters !! var_count s)

-- | A literal's type with every empty list given a fresh element type:
-- @[]@ is @[a]@, not 'NullList'. 'unifies' accepts @ListOf _ ~ NullList@
-- without binding anything, so a type variable met first by a 'NullList'
-- stayed 'NullList' and never learnt the element type a later constraint
-- supplied (an @if@ whose then-arm is @[]@ and whose else-arm is a nested
-- @if@ over @[Float]@ was typed @[]@; task
-- list-signature-rejected-when-empty-arm-first). Likewise a 'NotSetYet' the
-- value cannot speak to (the absent side of an Either literal @Left True@, the
-- element of an 'AnyList') is a fresh variable: as a concrete type it unified
-- with nothing, not even itself (task either-literal-constant-untyped-side).
freshenNullLists :: RType -> Infer RType
freshenNullLists t = case t of
  NullList -> ListOf <$> fresh
  NotSetYet -> fresh
  ListOf a -> ListOf <$> freshenNullLists a
  Tuple a b -> Tuple <$> freshenNullLists a <*> freshenNullLists b
  TEither a b -> TEither <$> freshenNullLists a <*> freshenNullLists b
  _ -> return t

freshVars :: Int -> [RType] -> Infer [RType]
freshVars 0 rts = do
    return rts
freshVars n rts = do
    s <- get
    put s{var_count = var_count s + 1}
    freshVars (n - 1)  (TVarR (TV (letters !! var_count s)):rts)


-- | Run the inference monad
runInfer :: TEnv -> Infer ([Constraint], Program) -> Either RTypeError ([Constraint], [(ClassConstraint, Maybe Provenance)], Program)
runInfer env m = runExcept $ do
  (result, finalState) <- runStateT (runReaderT m env) initInfer
  let (cs, prog) = result
  return (cs, collectedClassConstraints finalState, prog)


-------------------------------------------------------------------------------
-- Constraint Solver
-------------------------------------------------------------------------------

-- | The empty substitution
emptySubst :: Subst
emptySubst = mempty

-- | Compose substitutions
compose :: Subst -> Subst -> Subst
(Subst s1) `compose` (Subst s2) = Subst $ Map.map (apply (Subst s1)) s2 `Map.union` s1

-- | Run the constraint solver
runSolve :: [Constraint] -> Either RTypeError Subst
runSolve cs = runIdentity $ runExceptT $ solver Map.empty emptySubst [ (c, c) | c <- cs ]

-- same logic as a constraint solver,
-- except it skips but records all failing constraints
-- and produces a somewhat-informative substitution
simplify :: Unifier -> Unifier
simplify (su, []) = (su, [])
simplify (su, ((Constraint t1 t2 c): cs0)) =
  case runIdentity $ runExceptT $ unifies c t1 t2 of
    -- can't simplify the t1, t2 constraint, put it in the unusable bin.
    Left _ -> addLeftoverConstraint (simplify (su, cs0)) (Constraint t1 t2 c)
    Right newSubst -> simplify (newSubst `compose` su, apply newSubst cs0)
  where
    addLeftoverConstraint :: Unifier -> Constraint -> Unifier
    addLeftoverConstraint (suDecl, cs) cs2 = (suDecl, cs2:cs)

-- | Which constraint bound each type variable, and to what (before any later
-- substitution). Consulted only to explain a failure.
type BindingOrigins = Map.Map TVarR (RType, Maybe Provenance)

-- Unification solver.
--
-- Each pending constraint is kept twice: as emitted, and with the
-- substitution so far applied. Only the second takes part in unification.
-- The first, together with 'BindingOrigins', lets a failure name the source of
-- a side that is not written in the failing constraint but reached it through
-- a variable some earlier constraint bound (task
-- type-error-blames-one-side-only): GHC's "arising from" for the other side.
solver :: BindingOrigins -> Subst -> [(Constraint, Constraint)] -> Solve Subst
solver _ su [] = return su
solver origins su ((original, Constraint t1 t2 prov) : cs0) = do
  su1@(Subst bound) <- unifies prov t1 t2 `catchError` (throwError . explainFailure origins original (Constraint t1 t2 prov))
  let origins' = Map.union origins (Map.map (\t -> (t, prov)) bound)
  solver origins' (su1 `compose` su) [ (o, apply su1 c) | (o, c) <- cs0 ]

-- | Attach, to a unification failure, where each failing side that arrived
-- by substitution came from.
--
-- The failing types are subterms of the substituted constraint. At the same
-- position in the emitted constraint sits either the type as written (the
-- constraint's own provenance already names it) or a type variable; for a
-- variable, the binding chain in 'BindingOrigins' leads to the constraint that
-- introduced the type's outermost constructor.
explainFailure :: BindingOrigins -> Constraint -> Constraint -> RTypeError -> RTypeError
explainFailure origins (Constraint o1 o2 _) (Constraint c1 c2 _) (UnificationFail a b prov []) =
  UnificationFail a b prov (dedupe (concatMap sideOrigin [a, b]))
  where
    sideOrigin x =
      [ (x, o) | orig <- correspondents x (o1, c1) ++ correspondents x (o2, c2)
               , Just o <- [originOf (Set.empty :: Set.Set TVarR) orig x]
               , Just o /= prov ]
    dedupe = foldr (\e acc -> if snd e `elem` map snd acc then acc else e : acc) []
    -- Subterms of the emitted type at positions where the substituted type is x.
    correspondents x (o, c)
      | c == x = [o]
      | otherwise = case (o, c) of
          (ListOf o', ListOf c') -> correspondents x (o', c')
          (Tuple oa ob, Tuple ca cb) -> correspondents x (oa, ca) ++ correspondents x (ob, cb)
          (TEither oa ob, TEither ca cb) -> correspondents x (oa, ca) ++ correspondents x (ob, cb)
          (TArrow oa ob, TArrow ca cb) -> correspondents x (oa, ca) ++ correspondents x (ob, cb)
          (GreaterType oa ob, GreaterType ca cb) -> correspondents x (oa, ca) ++ correspondents x (ob, cb)
          (TTensor _ o', TTensor _ c') -> correspondents x (o', c')
          _ -> []
    -- Follow variable-to-variable bindings to the one that gave the type its
    -- shape.
    originOf seen (TVarR v) x
      | v `Set.member` seen = Nothing
      | otherwise = case Map.lookup v origins of
          Just (TVarR w, _) -> originOf (Set.insert v seen) (TVarR w) x
          Just (_, o) -> o
          Nothing -> Nothing
    originOf _ _ _ = Nothing
explainFailure _ _ _ err = err

-- The 'Maybe Provenance' is carried purely so that a failure can say where the
-- constraint came from; it takes no part in unification itself.
unifies :: Maybe Provenance -> RType -> RType -> Solve Subst
unifies _ t1 t2 | t1 `matches` t2 = return emptySubst
unifies _ (Tuple _ _) BottomTuple = return emptySubst
unifies _ BottomTuple (Tuple _ _) = return emptySubst
unifies _ (ListOf _) NullList = return emptySubst
unifies _ NullList (ListOf _) = return emptySubst
unifies p (ListOf t1) (ListOf t2) = unifies p t1 t2
unifies p t1 (GreaterType (TVarR v) t3) = if t1 `matches` t3 then v `bind` t1 else
  throwError $ UnificationFail t1 t3 p []
unifies p t1 (GreaterType t3 (TVarR v)) = if t1 `matches` t3 then v `bind` t1 else
  throwError $ UnificationFail t1 t3 p []
unifies p (TVarR v) (GreaterType t2 t3) = case greaterType t2 t3 of
  Nothing -> throwError $ UnificationFail t2 t3 p []
  Just t -> v `bind` t
unifies p t1 (GreaterType t2 t3) = if t1 `matches` t2 && t2 `matches` t3 then return emptySubst else
  (case greaterType t2 t3 of
    Nothing -> throwError $ UnificationFail t1 (GreaterType t2 t3) p []
    Just tt -> if t1 `matches` tt then return emptySubst else throwError $  UnificationFail t1 (GreaterType t2 t3) p [])
unifies _ (TVarR v) t = v `bind` t
unifies _ t (TVarR v) = v `bind` t
unifies p (TArrow t1 t2) (TArrow t3 t4) = unifyMany p [t1, t2] [t3, t4]
unifies p (Tuple t1 t2) (Tuple t3 t4) = unifyMany p [t1, t2] [t3, t4]
unifies p (TEither t1 t2) (TEither t3 t4) = unifyMany p [t1, t2] [t3, t4]
-- Monomorphic shapes (design tensors-in-core-language §2.4): equal shapes unify
-- their element types; anything else -- a different extent, a different rank --
-- is a failure naming both whole tensor types, so the diagnostic shows both
-- shapes. No shape variables, no rank polymorphism, no broadcasting.
unifies p t1@(TTensor s1 e1) t2@(TTensor s2 e2)
  | s1 == s2  = unifies p e1 e2 `catchError` \_ -> throwError (UnificationFail t1 t2 p [])
  | otherwise = throwError (UnificationFail t1 t2 p [])
unifies p t1 t2 = throwError $ UnificationFail t1 t2 p []

unifyMany :: Maybe Provenance -> [RType] -> [RType] -> Solve Subst
unifyMany _ [] [] = return emptySubst
unifyMany p (t1 : ts1) (t2 : ts2) =
  do su1 <- unifies p t1 t2
     su2 <- unifyMany p (apply su1 ts1) (apply su1 ts2)
     return (su2 `compose` su1)
unifyMany _ t1 t2 = throwError $ UnificationMismatch t1 t2

bind ::  TVarR -> RType -> Solve Subst
bind a t | t `matches` TVarR a = return emptySubst
         | occursCheck a t     = throwError $ InfiniteType a t
         | otherwise           = return (Subst $ Map.singleton a t)

occursCheck ::  Substitutable a => TVarR -> a -> Bool
occursCheck a t = a `Set.member` ftv t

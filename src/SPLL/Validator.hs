module SPLL.Validator (
  validateProgram
) where
import SPLL.Lang.Types (Program(..), GenericValue(..), FnDecl, NeuralDecl, MultiValue, GenericMultiValue(..), ADTDecl(..))
import SPLL.Lang.Lang (Expr(..), ExprF(..), getSubExprs, getFunctionNames, InjFName(..), isNeuralInputType, containsTensor, prettyRType, resolveNeuralAnnotation)
import SPLL.Typing.RType (RType(..), shapeRank)
import Data.Maybe (isJust, isNothing)
import PredefinedFunctions (globalFEnv, parameterCount)
import Data.List ((\\), intersect, groupBy, sortOn, nub, intercalate)
import Data.Function (on)
import PrettyPrint (pPrintValue)
import SPLL.ReservedNames (distributionPrimitiveNames, internalNameReason, groupNameCollisions)

-- This function returns nothing if the program is valid and an error else
validateProgram :: Program -> Either String ()
-- We sequence the either monads so we either have a list of errors(Lefts) or discard the Rights
validateProgram p@Program{functions=fn, neurals=nrls, writeLogitsDecls=enc, adts=adtsDecl} = sequence_ (validateMainExists fn : validateReservedNames p : validateNoNameCollisions adtsDecl fn : validateWriteLogitsDecls enc : map (validateNeuralShape adtsDecl) nrls ++ map (validateAnnotation adtsDecl enc) nrls ++ [ validateValues "writeLogits" mv | (_, mv) <- enc ] ++ exprValidations)
  where
    -- Validate all expressions potentially unsing the context of their top level declaration and their program
    exprValidations = concatMap (\(_, expr) -> validateAllSubexpressions p expr expr) fn
    -- All Results from all subexpressions
    validateAllSubexpressions :: Program -> Expr -> Expr -> [Either String ()]
    validateAllSubexpressions prog topLevel expr = validateExpression prog topLevel expr : concatMap (validateAllSubexpressions prog topLevel) (getSubExprs expr)

-- | The PartitionPlan annotation registry (explicit "neural writeLogits :: T of M"
-- declarations, plus sugar from every NeuralDecl's "of" clause) may register a given
-- RType at most once: two differing MultiValue annotations for the same type is a
-- loud, hard error. Identical re-registrations (e.g. a read-logits network's own "of" clause
-- agreeing with an explicit "neural writeLogits" entry for the same type) are not a conflict.
validateWriteLogitsDecls :: [(RType, MultiValue)] -> Either String ()
validateWriteLogitsDecls decls = mapM_ checkGroup grouped
  where
    grouped = groupBy ((==) `on` fst) (sortOn fst decls)
    checkGroup g = case nub (map snd g) of
      (_:_:_) -> Left ("Compiler Error: conflicting PartitionPlan annotations for type "
                        ++ show (fst (head g)) ++ ": " ++ show (map snd g)
                        ++ ". One type has one registered layout. A function whose output "
                        ++ "reaches outside it (a sum of two digits) needs no wider declaration: "
                        ++ "its writeLogits is laid out over its own output values.")
      _ -> Right ()

-- | A neural declaration forward-declares the read-logits network (input -> target): NN1,
-- whose logits SPLL reads. The input is an opaque @Symbol@ handle, a @Float@, a shaped
-- @Tensor[s] t@, or a tuple of those ('isNeuralInputType'; task
-- tensor-type-shaped-neural-inputs). The reverse (source -> Symbol) shape used to name a
-- second, external network (NN2) with no SPLL call site; that role has been removed, and
-- the logit-vector bridge it tried to host now lives on the value-producing SPLL function
-- instead. Reject the reverse shape with a pointer at the registry syntax that covers the
-- only job it still had (registering a type's logit layout). Which tensor-typed /outputs/
-- are admitted is 'validateNeuralTarget''s call.
validateNeuralShape :: [ADTDecl] -> NeuralDecl -> Either String ()
validateNeuralShape decls (name, TArrow TSymbol target, _) = validateNeuralTarget decls name target
validateNeuralShape _ (name, TArrow _ TSymbol, _) =
  Left ("Compiler Error: neural declaration '" ++ name ++ "' has the form (source -> Symbol), "
        ++ "which is no longer supported. To register a logit layout "
        ++ "for a type, write `neural writeLogits :: <type> of <multivalue>`; the logit vector for a "
        ++ "value is generated on the SPLL function that produces it.")
validateNeuralShape decls (name, TArrow inp target, _)
  | isNeuralInputType inp = validateNeuralTarget decls name target
  | otherwise =
      Left ("Compiler Error: neural declaration '" ++ name ++ "' takes an input of type "
            ++ prettyRType inp ++ ", but a network's input must be Symbol, Float, a "
            ++ "Tensor[...] of a scalar, or a tuple of those.")
validateNeuralShape _ (name, ty, _) =
  Left ("Compiler Error: neural declaration '" ++ name ++ "' has type " ++ show ty
        ++ ", but neural declarations must have the form (input -> target).")

-- | The annotation of a network's output as every consumer reads it: written, or derived
-- from the type where it is left out. One that can't be derived is reported by those.
validateAnnotation :: [ADTDecl] -> [(RType, MultiValue)] -> NeuralDecl -> Either String ()
validateAnnotation decls registry nrl@(name, _, _) =
  either (const (Right ())) (validateValues name) (resolveNeuralAnnotation decls registry nrl)

-- | A network has to have a value to answer with: a slot without one leaves the sampler nothing
-- to draw, and a registered layout without a place for the output. And each value has one
-- weight: of two equal ones the density would read the first, and the sampler draw both.
validateValues :: String -> MultiValue -> Either String ()
validateValues name annotation = case annotation of
  MultiDiscretes [] -> none
  MultiDiscretes vs | (v : _) <- vs \\ nub vs -> twice (pPrintValue v)
  MultiTuple a b -> validateValues name a >> validateValues name b
  MultiEither a b -> validateValues name a >> validateValues name b
  MultiADT [] -> none
  MultiADT cs
    | (c : _) <- map fst cs \\ nub (map fst cs) -> twice c
    | otherwise -> mapM_ (mapM_ (validateValues name) . snd) cs
  _ -> Right ()
  where
    none = Left ("Compiler Error: the neural declaration '" ++ name ++ "' leaves a slot of its type without a value. "
                 ++ "An 'of' clause must list at least one value or constructor for each slot, e.g. of [0, 1], and a "
                 ++ "recursive type needs a constructor that doesn't recurse.")
    twice v = Left ("Compiler Error: the 'of' clause of the neural declaration '" ++ name ++ "' lists " ++ v ++ " twice for one slot.")

-- | The tensors a neural output may hold (task tensor-gaussian-heads-rd-diffusion):
-- a rank-1 @Tensor[n] Float@, a diagonal Gaussian head, as the whole output or
-- a tuple field of it. Refused, each with its own diagnostic:
--
-- * a tensor over any other element type: only a Float tensor is a
--   probabilistic output (decision C of design tensors-in-core-language); an
--   @Int@/@Bool@ tensor would otherwise be planned as @numel@ enumerations.
-- * a tensor of rank above 1: the text backends render rank-1 tensor values
--   only (task tensor-values-beyond-rank1-in-text-backends).
-- * a tensor under an @Either@, a list or an ADT field (resolved against the
--   program's @data@ declarations): the sum-type plans, their writeLogits and
--   the plan-guided engines have no tensor case.
validateNeuralTarget :: [ADTDecl] -> String -> RType -> Either String ()
validateNeuralTarget decls name target = go target
  where
    go (Tuple a b) = go a >> go b
    go t@(TTensor sh e)
      | e /= TFloat =
          Left ("Compiler Error: neural declaration '" ++ name ++ "' has the output type "
                ++ prettyRType target ++ "; a tensor-valued neural output must be a Float tensor "
                ++ "(a diagonal Gaussian head), but " ++ prettyRType t ++ " has " ++ prettyRType e
                ++ " elements. Only Float tensors are probabilistic outputs.")
      | shapeRank sh /= 1 =
          Left ("Compiler Error: neural declaration '" ++ name ++ "' has the output type "
                ++ prettyRType target ++ "; a tensor-valued neural output must have rank 1, but "
                ++ prettyRType t ++ " has rank " ++ show (shapeRank sh) ++ ".")
      | otherwise = Right ()
    go t
      | containsTensor decls t =
          Left ("Compiler Error: neural declaration '" ++ name ++ "' has the output type "
                ++ prettyRType target ++ "; a tensor-valued neural output may only be the whole "
                ++ "output or a tuple field of it, not inside an Either, a list or an ADT field.")
      | otherwise = Right ()

-- A program must declare a "main" function, as it is the entry point compiled
-- to the generate/probability/integrate functions invoked by runGen/runProb/runInteg.
validateMainExists :: [FnDecl] -> Either String ()
validateMainExists fn
  | "main" `elem` map fst fn = Right ()
  | otherwise = Left "Compiler Error: Program has no 'main' function defined."

-- | Reject a program that uses a name the compiler claims for itself (design
-- reserved-name-registry; the registry is 'SPLL.ReservedNames'). The parser
-- already refuses such a name as it reads it; this is the check for an AST
-- built any other way, and the only place the /derived group/ collisions can
-- be seen, since they need every declaration at once: a function @n_auto@
-- beside a neural declaration @n@, or @f_map@ beside @f@, lands on a group name
-- the compiler generates, and the second definition silently replaced the
-- first in the emitted Python.
--
-- Checked: every top-level definition, every binder (parameter or @draw@),
-- every neural declaration, and every constructor and field a @data@
-- declaration introduces.
validateReservedNames :: Program -> Either String ()
validateReservedNames Program{functions=fn, neurals=nrls, adts=adtsDecl} =
  case [ (n, what, why) | (n, what) <- introduced, Just why <- [internalNameReason n] ] of
    ((n, what, why) : _) ->
      Left ("Compiler Error: " ++ what ++ " '" ++ n ++ "' uses a reserved name: " ++ why ++ ". Rename it.")
    [] -> case groupNameCollisions (map fst fn) neuralNames of
      ((derived, owner) : _) ->
        Left ("Compiler Error: the definition '" ++ derived ++ "' collides with the name the compiler generates for "
              ++ owner ++ ". Rename one of them.")
      [] -> Right ()
  where
    neuralNames = [ n | (n, _, _) <- nrls ]
    introduced =
      [ (n, "the definition") | (n, _) <- fn ]
      ++ [ (n, "the neural declaration") | n <- neuralNames ]
      ++ [ (b, "the binder") | (_, body) <- fn, b <- declaredVariables body ]
      ++ [ (c, "the constructor") | ADTDecl{constructors = cs} <- adtsDecl, (c, _) <- cs ]
      ++ [ (f, "the field") | ADTDecl{constructors = cs} <- adtsDecl, (_, fields) <- cs, (f, _) <- fields ]

-- | Every name a @data@ declaration puts into the global function
-- environment (a constructor, its @is\<Ctor\>@ predicate, or a field
-- accessor), labeled with where it came from. Every occurrence is kept,
-- including duplicates within a single 'ADTDecl', so any name declared twice
-- is flagged.
--
-- That includes a field name declared by two constructors, of one ADT or of
-- two. The runtimes emit exactly one accessor per field name, guarded on a
-- single owning constructor, so the other declaration's values could be built
-- but never read back: probability mode, which reads fields to score a
-- sample, threw on every value built by the non-owning constructor (task
-- adt-sibling-shared-field-accessor-unreachable). The decision there was to
-- prohibit the shape rather than make the accessor polymorphic: a field name
-- names one field of one constructor. A tree ADT gives each constructor its
-- own field names (@Add al,ar | Mul ml,mr@).
adtGeneratedNameSources :: [ADTDecl] -> [(String, String)]
adtGeneratedNameSources decls =
  [ (cName, "constructor '" ++ cName ++ "' of data " ++ dName)
  | ADTDecl {dataName = dName, constructors = cs} <- decls, (cName, _) <- cs ]
  ++
  [ ("is" ++ cName, "the auto-generated 'is" ++ cName ++ "' test for constructor '"
                    ++ cName ++ "' of data " ++ dName)
  | ADTDecl {dataName = dName, constructors = cs} <- decls, (cName, _) <- cs ]
  ++
  [ (fName, "field accessor '" ++ fName ++ "' of constructor '" ++ cName ++ "' of data " ++ dName)
  | ADTDecl {dataName = dName, constructors = cs} <- decls, (cName, fields) <- cs, (fName, _) <- fields ]

-- | Names entering the environment from outside any @data@ declaration:
-- 'PredefinedFunctions.globalFEnv' called with no ADTs gives exactly the
-- predefined names (an ADT contributes nothing to that function when there
-- are no ADTs to contribute from), and 'fn' is the program's own top-level
-- declarations.
predefinedNameSources :: [(String, String)]
predefinedNameSources = [ (name, "the predefined function '" ++ name ++ "'") | (name, _) <- globalFEnv [] ]

userFunctionNameSources :: [FnDecl] -> [(String, String)]
userFunctionNameSources fn = [ (name, "the user-defined function '" ++ name ++ "'") | (name, _) <- fn ]

-- | Reject a program the moment two of {a predefined function, a name a
-- @data@ declaration auto-generates, a user-defined top-level function}
-- would enter the global environment under the same name. Left unchecked,
-- the loser is silently discarded by whichever merge happens to run
-- (@Map.fromList@'s last-wins, or a first-wins @lookup@) rather than
-- rejected, so a name like @isNull@ -- entirely natural for a constructor
-- called @Null@ -- silently resolves to the predefined list-emptiness test
-- instead of the ADT's own, and a program that looks like it type-checks
-- runs with someone else's semantics. See docs task
-- adt-accessor-name-collision-unchecked.
validateNoNameCollisions :: [ADTDecl] -> [FnDecl] -> Either String ()
validateNoNameCollisions adtsDecl fn = case filter ((> 1) . length) grouped of
  [] -> Right ()
  (dupGroup : _) -> Left (collisionMessage dupGroup)
  where
    allSources = adtGeneratedNameSources adtsDecl ++ predefinedNameSources ++ userFunctionNameSources fn
    grouped = groupBy ((==) `on` fst) (sortOn fst allSources)

collisionMessage :: [(String, String)] -> String
collisionMessage entries@((name, _) : _) =
  "Compiler Error: the name '" ++ name ++ "' is claimed by more than one declaration: "
  ++ intercalate " and by " (map snd entries)
collisionMessage [] = error "collisionMessage: no entries"

validateExpression :: Program -> Expr -> Expr -> Either String ()
validateExpression Program {adts=adtsDecl} _ (Expr _ (InjF (Named name) _)) | isNothing (lookup name (globalFEnv adtsDecl)) = Left ("Cannot find InjF: " ++ name)
validateExpression Program {adts=adtsDecl} _ (Expr _ (InjF (Named name) params)) | parameterCount adtsDecl name /= length params = Left("Wrong number of arguments for InjF " ++ name ++ "expected: " ++ show (parameterCount adtsDecl name) ++ " got: " ++ show (length params))
validateExpression _ _ (Expr _ (Var name)) | name `elem` distributionPrimitiveNames = Right ()
validateExpression p topLevel (Expr _ (Var name)) | usedBeforeDeclaration name topLevel && notElem name (getFunctionNames p) = Left ("Identifier is used without declaration: " ++ name ++ noFromJust)
  where
    noFromJust
      | name == "fromJust" = "\n(a program cannot fail at run time, so there is no 'fromJust': write `fromMaybe d m`, or `case m of { Just x -> ...; Nothing -> ... }`)"
      | otherwise = ""
validateExpression _ _ (Expr _ (Lambda name body)) | declarationsCount name body > 0 = Left ("Duplicate declaration of identifier (Shawdowing is not allowed): " ++ name)
validateExpression Program {adts=adtsDecl} _ (Expr _ (Lambda name _)) | isJust (lookup name (globalFEnv adtsDecl)) = Left ("Identifier name is already used by an InjF: " ++ name)
validateExpression p _ (Expr _ (Lambda name _)) | name `elem` getFunctionNames p = Left ("Identifier is already a function name: " ++ name)
validateExpression _ _ (Expr _ (Apply l v)) | not (null (declaredVariables l `intersect` declaredVariables v)) = Left ("Identifiers " ++ show (declaredVariables l `intersect` declaredVariables v) ++ " are possibly declared multiple times")
validateExpression _ _ (Expr _ (Constant VAny)) = Left "ANY may not be used in program declaration"
validateExpression _ _ _ = Right ()

declarationsCount :: String -> Expr -> Int
declarationsCount name (Expr _ (Lambda lmd body)) | name == lmd = 1 + declarationsCount name body
declarationsCount name expr = sum $ map (declarationsCount name) (getSubExprs expr)

-- Recursive descend, stops on declaration of the identifier. Returns true if usage is detected -> Must be undeclared, because stopping on declaration
usedBeforeDeclaration :: String -> Expr -> Bool
usedBeforeDeclaration name (Expr _ (Lambda lmd _)) | name == lmd = False
usedBeforeDeclaration name (Expr _ (Var v)) | name == v = True
usedBeforeDeclaration name expr = any (usedBeforeDeclaration name) (getSubExprs expr)

declaredVariables :: Expr -> [String]
declaredVariables (Expr _ (Lambda name body)) = name:declaredVariables body
declaredVariables x = concatMap declaredVariables (getSubExprs x)

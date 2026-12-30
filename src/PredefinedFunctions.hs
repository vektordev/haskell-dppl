module PredefinedFunctions (
globalFEnv,
lookupFPair,
resolveInjF,
soleOutputVar,
inversionFor,
roundedQuotientInverse,
chainStepsThroughRecip,
FPair(..),
FDecl(..),
FEnv,
instantiate,
propagateValues,
propagateValuesLazily,
parameterCount,
hasAnyExcept,
hasAnyExceptExpr,
isHigherOrder,
isFieldConstructor,
isObsConstructor,
partialRead,
isConstructorTest,
getFunctionParamIdx,
renameDecl,
templateLocal,
isTemplateLocal,
anyOfType,
collapseName,
isCollapse
) where

import SPLL.Typing.RType (RType(..), Scheme(..), TVarR(..), ClassConstraint(..))
import SPLL.IntermediateRepresentation (IRExpr, IRExpr(..), Operand(..), UnaryOperand(..), Builtin(..), ConTag(..), Accessor(..), irMap, IREnv (IREnv), getIRSubExprs) --FIXME
import SPLL.Lang.Lang
import Data.Maybe (fromJust, fromMaybe, isJust, listToMaybe)
import SPLL.Lang.Types
import IRInterpreter
import SPLL.IRTypeCheck (checkIR, showIRTypeError)
import SPLL.IR.Neural (noNeurals)
import qualified Data.Bifunctor
import StandardLibrary (invokeStandardFunction, stdListProd)
import SPLL.IR.ADT (implicitFunctionApplicable)
import SPLL.Typing.AlgebraicDataTypes (irADTDecl, fieldRead, fieldReads, isPartialField)

-- | The placeholder value standing for "anything at all" in the slot typed
-- @rt@ of a container an inverse reconstructs.
--
-- Several inverses rebuild a container purely so the caller can immediately
-- tear it apart again: @head L == s@ inverts to @L = Cons(s, <hole>)@, whose
-- head and tail the construction branch then reads back out. The hole is never
-- meant to exist as a value, but it *is* emitted, and at @-O0@ nothing folds
-- the round trip away -- so the emitted Julia and Python evaluate it for real.
--
-- Both backends model a list as a distinct runtime type (@InferenceList@),
-- so a scalar hole in a *list* slot is not merely useless but ill-typed:
-- @prepend(x, "ANY")@ is a Julia @MethodError@. The list-shaped hole
-- (@AnyInferenceList@ / 'AnyList') is a legal member of that type, and
-- @isAny@ recognises it in all three backends, so it behaves identically
-- wherever the scalar one would have worked.
--
-- Every other slot takes the scalar 'VAny': the container types are
-- structurally typed at runtime and @isAny@ only recognises these two forms,
-- so a "recursive" hole such as @VTuple VAny VAny@ would read as an ordinary
-- tuple and be compared component-wise instead of matching anything.
anyOfType :: RType -> GenericValue a
anyOfType (ListOf _) = VList AnyList
anyOfType _          = VAny

-- | One direction of an InjF: a /template/ whose variables are placeholders.
--
-- An FDecl's body is an 'IRExpr' mentioning two kinds of name through 'IRVar':
-- its own __locals__ ('inputVars' and 'outputVars'), which every consumer
-- substitutes before use ('instantiate' gives them fresh 'mkVariable' names,
-- forward chaining gives them chain names, 'propagateValues' let-binds them),
-- and __global__ function references, which must survive that substitution
-- untouched -- today exactly the functions a @data@ declaration generates: its
-- constructors, @is\<Ctor\>@ tests and field accessors, all under the user's
-- own spelling.
--
-- The two therefore live in disjoint namespaces: every local is a
-- 'templateLocal' name, spelled with a sigil that no SPLL identifier -- and so
-- no global function name -- can contain, and 'renameDecl' refuses to rename
-- anything else. A field named @b@ used to share the string @"b"@ with the
-- constructor inverse's sample variable, so renaming the sample rewrote the
-- accessor reference as well and the compiled program applied the sample to
-- itself (task adt-field-name-collides-with-fdecl-var).
--
-- The sigil never reaches emitted code: 'instantiate' hands the generator the
-- bare name ('stripTemplateLocal'), so the fresh variable is still
-- @l_\<n\>_b@.
data FDecl = FDecl {contract :: Scheme, inputVars :: [String], outputVars :: [String], body :: IRExpr, applicability :: IRExpr, deconstructing :: Bool, derivatives :: [(String, IRExpr)]} deriving (Show, Eq)
-- Forward, inverse
data FPair = FPair {forwardDecl :: FDecl, inverseDecl :: [FDecl]} deriving (Show, Eq)
type FEnv = [(String, FPair)]

-- | The forward/inverse declaration pair of a known InjF. Every InjF name in an
-- annotated AST was resolved against this same environment by the parser, which
-- rejects the unknown ones, so a miss downstream is an internal inconsistency
-- rather than anything an SPLL program can express.
-- | Map the polymorphic InjF name to the concrete integer variant when the
-- resolved return type is TInt.  For all other types the name is unchanged.
-- Safe to pattern-match only on TInt: the CNum class constraint check upstream
-- has already rejected non-numeric types, so only TFloat and TInt reach here.
-- Shared by IRCompiler's own InjF dispatch and forward chaining's clauses
-- (an Int @mult@'s inverse is integer division, not @c / a@ with a Float
-- derivative -- fuzz-admission-oracle-bugs item 9).
resolveInjF :: RType -> String -> String
resolveInjF TInt "plus" = "plusI"
resolveInjF TInt "mult" = "multI"
resolveInjF TInt "neg"  = "negI"
resolveInjF _    n      = n

lookupFPair :: [ADTDecl] -> String -> FPair
lookupFPair adtsDecl name = fromMaybe (error ("Unknown InjF: " ++ name)) (lookup name (globalFEnv adtsDecl))

-- | The single output variable of an InjF declaration. Every FDecl in
-- 'globalFEnv' has exactly one; the field is a list only to mirror 'inputVars'.
soleOutputVar :: FDecl -> String
soleOutputVar FDecl{outputVars=[v]} = v
soleOutputVar d = error ("InjF declaration has output variables " ++ show (outputVars d)
                         ++ "; exactly one is required")

-- | The one inverse declaration that solves for @v@. An InjF declares at most
-- one inversion per input variable, so both "none" and "several" mean the
-- declaration table disagrees with the caller about which variable is invertible.
inversionFor :: String -> String -> [FDecl] -> FDecl
inversionFor name v inversions = case [d | d <- inversions, outputVars d == [v]] of
  [d] -> d
  ds  -> error ("InjF '" ++ name ++ "' has " ++ show (length ds)
                ++ " inversions solving for '" ++ v ++ "'; exactly one is required")

-- ============================ UNARY ARITHMETIC ============================

-- | @collapse x@: the Gaussian with @x@'s mean and variance (task
-- encode-07-collapse-operator). The one sanctioned way to fit a non-Gaussian
-- continuous value -- an @if@ mixture of Gaussians, say -- into a Gaussian
-- slot (a writeLogits @Continuous@ slot): the approximation is written in the
-- source, not done silently.
--
-- It is not a pointwise function of its operand's value, so the forward body
-- below is only its Dirac case (the moment match of a point mass is that
-- point), which is all the generic InjF machinery ever evaluates: a random
-- operand is typed Gaussian by its own modality rule, and compiled from the
-- operand's moments ('IRCompiler.momentsOf') in every mode. Declared
-- forward-only: no observation of the result recovers the operand.
collapseName :: String
collapseName = "collapse"

isCollapse :: String -> Bool
isCollapse = (== collapseName)

collapseFwd :: FDecl
collapseFwd = FDecl (Forall [] [] (TArrow TFloat TFloat)) ["a"] ["b"] (IRVar "a") (IRConst (VBool True)) False [("a", IRConst $ VFloat 1)]

doubleFwd :: FDecl
doubleFwd = FDecl (Forall [] [] (TArrow TFloat TFloat)) ["a"] ["b"] (IROp OpMult (IRVar "a") (IRConst $ VFloat 2)) (IRConst (VBool True)) False [("a", IRConst $ VFloat 2)]
doubleInv :: FDecl
doubleInv = FDecl (Forall [] [] (TArrow TFloat TFloat)) ["b"] ["a"] (IROp OpDiv (IRVar "b") (IRConst $ VFloat 2)) (IRConst (VBool True)) False [("b", IRConst $ VFloat 0.5)]

expFwd :: FDecl
expFwd = FDecl (Forall [] [] (TArrow TFloat TFloat)) ["a"] ["b"] (IRUnaryOp OpExp (IRVar "a")) (IRConst (VBool True)) False [("a", IRUnaryOp OpExp (IRVar "a"))]
expInv :: FDecl
expInv = FDecl (Forall [] [] (TArrow TFloat TFloat)) ["b"] ["a"] (IRUnaryOp OpLog (IRVar "b")) (IROp OpGreaterThan (IRVar "b") (IRConst $ VFloat 0)) False [("b", IROp OpDiv (IRConst (VFloat 1)) (IRVar "b"))]

-- 'negFwd' is CNum-generic like 'plusFwd'/'multFwd', not Float-only: the
-- surface '-' operator desugars to 'a + negF b' (SPLL.Prelude), so an
-- Int-only 'neg' scheme forced every subtraction to TFloat regardless of
-- operand type (task int-comparison-and-subtraction-force-float). Its
-- inverse stays a single Float scheme -- inversion of an Int occurrence
-- goes through 'negI'/'negIInv' instead, via 'IRCompiler.resolveInjF'
-- (which already special-cased "neg" -> "negI" before this scheme was
-- generalized, in anticipation of exactly this fix).
negFwd :: FDecl
negFwd = FDecl (Forall [TV "a"] [CNum (TV "a")] (TVarR (TV "a") `TArrow` TVarR (TV "a"))) ["a"] ["b"] (IRUnaryOp OpNeg (IRVar "a")) (IRConst (VBool True)) False [("a", IRConst (VFloat (-1)))]
negInv :: FDecl
negInv = FDecl (Forall [] [] (TArrow TFloat TFloat)) ["b"] ["a"] (IRUnaryOp OpNeg (IRVar "b")) (IRConst (VBool True)) False [("b", IRConst (VFloat (-1)))]
negIFwd :: FDecl
negIFwd = FDecl (Forall [] [] (TArrow TInt TInt)) ["a"] ["b"] (IRUnaryOp OpNeg (IRVar "a")) (IRConst (VBool True)) False [("a", IRConst (VFloat (-1)))]
negIInv :: FDecl
negIInv = FDecl (Forall [] [] (TArrow TInt TInt)) ["b"] ["a"] (IRUnaryOp OpNeg (IRVar "b")) (IRConst (VBool True)) False [("b", IRConst (VFloat (-1)))]

-- 1/a is undefined at a = 0, so the forward direction is partial on TFloat and
-- says so. Nothing in the compiler reads a *forward* applicability test today
-- (only inverses' tests are compiled in, see 'IRCompiler.guardedSubInference'
-- and 'ForwardChaining'), so this is a declaration of domain rather than a
-- behaviour change -- but it is the declaration the test-side InjF catalog
-- reads to decide what it may generate, and claiming totality here put
-- @recip@ into the generated fragment while @typedLeaves TyFloat = [constF 0]@
-- made @recip 0@ the shrinker's preferred minimum.
recipFwd :: FDecl
recipFwd = FDecl (Forall [] [] (TArrow TFloat TFloat)) ["a"] ["b"] (IROp OpDiv (IRConst (VFloat 1)) (IRVar "a")) (IRUnaryOp OpNot (IROp OpEq (IRVar "a") (IRConst $ VFloat 0))) False [("a", IRUnaryOp OpNeg (IROp OpDiv (IRConst (VFloat 1)) (IROp OpMult (IRVar "a") (IRVar "a"))))]
recipInv :: FDecl
-- 1/a is never 0, so a zero observation is impossible rather than a division
-- by zero producing NaN/Inf in the reported density.
recipInv = FDecl (Forall [] [] (TArrow TFloat TFloat)) ["b"] ["a"] (IROp OpDiv (IRConst (VFloat 1)) (IRVar "b")) (IRUnaryOp OpNot (IROp OpEq (IRVar "b") (IRConst $ VFloat 0))) False [("b", recipInverseDerivative (IRVar "b"))]

-- | @d/db (1/b) = -1/(b*b)@, the derivative of 'recipInv'.
recipInverseDerivative :: IRExpr -> IRExpr
recipInverseDerivative b = IRUnaryOp OpNeg (IROp OpDiv (IRConst (VFloat 1)) (IROp OpMult b b))

-- | Whether an inverse chain's change-of-variables factor steps through
-- 'recipInv': some subterm is 'recipInverseDerivative' of an operand. A
-- point inverse composes its steps' derivatives without simplifying them, so
-- this names a chain that inverts through @recip@ however the program reached
-- it (inline, a named helper, a lambda bound to a name). Consumed by
-- 'IRCompiler.Dispatch': a cumulative bound transported through @recip@ is
-- not monotone across its pole (task recip-comparison-ignores-sign-change).
-- No other declaration's derivative has this shape, and a false positive
-- would only refuse.
chainStepsThroughRecip :: IRExpr -> Bool
chainStepsThroughRecip e = case e of
  IRUnaryOp OpNeg (IROp OpDiv (IRConst (VFloat 1)) (IROp OpMult a b)) | a == b -> True
  _ -> any chainStepsThroughRecip (getIRSubExprs e)

-- sqrt via exp(0.5*log x) (no dedicated OpSqrt); defined on the positive reals.
-- Forward derivative d/da sqrt(a) = 0.5 / sqrt(a). Inverse is squaring.
sqrtFwd :: FDecl
sqrtFwd = FDecl (Forall [] [] (TArrow TFloat TFloat)) ["a"] ["b"] (IRUnaryOp OpExp (IROp OpMult (IRConst (VFloat 0.5)) (IRUnaryOp OpLog (IRVar "a")))) (IROp OpGreaterThan (IRVar "a") (IRConst (VFloat 0))) False [("a", IROp OpDiv (IRConst (VFloat 0.5)) (IRUnaryOp OpExp (IROp OpMult (IRConst (VFloat 0.5)) (IRUnaryOp OpLog (IRVar "a")))))]
-- Applicable only on the image of sqrt, [0, inf): squaring happily maps a
-- negative observation back into the argument's support (p(sqrt(X) = -0.5)
-- would otherwise report X's density at 0.25), so the observation itself has
-- to be tested. Spelled as not(b < 0) for want of an OpGeq, and inclusive of 0.
sqrtInv :: FDecl
sqrtInv = FDecl (Forall [] [] (TArrow TFloat TFloat)) ["b"] ["a"] (IROp OpMult (IRVar "b") (IRVar "b")) (IRUnaryOp OpNot (IROp OpLessThan (IRVar "b") (IRConst $ VFloat 0))) False [("b", IROp OpMult (IRConst (VFloat 2)) (IRVar "b"))]

-- sq (squaring); inverse is sqrt, so it is only invertible on the positive reals.
-- Forward derivative d/da a^2 = 2a.
sqFwd :: FDecl
sqFwd = FDecl (Forall [] [] (TArrow TFloat TFloat)) ["a"] ["b"] (IROp OpMult (IRVar "a") (IRVar "a")) (IRConst (VBool True)) False [("a", IROp OpMult (IRConst (VFloat 2)) (IRVar "a"))]
sqInv :: FDecl
sqInv = FDecl (Forall [] [] (TArrow TFloat TFloat)) ["b"] ["a"] (IRUnaryOp OpExp (IROp OpMult (IRConst (VFloat 0.5)) (IRUnaryOp OpLog (IRVar "b")))) (IROp OpGreaterThan (IRVar "b") (IRConst (VFloat 0))) False [("b", IROp OpDiv (IRConst (VFloat 0.5)) (IRUnaryOp OpExp (IROp OpMult (IRConst (VFloat 0.5)) (IRUnaryOp OpLog (IRVar "b")))))]

leftFwd :: FDecl
leftFwd = FDecl (Forall [TV "a", TV "b"] [] (TVarR (TV "a") `TArrow` TEither (TVarR (TV "a")) (TVarR (TV "b")))) ["a"] ["b"] (IRConstruct TgLeft [IRVar "a"]) (IRConst (VBool True)) False [("a", IRConst (VFloat 1))]
-- Partial extractor, kept only to serve as `left`'s inverse (guarded by
-- applicability = isLeft, as before). Not exposed under the "fromLeft" name
-- any more -- see fromLeftMaybeFwd/fromLeftMaybeInv below for that.
fromLeftFwd :: FDecl
fromLeftFwd = FDecl (Forall [TV "a", TV "b"] [] (TEither (TVarR (TV "a")) (TVarR (TV "b")) `TArrow` TVarR (TV "a"))) ["b"] ["a"] (IRDestruct AcFromLeft (IRVar "b")) (IRDestruct AcIsLeft (IRVar "b")) True [("b", IRConst (VFloat 1))]

rightFwd :: FDecl
rightFwd = FDecl (Forall [TV "a", TV "b"] [] (TVarR (TV "b") `TArrow` TEither (TVarR (TV "a")) (TVarR (TV "b")))) ["a"] ["b"] (IRConstruct TgRight [IRVar "a"]) (IRConst (VBool True)) False [("a", IRConst (VFloat 1))]
-- Partial extractor, kept only to serve as `right`'s inverse. See fromRightFwd's
-- comment above.
fromRightFwd :: FDecl
fromRightFwd = FDecl (Forall [TV "a", TV "b"] [] (TEither (TVarR (TV "a")) (TVarR (TV "b")) `TArrow` TVarR (TV "b"))) ["b"] ["a"] (IRDestruct AcFromRight (IRVar "b")) (IRDestruct AcIsRight (IRVar "b")) True [("b", IRConst (VFloat 1))]

-- Total, Maybe-returning fromLeft/fromRight (the surfaced "fromLeft"/"fromRight"
-- InjF names). Maybe a is represented as Either () a (Haskell convention:
-- Nothing = Left (), Just x = Right x -- see maybe-partial-functions task doc).
-- fromLeft (Left x) = Just x = Right x; fromLeft (Right _) = Nothing = Left ().
-- Always applicable (total), so no zero-guard is needed at the call site.
fromLeftMaybeFwd :: FDecl
fromLeftMaybeFwd = FDecl (Forall [TV "a", TV "b"] [] (TEither (TVarR (TV "a")) (TVarR (TV "b")) `TArrow` TEither TUnit (TVarR (TV "a"))))
  ["b"] ["m"]
  (IRIf (IRDestruct AcIsLeft (IRVar "b")) (IRConstruct TgRight [IRDestruct AcFromLeft (IRVar "b")]) (IRConstruct TgLeft [IRConst VUnit]))
  (IRConst (VBool True)) True [("b", IRConst (VFloat 1))]
fromLeftMaybeInv :: FDecl
fromLeftMaybeInv = FDecl (Forall [TV "a", TV "b"] [] (TEither TUnit (TVarR (TV "a")) `TArrow` TEither (TVarR (TV "a")) (TVarR (TV "b"))))
  ["m"] ["b"]
  (IRIf (IRDestruct AcIsRight (IRVar "m")) (IRConstruct TgLeft [IRDestruct AcFromRight (IRVar "m")]) (IRConstruct TgRight [IRConst VAny]))
  (IRConst (VBool True)) True [("m", IRConst (VFloat 1))]

fromRightMaybeFwd :: FDecl
fromRightMaybeFwd = FDecl (Forall [TV "a", TV "b"] [] (TEither (TVarR (TV "a")) (TVarR (TV "b")) `TArrow` TEither TUnit (TVarR (TV "b"))))
  ["b"] ["m"]
  (IRIf (IRDestruct AcIsRight (IRVar "b")) (IRConstruct TgRight [IRDestruct AcFromRight (IRVar "b")]) (IRConstruct TgLeft [IRConst VUnit]))
  (IRConst (VBool True)) True [("b", IRConst (VFloat 1))]
fromRightMaybeInv :: FDecl
fromRightMaybeInv = FDecl (Forall [TV "a", TV "b"] [] (TEither TUnit (TVarR (TV "b")) `TArrow` TEither (TVarR (TV "a")) (TVarR (TV "b"))))
  ["m"] ["b"]
  (IRIf (IRDestruct AcIsRight (IRVar "m")) (IRConstruct TgRight [IRDestruct AcFromRight (IRVar "m")]) (IRConstruct TgLeft [IRConst VAny]))
  (IRConst (VBool True)) True [("m", IRConst (VFloat 1))]

isLeftFwd :: FDecl
isLeftFwd = FDecl (Forall [TV "a", TV "b"] [] (TEither (TVarR (TV "a")) (TVarR (TV "b")) `TArrow` TBool)) ["a"] ["b"] (IRDestruct AcIsLeft (IRVar "a")) (IRConst (VBool True)) False [("a", IRConst (VFloat 1))]
isLeftInv :: FDecl
isLeftInv = FDecl (Forall [TV "a", TV "b"] [] (TBool `TArrow` TEither (TVarR (TV "a")) (TVarR (TV "b")))) ["b"] ["a"] (IRIf (IRVar "b") (IRConst $ VEither (Left VAny)) (IRConst $ VEither (Right VAny))) (IRConst (VBool True)) False [("b", IRConst (VFloat 1))]

isRightFwd :: FDecl
isRightFwd = FDecl (Forall [TV "a", TV "b"] [] (TEither (TVarR (TV "a")) (TVarR (TV "b")) `TArrow` TBool)) ["a"] ["b"] (IRDestruct AcIsRight (IRVar "a")) (IRConst (VBool True)) False [("a", IRConst (VFloat 1))]
isRightInv :: FDecl
isRightInv = FDecl (Forall [TV "a", TV "b"] [] (TBool `TArrow` TEither (TVarR (TV "a")) (TVarR (TV "b")))) ["b"] ["a"] (IRIf (IRVar "b") (IRConst $ VEither (Right VAny)) (IRConst $ VEither (Left VAny))) (IRConst (VBool True)) False [("b", IRConst (VFloat 1))]

plusFwd :: FDecl
plusFwd = FDecl (Forall [TV "a"] [CNum (TV "a")] (TVarR (TV "a") `TArrow` (TVarR (TV "a") `TArrow` TVarR (TV "a")))) ["a", "b"] ["c"] (IROp OpPlus (IRVar "a") (IRVar "b")) (IRConst (VBool True)) False [("a", IRConst (VFloat 1)), ("b", IRConst (VFloat 1))]
plusInv1 :: FDecl
plusInv1 = FDecl (Forall [] [] (TFloat `TArrow` (TFloat `TArrow` TFloat))) ["a", "c"] ["b"] (IROp OpSub (IRVar "c") (IRVar "a")) (IRConst (VBool True)) False [("a", IRConst (VFloat (-1))), ("c", IRConst (VFloat 1))]
plusInv2 :: FDecl
plusInv2 = FDecl (Forall [] [] (TFloat `TArrow` (TFloat `TArrow` TFloat))) ["b", "c"] ["a"] (IROp OpSub (IRVar "c") (IRVar "b")) (IRConst (VBool True)) False [("b", IRConst (VFloat (-1))), ("c", IRConst (VFloat 1))]

multFwd :: FDecl
multFwd = FDecl (Forall [TV "a"] [CNum (TV "a")] (TVarR (TV "a") `TArrow` (TVarR (TV "a") `TArrow` TVarR (TV "a")))) ["a", "b"] ["c"] (IROp OpMult (IRVar "a") (IRVar "b")) (IRConst (VBool True)) False [("a", IRVar "b"), ("b", IRVar "a")]
-- a*b=c is invertible for b (resp. a) only away from the other factor being
-- zero (tasks mult-enumerable-zero-divisor-crash / mult-inverse-unguarded-zero-division):
-- dividing by a zero operand is undefined, not merely inconvenient, since
-- mult(0, y) = 0 for every y -- the fiber is the whole domain, not a point.
multInv1 :: FDecl
multInv1 = FDecl (Forall [] [] (TFloat `TArrow` (TFloat `TArrow` TFloat))) ["a", "c"] ["b"] (IROp OpDiv (IRVar "c") (IRVar "a")) (IRUnaryOp OpNot (IROp OpEq (IRVar "a") (IRConst $ VFloat 0))) False [("a", IRUnaryOp OpNeg (IROp OpDiv (IRVar "c") (IROp OpMult (IRVar "a") (IRVar "a")))), ("c", IROp OpDiv (IRConst (VFloat 1)) (IRVar "a"))]
multInv2 :: FDecl
multInv2 = FDecl (Forall [] [] (TFloat `TArrow` (TFloat `TArrow` TFloat))) ["b", "c"] ["a"] (IROp OpDiv (IRVar "c") (IRVar "b")) (IRUnaryOp OpNot (IROp OpEq (IRVar "b") (IRConst $ VFloat 0))) False [("b", IRUnaryOp OpNeg (IROp OpDiv (IRVar "c") (IROp OpMult (IRVar "b") (IRVar "b")))), ("c", IROp OpDiv (IRConst (VFloat 1)) (IRVar "b"))]

plusIFwd :: FDecl
plusIFwd = FDecl (Forall [] [] (TInt `TArrow` (TInt `TArrow` TInt))) ["a", "b"] ["c"] (IROp OpPlus (IRVar "a") (IRVar "b")) (IRConst (VBool True)) False [("a", IRConst (VFloat 1)), ("b", IRConst (VFloat 1))]
plusIInv1 :: FDecl
plusIInv1 = FDecl (Forall [] [] (TInt `TArrow` (TInt `TArrow` TInt))) ["a", "c"] ["b"] (IROp OpSub (IRVar "c") (IRVar "a")) (IRConst (VBool True)) False [("a", IRConst (VFloat (-1))), ("c", IRConst (VFloat 1))]
plusIInv2 :: FDecl
plusIInv2 = FDecl (Forall [] [] (TInt `TArrow` (TInt `TArrow` TInt))) ["b", "c"] ["a"] (IROp OpSub (IRVar "c") (IRVar "b")) (IRConst (VBool True)) False [("b", IRConst (VFloat (-1))), ("c", IRConst (VFloat 1))]

multIFwd :: FDecl
multIFwd = FDecl (Forall [] [] (TInt `TArrow` (TInt `TArrow` TInt))) ["a", "b"] ["c"] (IROp OpMult (IRVar "a") (IRVar "b")) (IRConst (VBool True)) False [("a", IRVar "b"), ("b", IRVar "a")]
-- The Int twin (task int-mult-inversion-divides-and-crashes) additionally
-- needs the quotient to be *exact*: OpDiv is undefined on Int altogether
-- (nothing implements it -- IROptimizer's forceOp and the interpreter both
-- refuse VInt/VInt), so the body uses the dedicated 'OpIntDiv', and a
-- truncating quotient would otherwise silently return a wrong-but-domain-valid
-- factor (6 `div` 4 = 1, and 1 may well be a legal domain member even though
-- 4*1/=6). The exactness check is threaded through an 'IRIf', not 'OpAnd' --
-- both operands of an IR boolean op are evaluated, so an 'OpAnd' would still
-- take the modulo of a possibly-zero divisor.
multIInv1 :: FDecl
multIInv1 = FDecl (Forall [] [] (TInt `TArrow` (TInt `TArrow` TInt))) ["a", "c"] ["b"]
  (IROp OpIntDiv (IRVar "c") (IRVar "a"))
  (IRIf (IRUnaryOp OpNot (IROp OpEq (IRVar "a") (IRConst $ VInt 0)))
        (IROp OpEq (IROp OpMod (IRVar "c") (IRVar "a")) (IRConst $ VInt 0))
        (IRConst (VBool False)))
  False
  -- A discrete (TInt) scheme's dim is always 0, so the probability-mode
  -- Jacobian ('scaleCoV' at dim 0) never reads a magnitude here. Its SIGN is
  -- read, though: a cumulative query flips the CDF when the inverse is
  -- decreasing, and @v * (-6) <= s@ is @v >= s / (-6)@ (task
  -- cdf-through-discrete-inverse-wrong; a placeholder @1@ never flipped). So
  -- the observation's entry is 'intQuotientSign', the sign of @d(c/a)/dc@,
  -- standing in for the (undefined) derivative of integer division.
  [("a", IRConst (VFloat 1)), ("c", intQuotientSign (IRVar "a"))]
multIInv2 :: FDecl
multIInv2 = FDecl (Forall [] [] (TInt `TArrow` (TInt `TArrow` TInt))) ["b", "c"] ["a"]
  (IROp OpIntDiv (IRVar "c") (IRVar "b"))
  (IRIf (IRUnaryOp OpNot (IROp OpEq (IRVar "b") (IRConst $ VInt 0)))
        (IROp OpEq (IROp OpMod (IRVar "c") (IRVar "b")) (IRConst $ VInt 0))
        (IRConst (VBool False)))
  False
  [("b", IRConst (VFloat 1)), ("c", intQuotientSign (IRVar "b"))]

-- | The sign of @1 / a@ for an Int divisor, as a Float (@1.0@ or @-1.0@), so
-- it multiplies into a chain of Float derivatives on every backend. Only ever
-- read for its sign (see 'multIInv1'); a zero divisor is excluded by the
-- inverse's own applicability test.
intQuotientSign :: IRExpr -> IRExpr
intQuotientSign a = IRIf (IROp OpGreaterThan a (IRConst (VInt 0))) (IRConst (VFloat 1)) (IRConst (VFloat (-1)))

-- | The rounded forms of an exact integer-quotient inverse, for a cumulative
-- query (task cdf-through-discrete-inverse-wrong).
--
-- A point query asks for the one @b@ with @a * b == c@, which exists only
-- when @a@ divides @c@ -- hence 'multIInv1''s exactness guard. A CDF asks for
-- @P(a * b <= c)@ instead, and every bound has an answer: @b <= floor(c/a)@
-- for a positive @a@, @b >= ceil(c/a)@ for a negative one. Which rounding a
-- step needs depends on the direction of the bound it is handed, so both are
-- returned, @(floor, ceil, applicability)@; the applicability drops the
-- exactness test and keeps only the non-zero divisor.
--
-- Recognises any inverse whose body is @OpIntDiv (IRVar c) (IRVar a)@, read
-- off the (possibly renamed) declaration itself, so it applies equally to an
-- 'instantiate'd copy and a forward-chaining clause's renamed one.
--
-- 'OpIntDiv' rounds differently per backend (Python @//@ floors, Julia @÷@
-- truncates), which the exactness guard used to make moot. Here it is not
-- moot, so both roundings are spelled independently of the convention: with
-- @q = c ÷ a@ and @r = c - q * a@ (exact on every backend), @q@ is already
-- the floor when @r == 0@ or @r@ and @a@ share a sign (a flooring quotient
-- always leaves such a remainder; a truncating one does exactly when the true
-- quotient is non-negative), and is otherwise one above it; the ceiling is
-- dually @q + 1@ when @r /= 0@ and @r@ and @a@ share a sign.
roundedQuotientInverse :: FDecl -> Maybe (IRExpr, IRExpr, IRExpr)
roundedQuotientInverse FDecl{body = IROp OpIntDiv c@(IRVar _) a@(IRVar _)} =
  Just (rounded floorQ, rounded ceilQ, IRUnaryOp OpNot (IROp OpEq a zero))
  where
    zero = IRConst (VInt 0)
    one  = IRConst (VInt 1)
    q = IROp OpIntDiv c a
    r = IROp OpSub c (IROp OpMult q a)
    sameSign = IROp OpEq (IROp OpLessThan r zero) (IROp OpLessThan a zero)
    floorQ = IRIf sameSign q (IROp OpSub q one)
    ceilQ  = IRIf sameSign (IROp OpPlus q one) q
    rounded e = IRIf (IROp OpEq r zero) q e
roundedQuotientInverse _ = Nothing

notFwd :: FDecl
notFwd = FDecl (Forall [] [] (TBool `TArrow` TBool)) ["a"] ["b"] (IRUnaryOp OpNot (IRVar "a")) (IRConst (VBool True)) False [("a", IRConst (VFloat 1))]
-- | Decreasing in the order False < True, which a CDF's bound follows. A Bool
-- is a mass, so the size of the derivative is never read.
notInv :: FDecl
notInv = FDecl (Forall [] [] (TBool `TArrow` TBool)) ["b"] ["a"] (IRUnaryOp OpNot (IRVar "b")) (IRConst (VBool True)) False [("b", IRConst (VFloat (-1)))]

-- Boolean conjunction/disjunction: forward-only (no point inverse — given a&&b=False
-- and a=False, b is free). They carry an empty inverse list, which routes them to the
-- enumerate-both discrete inference path in IRCompiler rather than the invert-one path.
-- Derivatives are placeholders (booleans are not differentiated).
andFwd :: FDecl
andFwd = FDecl (Forall [] [] (TBool `TArrow` (TBool `TArrow` TBool))) ["a", "b"] ["c"] (IROp OpAnd (IRVar "a") (IRVar "b")) (IRConst (VBool True)) False [("a", IRConst (VFloat 1)), ("b", IRConst (VFloat 1))]
orFwd :: FDecl
orFwd = FDecl (Forall [] [] (TBool `TArrow` (TBool `TArrow` TBool))) ["a", "b"] ["c"] (IROp OpOr (IRVar "a") (IRVar "b")) (IRConst (VBool True)) False [("a", IRConst (VFloat 1)), ("b", IRConst (VFloat 1))]

-- Comparisons: also forward-only -- given a>b=False there is no point inverse
-- recovering a single operand (a<=b is a half-line, not a point). Continuous
-- comparisons are handled by IRCompiler's own bespoke deterministic-bound /
-- both-PNormal cases (which key off resolved InjF name "gt"/"lt" directly,
-- same as the old bespoke GreaterThan/LessThan constructors did); the empty
-- inverse list here only routes the both-enumerable-discrete case to the
-- generic enumerate-both path (task gt-lt-range-propagation).
--
-- CNum-generic (mirroring 'eqFwd's fully-generic scheme and 'plusFwd's
-- CNum-constrained one), not Float-only: 'IROp OpGreaterThan'/'OpLessThan'
-- are already Int-aware everywhere they're consumed (IROptimizer's
-- constant-folding 'forceOp', and every backend's rendered ">"/"<"), and
-- ModalityInfer's 'compareNode' decides the comparison's modality from the
-- operands' own capabilities, never from 'rType' -- so nothing downstream
-- needed the restriction. Task int-comparison-and-subtraction-force-float:
-- an Int-only 'rType' unification made it impossible to compare two
-- Int-typed expressions with '>'/'<' at all.
gtFwd :: FDecl
gtFwd = FDecl (Forall [TV "a"] [CNum (TV "a")] (TVarR (TV "a") `TArrow` (TVarR (TV "a") `TArrow` TBool))) ["a", "b"] ["c"] (IROp OpGreaterThan (IRVar "a") (IRVar "b")) (IRConst (VBool True)) False [("a", IRConst (VFloat 1)), ("b", IRConst (VFloat 1))]
ltFwd :: FDecl
ltFwd = FDecl (Forall [TV "a"] [CNum (TV "a")] (TVarR (TV "a") `TArrow` (TVarR (TV "a") `TArrow` TBool))) ["a", "b"] ["c"] (IROp OpLessThan (IRVar "a") (IRVar "b")) (IRConst (VBool True)) False [("a", IRConst (VFloat 1)), ("b", IRConst (VFloat 1))]

-- max: also forward-only, like gt/lt -- given max(a,b)=c there is no single
-- functional inverse recovering one operand from the other. If a is known
-- and a<c then b=c is forced, but if a==c then b can be *any* value <= c: the
-- fiber is set-valued, not a point, exactly the shape task
-- fiber-enumerator-probe-max exists to test. Declaring an empty inverse list
-- (like and/or/gt/lt) routes both-enumerable-discrete and
-- one-side-deterministic cases through IRCompiler's existing isForwardOnly
-- enumerate-both/enumerate-single machinery with NO new IRCompiler code --
-- see the task writeup for what that does and does not prove. Derivatives
-- are placeholders (unused: max never reaches a continuous change-of-variables
-- case, since no inversion is ever looked up for a forward-only InjF).
maxFwd :: FDecl
maxFwd = FDecl (Forall [] [] (TFloat `TArrow` (TFloat `TArrow` TFloat))) ["a", "b"] ["c"] (IROp OpMax (IRVar "a") (IRVar "b")) (IRConst (VBool True)) False [("a", IRConst (VFloat 1)), ("b", IRConst (VFloat 1))]

eqFwd :: FDecl
-- No type that holds a function or a theta tree has equality.
eqFwd = FDecl (Forall [TV "a"] [CEq (TV "a")] (TVarR (TV "a") `TArrow` (TVarR (TV "a") `TArrow` TBool))) ["a", "b"] ["c"] (IROp OpEq (IRVar "a") (IRVar "b")) (IRConst (VBool True)) False [("a", IRConst (VFloat 1)), ("b", IRConst (VFloat 1))]
eqInv1 :: FDecl
eqInv1 = FDecl (Forall [TV "a"] [] (TVarR (TV "a") `TArrow` (TBool `TArrow` TVarR (TV "a")))) ["a", "c"] ["b"] (IRIf (IRVar "c") (IRVar "a") (IRConst (VAnyExcept [IRVar "a"]))) (IRConst (VBool True)) True [("a", IRConst (VFloat 1)), ("c", IRConst (VFloat 1))]
eqInv2 :: FDecl
eqInv2 = FDecl (Forall [TV "a"] [] (TVarR (TV "a") `TArrow` (TBool `TArrow` TVarR (TV "a")))) ["b", "c"] ["a"] (IRIf (IRVar "c") (IRVar "b") (IRConst (VAnyExcept [IRVar "b"]))) (IRConst (VBool True)) True [("b", IRConst (VFloat 1)), ("c", IRConst (VFloat 1))]
-- ============================ FIELD CONSTRUCTORS ============================
-- Cons/TCons are field constructors: each field is independently recoverable
-- from the constructed value via a deconstructing inverse (head/tail, fst/snd).
-- This mirrors the FPair shape produced for user-ADT constructors by
-- fPairsFromADT, so list/tuple construction folds into the generic InjF
-- machinery instead of needing bespoke Expr constructors.

-- Applicability guard shared by the list reads ('headPartialFwd') and the Cons
-- inverses: head/tail are undefined on the empty list, so the inversion (and
-- hence the whole Cons inference) is only valid on a non-empty list. Mirrors
-- the empty-list guard the old bespoke Cons inference applied by hand.
nonEmpty :: String -> IRExpr
nonEmpty xs = IRUnaryOp OpNot (IROp OpEq (IRVar xs) (IRConst (VList EmptyList)))

consFwd :: FDecl
consFwd = FDecl (Forall [TV "a"] [] (TVarR (TV "a") `TArrow` (ListOf (TVarR (TV "a")) `TArrow` ListOf (TVarR (TV "a"))))) ["h", "t"] ["b"] (IRConstruct TgCons [IRVar "h", IRVar "t"]) (IRConst (VBool True)) False [("h", IRConst (VFloat 1)), ("t", IRConst (VFloat 1))]
consInvHead :: FDecl
consInvHead = FDecl (Forall [TV "a"] [] (ListOf (TVarR (TV "a")) `TArrow` TVarR (TV "a"))) ["b"] ["h"] (IRDestruct AcHead (IRVar "b")) (nonEmpty "b") True [("b", IRConst (VFloat 1))]
consInvTail :: FDecl
consInvTail = FDecl (Forall [TV "a"] [] (ListOf (TVarR (TV "a")) `TArrow` ListOf (TVarR (TV "a")))) ["b"] ["t"] (IRDestruct AcTail (IRVar "b")) (nonEmpty "b") True [("b", IRConst (VFloat 1))]

tConsFwd :: FDecl
tConsFwd = FDecl (Forall [TV "a", TV "b"] [] (TVarR (TV "a") `TArrow` (TVarR (TV "b") `TArrow` Tuple (TVarR (TV "a")) (TVarR (TV "b"))))) ["x", "y"] ["b"] (IRConstruct TgTuple [IRVar "x", IRVar "y"]) (IRConst (VBool True)) False [("x", IRConst (VFloat 1)), ("y", IRConst (VFloat 1))]
tConsInvFst :: FDecl
tConsInvFst = FDecl (Forall [TV "a", TV "b"] [] (Tuple (TVarR (TV "a")) (TVarR (TV "b")) `TArrow` TVarR (TV "a"))) ["b"] ["x"] (IRDestruct AcFst (IRVar "b")) (IRConst (VBool True)) True [("b", IRConst (VFloat 1))]
tConsInvSnd :: FDecl
tConsInvSnd = FDecl (Forall [TV "a", TV "b"] [] (Tuple (TVarR (TV "a")) (TVarR (TV "b")) `TArrow` TVarR (TV "b"))) ["b"] ["y"] (IRDestruct AcSnd (IRVar "b")) (IRConst (VBool True)) True [("b", IRConst (VFloat 1))]

fstFwd :: FDecl
fstFwd = FDecl (Forall [TV "a", TV "b"] [] (Tuple (TVarR (TV "a")) (TVarR (TV "b")) `TArrow` TVarR (TV "a"))) ["a"] ["b"] (IRDestruct AcFst (IRVar "a")) (IRConst (VBool True)) True [("a", IRConst (VFloat 1))]
fstInv :: FDecl
fstInv = FDecl (Forall [TV "a", TV "b"] [] (TVarR (TV "a") `TArrow` Tuple (TVarR (TV "a")) (TVarR (TV "b")))) ["b"] ["a"] (IRConstruct TgTuple [IRVar "b", IRConst VAny]) (IRConst (VBool True)) False [("b", IRConst (VFloat 1))]
sndFwd :: FDecl
sndFwd = FDecl (Forall [TV "a", TV "b"] [] (Tuple (TVarR (TV "a")) (TVarR (TV "b")) `TArrow` TVarR (TV "b"))) ["a"] ["b"] (IRDestruct AcSnd (IRVar "a")) (IRConst (VBool True)) True [("a", IRConst (VFloat 1))]
sndInv :: FDecl
sndInv = FDecl (Forall [TV "a", TV "b"] [] (TVarR (TV "b") `TArrow` Tuple (TVarR (TV "a")) (TVarR (TV "b")))) ["b"] ["a"] (IRConstruct TgTuple [IRConst VAny, IRVar "b"]) (IRConst (VBool True)) False [("b", IRConst (VFloat 1))]

-- The partial list reads. 'consInvHead'\/'consInvTail' are the same reads as
-- inverses of Cons; the surface has the Maybe-valued 'headFwd'\/'tailFwd'.
headPartialFwd :: FDecl
headPartialFwd = FDecl (Forall [TV "a"] [] (ListOf (TVarR (TV "a")) `TArrow` TVarR (TV "a"))) ["a"] ["b"] (IRDestruct AcHead (IRVar "a")) (nonEmpty "a") True [("a", IRConst (VFloat 1))]
headPartialInv :: FDecl
-- The reconstructed tail is a list slot, so its hole must be the list-shaped
-- any-value; a scalar one is ill-typed on both text backends. See 'anyOfType'.
headPartialInv = FDecl (Forall [TV "a"] [] (TVarR (TV "a") `TArrow` ListOf (TVarR (TV "a")))) ["b"] ["a"] (IRConstruct TgCons [IRVar "b", IRConst (anyOfType (ListOf (TVarR (TV "a"))))]) (IRConst (VBool True)) False [("b", IRConst (VFloat 1))]

tailPartialFwd :: FDecl
tailPartialFwd = FDecl (Forall [TV "a"] [] (ListOf (TVarR (TV "a")) `TArrow` ListOf (TVarR (TV "a")))) ["a"] ["b"] (IRDestruct AcTail (IRVar "a")) (nonEmpty "a") True [("a", IRConst (VFloat 1))]
tailPartialInv :: FDecl
tailPartialInv = FDecl (Forall [TV "a"] [] (ListOf (TVarR (TV "a")) `TArrow` ListOf (TVarR (TV "a")))) ["b"] ["a"] (IRConstruct TgCons [IRConst VAny, IRVar "b"]) (IRConst (VBool True)) False [("b", IRConst (VFloat 1))]

-- | @head@ and @tail@ as source has them, total: 'Nothing' (@Left ()@) on the
-- empty list. See 'fromLeftMaybeFwd'.
headFwd :: FDecl
headFwd = maybeOfCons (TVarR (TV "a")) AcHead
headInv :: FDecl
headInv = consOfMaybe (TVarR (TV "a")) (\h -> [h, IRConst (anyOfType (ListOf (TVarR (TV "a"))))])

tailFwd :: FDecl
tailFwd = maybeOfCons (ListOf (TVarR (TV "a"))) AcTail
tailInv :: FDecl
tailInv = consOfMaybe (ListOf (TVarR (TV "a"))) (\t -> [IRConst VAny, t])

-- | A field of a non-empty list, of the given type, as a @Maybe@.
maybeOfCons :: RType -> Accessor -> FDecl
maybeOfCons field acc = FDecl (Forall [TV "a"] [] (ListOf (TVarR (TV "a")) `TArrow` TEither TUnit field))
  ["b"] ["m"]
  (IRIf (nonEmpty "b") (IRConstruct TgRight [IRDestruct acc (IRVar "b")]) (IRConstruct TgLeft [IRConst VUnit]))
  (IRConst (VBool True)) True [("b", IRConst (VFloat 1))]

-- | Its inverse: a list cell around the field, or the empty list.
consOfMaybe :: RType -> (IRExpr -> [IRExpr]) -> FDecl
consOfMaybe field cell = FDecl (Forall [TV "a"] [] (TEither TUnit field `TArrow` ListOf (TVarR (TV "a"))))
  ["m"] ["b"]
  (IRIf (IRDestruct AcIsRight (IRVar "m")) (IRConstruct TgCons (cell (IRDestruct AcFromRight (IRVar "m")))) (IRConst (VList EmptyList)))
  (IRConst (VBool True)) True [("m", IRConst (VFloat 1))]

isNullFwd :: FDecl
isNullFwd = FDecl (Forall [TV "a"] [] (ListOf (TVarR (TV "a")) `TArrow` TBool)) ["a"] ["b"] (IROp OpEq (IRVar "a") (IRConst (VList EmptyList))) (IRConst (VBool True)) True [("a", IRConst (VFloat 1))]
-- Inverse of isNull is either an empty list if true or a list with at least one element
isNullInv :: FDecl 
isNullInv = FDecl (Forall [TV "a"] [] (TBool `TArrow` ListOf (TVarR (TV "a")))) ["b"] ["a"] (IRIf (IRVar "b") (IRConst $ VList EmptyList ) (IRConst $ VList (ListCont VAny AnyList))) (IRConst (VBool True)) True [("b", IRConst (VFloat 1))] 

-- ============================ Higher Order Functions ============================

-- Apply is only a test function for higher order injF
applyFwd :: FDecl
applyFwd = FDecl (Forall [TV "a", TV "b"] [] ((TVarR (TV "a") `TArrow` TVarR (TV "b")) `TArrow` (TVarR (TV "a") `TArrow` TVarR (TV "b")))) ["f", "a"] ["b"] (IRApply (IRVar "f") (IRVar "a")) (IRConst (VBool True)) True [("a", IRConst (VFloat 1))]
applyInv :: FDecl
applyInv = FDecl (Forall [TV "b", TV "a"] [] ((TVarR (TV "a") `TArrow` TVarR (TV "b")) `TArrow` (TVarR (TV "b") `TArrow` TVarR (TV "a")))) ["f", "b"] ["a"] (IRApply (IRVar "f^-1") (IRVar "b")) (IRConst (VBool True)) True [("b", IRApply (IRVar "f^-1'") (IRVar "b"))]

mapFwd :: FDecl
mapFwd = FDecl (Forall [TV "a", TV "b"] [] ((TVarR (TV "a") `TArrow` TVarR (TV "b")) `TArrow` (ListOf (TVarR (TV "a")) `TArrow` ListOf (TVarR (TV "b"))))) ["f", "a"] ["b"] (IRBuiltin BMapList [IRVar "f", IRVar "a"]) (IRConst (VBool True)) True [("a", IRConst (VFloat 1))]
--FIXME: The derivative here is probably wron in general, if the list represents a degenerate distribution. This should probably be something like the determinant of the jacobian
mapInv :: FDecl
mapInv = FDecl (Forall [TV "a", TV "b"] [] ((TVarR (TV "b") `TArrow` TVarR (TV "a")) `TArrow` (ListOf (TVarR (TV "b")) `TArrow` ListOf (TVarR (TV "a"))))) ["f", "b"] ["a"] (IRBuiltin BMapList [IRVar "f^-1", IRVar "b"]) (IRConst (VBool True)) True [("b", invokeStandardFunction stdListProd [IRBuiltin BMapList [IRVar "f^-1'", IRVar "b"]])]

mapLeftFwd :: FDecl
mapLeftFwd = FDecl (Forall [TV "a", TV "b", TV "c"] [] ((TVarR (TV "a") `TArrow` TVarR (TV "c")) `TArrow` (TEither (TVarR (TV "a")) (TVarR (TV "b")) `TArrow` TEither (TVarR (TV "c")) (TVarR (TV "b"))))) ["f", "a"] ["b"]
              (IRIf (IRDestruct AcIsLeft (IRVar "a")) (IRConstruct TgLeft [IRApply (IRVar "f") (IRDestruct AcFromLeft (IRVar "a"))]) (IRVar "a")) (IRConst (VBool True)) True [("a", IRConst (VFloat 1))]
mapLeftInv :: FDecl
mapLeftInv = FDecl (Forall [TV "a", TV "b", TV "c"] [] ((TVarR (TV "c") `TArrow` TVarR (TV "a")) `TArrow` (TEither (TVarR (TV "c")) (TVarR (TV "b")) `TArrow` TEither (TVarR (TV "a")) (TVarR (TV "b"))))) ["f", "b"] ["a"]
              (IRIf (IRDestruct AcIsLeft (IRVar "b")) (IRConstruct TgLeft [IRApply (IRVar "f^-1") (IRDestruct AcFromLeft (IRVar "b"))]) (IRVar "b")) (IRConst (VBool True)) True [("b", IRConst (VFloat 1))]

mapEitherFwd :: FDecl
mapEitherFwd = FDecl (Forall [TV "a", TV "b", TV "c", TV "d"] [] ((TVarR (TV "a") `TArrow` TVarR (TV "c")) `TArrow` ((TVarR (TV "b") `TArrow` TVarR (TV "d")) `TArrow` (TEither (TVarR (TV "a")) (TVarR (TV "b")) `TArrow` TEither (TVarR (TV "c")) (TVarR (TV "d")))))) ["f", "g", "a"] ["b"]
              (IRIf (IRDestruct AcIsLeft (IRVar "a")) (IRConstruct TgLeft [IRApply (IRVar "f") (IRDestruct AcFromLeft (IRVar "a"))]) (IRConstruct TgRight [IRApply (IRVar "g") (IRDestruct AcFromRight (IRVar "a"))])) (IRConst (VBool True)) True [("a", IRConst (VFloat 1))]
mapEitherInv :: FDecl
mapEitherInv = FDecl (Forall [TV "a", TV "b", TV "c", TV "d"] [] ((TVarR (TV "c") `TArrow` TVarR (TV "a")) `TArrow` ((TVarR (TV "d") `TArrow` TVarR (TV "b")) `TArrow` (TEither (TVarR (TV "a")) (TVarR (TV "b")) `TArrow` TEither (TVarR (TV "c")) (TVarR (TV "d")))))) ["f", "g", "b"] ["a"]
              (IRIf (IRDestruct AcIsLeft (IRVar "b")) (IRConstruct TgLeft [IRApply (IRVar "f^-1") (IRDestruct AcFromLeft (IRVar "b"))]) (IRConstruct TgRight [IRApply (IRVar "g^-1") (IRDestruct AcFromRight (IRVar "b"))])) (IRConst (VBool True)) True [("b", IRConst (VFloat 1))]



globalFenv' :: FEnv
globalFenv' = [("double", FPair doubleFwd [doubleInv]),
              ("exp", FPair expFwd [expInv]),
              ("log", FPair expInv [expFwd]),
              ("neg", FPair negFwd [negInv]),
              ("negI", FPair negIFwd [negIInv]),
              ("recip", FPair recipFwd [recipInv]),
              ("sqrt", FPair sqrtFwd [sqrtInv]),
              ("sq", FPair sqFwd [sqInv]),
              ("left", FPair leftFwd [fromLeftFwd]),
              ("right", FPair rightFwd [fromRightFwd]),
              ("fromLeft", FPair fromLeftMaybeFwd [fromLeftMaybeInv]),
              ("fromRight", FPair fromRightMaybeFwd [fromRightMaybeInv]),
              -- Partial extractors: the field reads of a `case` arm on Left/Right, behind
              -- its test ("SPLL.Pattern"). Source cannot name them ('reservedIdentifierReason').
              ("fromLeftPartial", FPair fromLeftFwd [leftFwd]),
              ("fromRightPartial", FPair fromRightFwd [rightFwd]),
              ("isLeft", FPair isLeftFwd [isLeftInv]),
              ("isRight", FPair isRightFwd [isRightInv]),
              ("plus", FPair plusFwd [plusInv1, plusInv2]),
              ("plusI", FPair plusIFwd [plusIInv1, plusIInv2]),
              ("mult", FPair multFwd [multInv1, multInv2]),
              ("multI", FPair multIFwd [multIInv1, multIInv2]),
              ("not", FPair notFwd [notInv]),
              ("and", FPair andFwd []),
              ("or", FPair orFwd []),
              ("gt", FPair gtFwd []),
              ("lt", FPair ltFwd []),
              ("max", FPair maxFwd []),
              (collapseName, FPair collapseFwd []),
              ("eq", FPair eqFwd [eqInv1, eqInv2]),
              ("Cons", FPair consFwd [consInvHead, consInvTail]),
              ("TCons", FPair tConsFwd [tConsInvFst, tConsInvSnd]),
              ("fst", FPair fstFwd [fstInv]),
              ("snd", FPair sndFwd [sndInv]),
              ("head", FPair headFwd [headInv]),
              ("tail", FPair tailFwd [tailInv]),
              -- Partial like 'fromLeftPartial', and as reserved: the fields of a
              -- `case` arm on a non-empty list.
              ("headPartial", FPair headPartialFwd [headPartialInv]),
              ("tailPartial", FPair tailPartialFwd [tailPartialInv]),
              ("apply", FPair applyFwd [applyInv]),
              ("map", FPair mapFwd [mapInv]),
              ("mapLeft", FPair mapLeftFwd [mapLeftInv]),
              ("mapEither", FPair mapEitherFwd [mapEitherInv]),
              ("isNull", FPair isNullFwd [isNullInv])]

globalFEnv :: [ADTDecl] -> FEnv
globalFEnv adtsDecl = localizedBuiltins ++ concatMap fPairsFromADT adtsDecl

-- | The builtins with their variables moved into the local namespace. A
-- constant, so it is localized once per process: every name lookup goes
-- through 'globalFEnv', and redoing the renaming on each one was over half
-- of ModalityInfer's time on an ADT-heavy program (planEnumRecJointState).
localizedBuiltins :: FEnv
localizedBuiltins = map (fmap localizePair) globalFenv'

-- | The sigil marking an FDecl-local name (see 'FDecl'). Deliberately outside
-- the identifier alphabet of SPLL, Python and Julia alike, so no user-chosen
-- name can coincide with a local; 'stripTemplateLocal' removes it before a
-- name could be emitted.
templateSigil :: Char
templateSigil = '%'

-- | Move a name into the FDecl-local namespace.
templateLocal :: String -> String
templateLocal = (templateSigil :)

isTemplateLocal :: String -> Bool
isTemplateLocal (c:_) = c == templateSigil
isTemplateLocal []    = False

stripTemplateLocal :: String -> String
stripTemplateLocal n = if isTemplateLocal n then tail n else n

-- | The built-in declarations are written with plain local names, for
-- readability of the table above, and moved into the local namespace here.
-- Renaming by string is safe for them -- unlike for the ADT-generated
-- declarations, which are therefore built with 'templateLocal' names directly
-- -- because a built-in body references no global function: every 'IRVar' in
-- it is one of its own locals (or a local's @^-1@/@^-1'@ derivative).
-- @Internals/FDecl namespaces@ pins that, together with the invariant
-- 'renameDecl' enforces.
localizePair :: FPair -> FPair
localizePair (FPair fwd invs) = FPair (localize fwd) (map localize invs)
  where
    localize d = foldr (\n -> renameDeclUnchecked n (templateLocal n)) d (inputVars d ++ outputVars d)

-- Creates a instance of a FPair, that has identifier names given by a monadic function. m should be a supply monad
-- Works by having each identifier renamed using this function
instantiate :: (Monad m) => (String -> m String) -> [ADTDecl] -> String -> m FPair
instantiate gen adtsDecl n = do
  let (FPair fwd inv) = case lookup n (globalFEnv adtsDecl) of
                             Just f -> f
                             Nothing -> error ("InjF " ++ n ++ " not found!")
  let FDecl {inputVars=v1, outputVars=v2} = fwd
  let allVarNames = v1 ++ v2  -- All indentifier names in the InjF
  -- The generator sees the bare name, so the sigil never reaches emitted code.
  newVarNames <- mapM (gen . stripTemplateLocal) allVarNames -- These are the new names given by the gen function
  let instantiateDecl d = foldr (\(old, new) decl -> renameDecl old new decl) d (zip allVarNames newVarNames) -- Rename all identifiers with the new names
  return (FPair (instantiateDecl fwd) (map instantiateDecl inv))

rename :: String -> String -> IRExpr -> IRExpr
rename old new (IRVar n) | n == old = IRVar new
rename old new (IRVar n) | n == old ++ "^-1" = IRVar (new ++ "^-1")
rename old new (IRVar n) | n == old ++ "^-1'" = IRVar (new ++ "^-1'")
rename old new (IRConst (VAnyExcept e)) = IRConst (VAnyExcept (map (rename old new) e))
rename _ _ expr = expr

renameAll :: String -> String -> IRExpr -> IRExpr
renameAll old new = irMap (rename old new)

-- | Substitute @new@ for the FDecl-local @old@ (and its @^-1@/@^-1'@ forms)
-- throughout the declaration. Only a 'templateLocal' name may be renamed: a
-- global function reference in the body is spelled without the sigil, so
-- insisting on it here is what makes capturing one impossible rather than
-- merely unlikely (see 'FDecl').
renameDecl :: String -> String -> FDecl -> FDecl
renameDecl old new d
  | isTemplateLocal old = renameDeclUnchecked old new d
  | otherwise = error ("renameDecl: '" ++ old ++ "' is not an FDecl-local name; "
                       ++ "renaming it could capture a global function reference")

renameDeclUnchecked :: String -> String -> FDecl -> FDecl
renameDeclUnchecked old new FDecl {contract=sig, inputVars=inVars, outputVars=outVars, body=expr, applicability=app, deconstructing=decons, derivatives=derivs} =
  FDecl {contract=sig, inputVars=map renS inVars, outputVars=map renS outVars, body=ren expr, applicability=ren app, deconstructing=decons, derivatives=map (Data.Bifunctor.bimap renS ren) derivs}
  where
    ren = renameAll old new-- A function that renames old to new
    renS s = if s == old then new else s  -- A function that replaces old string with new strings


-- | True if a named InjF is a multi-field "field constructor": every input is
-- independently recoverable from the single output via a deconstructing inverse
-- (Cons, TCons, and user-ADT constructors with >= 2 fields). These need product
-- inference (each field inferred against its recovered sub-sample, results
-- multiplied) rather than the additive PlusConstraint semantics of ordinary
-- multi-argument InjFs. Single-field constructors are excluded; they are already
-- handled correctly by the single-probabilistic-parameter InjF path.
isFieldConstructor :: [ADTDecl] -> String -> Bool
isFieldConstructor adtsDecl name =
  isObsConstructor adtsDecl name && constructorArity adtsDecl name >= 2

-- | True if a named InjF is a /constructor/: every input is independently
-- recoverable from the single output via a deconstructing inverse. This is
-- 'isFieldConstructor' without its arity-2 floor, so it also admits the
-- single-field constructors @left@ and @right@ and one-field user ADT
-- constructors.
--
-- The two differ because they answer different questions. 'isFieldConstructor'
-- asks "does this need product inference?", which a single field does not.
-- This one asks "is this a constructor application the observation tree should
-- descend through?" (task @observation-mask-analysis@) — and it must, because
-- a query @Left ANY@ against a @left (...)@ tree masks every leaf under the
-- tag, exactly as the design requires.
--
-- A function that takes a value apart is none, though its inverse may take its
-- answer apart too: @fromLeft@ and @head@ answer a @Maybe@, @isNull@ a Bool.
isObsConstructor :: [ADTDecl] -> String -> Bool
isObsConstructor adtsDecl name =
  case lookup name (globalFEnv adtsDecl) of
    Just (FPair FDecl{inputVars=ins, outputVars=[_], deconstructing=False} invs) ->
         not (null ins)
      && length invs == length ins
      && all (\FDecl{inputVars=iv, deconstructing=d} -> length iv == 1 && d) invs
    _ -> False

-- | The partial read a total one is, behind its test: @headPartial@ for @head@.
partialRead :: [ADTDecl] -> String -> Maybe String
partialRead adtsDecl name
  | name `elem` ["head", "tail", "fromLeft", "fromRight"] = Just (name ++ "Partial")
  | otherwise = listToMaybe [ fieldRead d name | d <- adtsDecl, isPartialField d, (_, fs) <- constructors d, name `elem` map fst fs ]

-- | Whether an InjF asks a value for its constructor and nothing else.
isConstructorTest :: [ADTDecl] -> String -> Bool
isConstructorTest adtsDecl name =
  name `elem` ["isNull", "isLeft", "isRight"] || name `elem` [ "is" ++ c | d <- adtsDecl, (c, _) <- constructors d ]

-- | The number of fields of a constructor InjF (0 for anything else).
constructorArity :: [ADTDecl] -> String -> Int
constructorArity adtsDecl name =
  case lookup name (globalFEnv adtsDecl) of
    Just (FPair FDecl{inputVars=ins} _) -> length ins
    _                                   -> 0

isHigherOrder :: [ADTDecl] -> String -> Bool
isHigherOrder adtsDecl name =
  case lookup name (globalFEnv adtsDecl) of
    Nothing -> False
    Just (FPair FDecl {contract=Forall _ _ c} _) -> hasArrowParameter c
  where
    hasArrowParameter rt =
      case rt of
        TArrow (TArrow _ _) _ -> True
        TArrow _ a -> hasArrowParameter a
        _ -> False

getFunctionParamIdx :: [ADTDecl] -> String -> [Int]
getFunctionParamIdx adtsDecl name =
  case lookup name (globalFEnv adtsDecl) of
    Nothing -> []
    Just (FPair FDecl {contract=Forall _ _ c} _) -> findArrowParameter c
  where
    findArrowParameter rt =
      case rt of
        TArrow (TArrow _ _) a -> 0: map (+1) (findArrowParameter a)
        TArrow _ a -> map (+1) (findArrowParameter a)
        _ -> []

propagateValues :: [ADTDecl] -> String -> [[Value]] -> [Value]
propagateValues adtsDecl name values = case sequence (propagateValuesLazily adtsDecl name values) of
  Left _ -> []
  Right l -> l

-- | 'propagateValues' one operand tuple at a time: the forward function's
-- result on each tuple of the operands' cross product, in cross-product order,
-- produced lazily.
--
-- 'propagateValues' has to see every tuple before it can answer (one failed
-- evaluation voids the whole list), so its cost is the size of the cross
-- product even when the distinct results are few -- @a == b@ over two V-value
-- operands evaluates V^2 tuples to learn that the answer is @{True, False}@.
-- A caller that knows when it has seen enough ('SPLL.Analysis', which stops
-- once the result type's whole domain has turned up) consumes this instead and
-- stops early (task agreement-compile-time-quadratic-in-domain).
propagateValuesLazily :: [ADTDecl] -> String -> [[Value]] -> [Either String Value]
propagateValuesLazily adtsDecl name values = map (fmap (fmap failConversionRev) . generateDet noNeurals adtOnlyEnv []) letInBlocks
  where
    -- An environment of just the ADTs' implicit functions; checking it is the
    -- handover for this interpreter use (it holds no function groups).
    adtOnlyEnv = either (\err -> error ("propagateValuesLazily: " ++ showIRTypeError err)) id
                   (checkIR [] (IREnv [] (map irADTDecl adtsDecl) []))
    letInBlocks = map (foldr (\(n, p) e -> IRLetIn n (IRConst (fmap failConversionFwd p)) e) fwdExpr) namedParams
    namedParams = map (zip paramNames) applicableProd
    -- An ADT field read / constructor test is partial: it is undefined on a
    -- value of a sibling constructor, and 'implicitFunctionImpl' says so with an
    -- 'error', not a 'Left' this could catch. Enumerating a multi-constructor
    -- domain therefore has to drop those tuples before evaluating, leaving the
    -- read's domain as its own constructor's values. A total accessor
    -- ('maybeFieldFPair') answers for all of them.
    applicableProd
      | isJust (partialRead adtsDecl name) = valueProd
      | otherwise = filter (implicitFunctionApplicable (map irADTDecl adtsDecl) irName) valueProd
    irName = case lookup name (fieldReads adtsDecl) of
      Just (c, i) | (f : _) <- [ fst (fs !! i) | d <- adtsDecl, (c', fs) <- constructors d, c' == c ] -> f
      _ -> name
    valueProd = sequence values
    FPair FDecl {inputVars = paramNames, body = fwdExpr} _ = lookupFPair adtsDecl name

parameterCount :: [ADTDecl] -> String -> Int
parameterCount adtsDecl name = do
  case lookup name (globalFEnv adtsDecl) of
    Just (FPair FDecl {inputVars=params} _) -> length params
    _ -> error $ "Unknown InjF: " ++ name

hasAnyExcept :: [ADTDecl] -> String -> Bool
hasAnyExcept adtsDecl name =
  case lookup name (globalFEnv adtsDecl) of
    Just (FPair _ invs) -> any (hasAnyExceptExpr . body) invs
    _ -> error $ "Unknown InjF: " ++ name


hasAnyExceptExpr :: IRExpr -> Bool
hasAnyExceptExpr (IRConst (VAnyExcept _)) = True 
hasAnyExceptExpr e = any hasAnyExceptExpr (getIRSubExprs e)

failConversionFwd :: Expr -> IRExpr
failConversionFwd = error "Error during value conversion. This should not happen"

failConversionRev :: IRExpr -> Expr
failConversionRev = error "Error during value conversion. This should not happen"

fPairsFromADT :: ADTDecl -> [(String, FPair)]
fPairsFromADT decl = concatMap (fPairsFromADTConstructor decl) (constructors decl)

fPairsFromADTConstructor :: ADTDecl -> ADTConstructorDecl  -> [(String, FPair)]
fPairsFromADTConstructor decl constr@(constrName, fields) = constrFPair:isFunctionFPair:fieldFPairs
  where
    constrFPair = (constrName, FPair fwdConstr (map invConstr fieldNames))
    isFunctionFPair = fPaisOfADTIsFunction adtName constr
    fieldFPairs = concat [ (fieldRead decl f, fPairFromADTField adtRT constr field)
                           : [ (f, maybeFieldFPair decl constr field) | isPartialField decl ]
                         | field@(f, _) <- fields ]
    adtName = dataName decl
    adtRT = TADT adtName
    fieldNames = map fst fields
    -- The constructor's field parameters are FDecl locals, like its sample
    -- variable: 'templateLocal' keeps them apart from the accessor functions,
    -- which the inverses below reference under the very same field names.
    fieldNames' = map (templateLocal . ("f_" ++)) fieldNames
    fieldRTs = map snd fields
    constrRT = foldr TArrow (TADT adtName) fieldRTs
    applicationExpr = foldl (\e n -> IRApply e (IRVar n)) (IRVar constrName) fieldNames'
    derivs = map (\n -> (n, IRConst $ VFloat 1)) fieldNames'
    fwdConstr = FDecl (Forall [] [] constrRT) fieldNames' [smp] applicationExpr (IRConst $ VBool True) False derivs
    rtOfField f = fromJust $ lookup f fields
    -- The inverse deconstructs the sample with a field accessor, which is only
    -- defined when the sample actually carries this constructor. Without the
    -- guard, inference for a multi-constructor ADT evaluates every
    -- constructor's contribution unconditionally and the accessor throws on a
    -- sample built by a sibling constructor. Any-tolerant, since a marginal
    -- wildcard stands for a value of every constructor.
    invConstr f = FDecl (Forall [] [] (adtRT `TArrow` rtOfField f)) [smp] [templateLocal ("f_" ++ f)] (IRApply (IRVar f) (IRVar smp)) (isConstrGuard constrName (IRVar smp)) True [(smp, IRConst $ VFloat 1)]
    smp = templateLocal "b"

fPaisOfADTIsFunction :: String -> ADTConstructorDecl -> (String, FPair)
fPaisOfADTIsFunction adtName (constrName, rTypes) = (isFName, fPair)
  where
    isFName = "is" ++ constrName 
    fPair = FPair fwdIs [invIs]
    fwdIs = FDecl (Forall [] [] (TADT adtName `TArrow` TBool)) [a] [b] (IRApply (IRVar isFName) (IRVar a)) (IRConst $ VBool True) False [(a, IRConst $ VFloat 1)]
    constrWithAnys = allAnyFields (constrName, rTypes)
    invIs = FDecl (Forall [] [] (TBool `TArrow` TADT adtName)) [b] [a] (IRIf (IRVar b) constrWithAnys (IRConst $ VAnyExcept [constrWithAnys])) (IRConst $ VBool True) False [(b, IRConst $ VFloat 1)]
    a = templateLocal "a"
    b = templateLocal "b"

-- | A field of a type with several constructors as source reads it: the field
-- in a @Just@, or 'Nothing' (@Left ()@) on any other constructor. See 'headFwd'.
--
-- What a 'Nothing' says of the value is the sibling constructor with every
-- field open, where there is one. Where there are several, it is what the
-- failed constructor test says ('fPaisOfADTIsFunction').
maybeFieldFPair :: ADTDecl -> ADTConstructorDecl -> (String, RType) -> FPair
maybeFieldFPair decl constr@(ownerName, _) (fieldName, fieldRT) = FPair fwd [inv]
  where
    adtRT = TADT (dataName decl)
    maybeRT = TEither TUnit fieldRT
    fwd = FDecl (Forall [] [] (adtRT `TArrow` maybeRT)) [a] [m]
      (IRIf (IRApply (IRVar ("is" ++ ownerName)) (IRVar a)) (IRConstruct TgRight [IRApply (IRVar fieldName) (IRVar a)]) (IRConstruct TgLeft [IRConst VUnit]))
      (IRConst $ VBool True) True [(a, IRConst $ VFloat 1)]
    inv = FDecl (Forall [] [] (maybeRT `TArrow` adtRT)) [m] [a]
      (IRIf (IRDestruct AcIsRight (IRVar m)) (allAnyFieldsExcept constr fieldName (IRDestruct AcFromRight (IRVar m))) otherwiseBuilt)
      (IRConst $ VBool True) True [(m, IRConst $ VFloat 1)]
    otherwiseBuilt = case [ c | c <- constructors decl, fst c /= ownerName ] of
      [sibling] -> allAnyFields sibling
      _ -> IRConst (VAnyExcept [allAnyFields constr])
    a = templateLocal "a"
    m = templateLocal "m"

fPairFromADTField :: RType -> ADTConstructorDecl -> (String, RType) -> FPair
fPairFromADTField adtRT constr@(ownerName, _) (fieldName, fieldRT) = FPair fwd [inv]
  where
    -- Reading a field is only applicable to a sample carrying the constructor
    -- that declares it; see 'invConstr'.
    fwd = FDecl (Forall [] [] (adtRT `TArrow` fieldRT)) [a] [b] (IRApply (IRVar fieldName) (IRVar a)) (isConstrGuard ownerName (IRVar a)) True [(a, IRConst $ VFloat 1)]
    inv = FDecl (Forall [] [] (fieldRT `TArrow` adtRT)) [b] [a] (allAnyFieldsExcept constr fieldName (IRVar b)) (IRConst $ VBool True) False [(b, IRConst $ VFloat 1)]
    -- FDecl locals, disjoint from the accessor reference @IRVar fieldName@
    -- even when the field is itself called @a@ or @b@ (see 'FDecl').
    a = templateLocal "a"
    b = templateLocal "b"

-- | Runtime test that @v@ carries constructor @cName@, used as the
-- applicability guard of every inverse that deconstructs an ADT sample. A
-- marginal wildcard passes: @ANY@ stands for a value of any constructor, and
-- the enclosing inference handles it through its own Any-safe path.
isConstrGuard :: String -> IRExpr -> IRExpr
isConstrGuard cName v =
  IRIf (IRUnaryOp OpIsAny v) (IRConst $ VBool True) (IRApply (IRVar ("is" ++ cName)) v)

-- | A value of the constructor with every field a position-correct wildcard.
allAnyFields :: ADTConstructorDecl -> IRExpr
allAnyFields (constrName, fields) = foldl IRApply (IRVar constrName) [ IRConst (anyOfType rt) | (_, rt) <- fields ]

allAnyFieldsExcept :: ADTConstructorDecl -> String -> IRExpr -> IRExpr
allAnyFieldsExcept (constrName, fields) toFill fillExpr = foldl IRApply (IRVar constrName) fieldValues
  where
    fieldValues = map (\(fieldName, fieldRT) -> if fieldName == toFill then fillExpr else IRConst (anyOfType fieldRT)) fields
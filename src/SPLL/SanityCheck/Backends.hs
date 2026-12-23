{-# LANGUAGE PatternSynonyms #-}
-- | What check 3 of the @sanity-check@ command ("SPLL.SanityCheck") needs to put the
-- interpreter's queries to an emitted Python module, in a process of its own
-- ("SPLL.TestKit.PythonSession"): the networks and arguments as the module takes them, and
-- when the two answers agree.
module SPLL.SanityCheck.Backends
  ( backendNetworks
  , backendArguments
  , holdsSymbol
  , holdsFunction
  , backendAgrees
  ) where

import Control.Applicative ((<|>))
import Control.Monad (zipWithM)
import Data.Foldable (toList)
import Data.List (zip4)
import Data.Maybe (isJust, isNothing)

import SPLL.IntermediateRepresentation (IRValue)
import SPLL.IR.Neural (NeuralOracle, NeuralPrimitive(..), lookupNeuralPrimitive)
import SPLL.IR.PResult (pattern VProbDimBC)
import SPLL.IR.Value
import SPLL.Lang.Lang (neuralInputType)
import SPLL.Lang.Types (ADTDecl(..), Program(..))
import SPLL.SanityCheck.Invariants
import SPLL.TestKit.Answer (Answer(..), answersAgreeBy, resultAnswer)
import SPLL.TestKit.PythonSession
import SPLL.Typing.RType (RType(..))

-- | The program's networks, as the module calls them: the oracle that the interpreter
-- asks.
backendNetworks :: Program -> NeuralOracle -> [Network]
backendNetworks prog oracle =
  [ Network name (maybe InSymbol inputShape (neuralInputType ty)) (logits . neuralEval net)
  | (name, ty, _) <- neurals prog, Just net <- [lookupNeuralPrimitive name oracle] ]
  where
    logits v = case v of
      VList xs -> [ x | VFloat x <- toList xs ]
      _ -> error ("a network answered " ++ show v)
    inputShape t = case t of
      TFloat -> InFloat
      TInt -> InInt
      TBool -> InBool
      Tuple a b -> InPair (inputShape a) (inputShape b)
      TTensor sh e -> InTensor sh (inputShape e)
      _ -> InSymbol

-- | The arguments of a function as an emitted module takes them. A network's @Symbol@ in a
-- batched module is a column with one handle for each value, wherever in the arguments it
-- is. 'Left' if there is no form for one. May raise, like the code generator, at a value
-- that Python has none for.
backendArguments :: [ADTDecl] -> Mode -> [RType] -> [IRValue] -> Either String [String]
backendArguments decls mode types args = (++ map plainArgument (drop (length types) args)) <$> zipWithM go types args
  where
    go t v
      | mode == Scalar || not (holdsSymbol decls t) = Right (plainArgument v)
      | otherwise = case (t, v) of
          (TSymbol, _) -> symbolArgument v
          (Tuple a b, VTuple x y) -> pairArgument <$> go a x <*> go b y
          (TEither a _, VEither (Left x)) -> eitherArgument . Left <$> go a x
          (TEither _ b, VEither (Right y)) -> eitherArgument . Right <$> go b y
          (ListOf a, VList xs) -> listArgument <$> mapM (go a) (toList xs)
          (TADT _, VADT c xs) | fields : _ <- [ fs | d <- decls, (c', fs) <- constructors d, c' == c ], length fields == length xs ->
            recordArgument c <$> zipWithM go (map snd fields) xs
          _ -> Left ("a Symbol inside a " ++ show t ++ " has no batched form")

-- | Is there a @Symbol@ in some value of this type?
holdsSymbol :: [ADTDecl] -> RType -> Bool
holdsSymbol = holds (== TSymbol)

-- | Is there a function in one?
holdsFunction :: [ADTDecl] -> RType -> Bool
holdsFunction = holds (\t -> case t of { TArrow _ _ -> True; _ -> False })

holds :: (RType -> Bool) -> [ADTDecl] -> RType -> Bool
holds wanted decls = go []
  where
    go seen t = wanted t || case t of
      Tuple a b -> go seen a || go seen b
      TEither a b -> go seen a || go seen b
      ListOf a -> go seen a
      TTensor _ a -> go seen a
      TADT name | name `notElem` seen -> or [ go (name : seen) f | d <- decls, dataName d == name, (_, fs) <- constructors d, (_, f) <- fs ]
      _ -> False

-- | Is a backend's answer the interpreter's own? 'Nothing' if they agree, but that is no
-- evidence ('evident'). The dimension, the impossibility flag and a per-value query's
-- domain agree exactly, the probability within 'configTolerance': both run the same IR in
-- the same arithmetic. In log space ('True') it is the logs that are compared, since an
-- exponential would lose most of them.
backendAgrees :: Bool -> IRValue -> IRValue -> Maybe Verdict
backendAgrees inLogs own theirs = case (elements own, elements theirs) of
  (Just (as, domain), Just (bs, domain'))
    | length as /= length bs || domain /= domain' -> differ
    | otherwise -> foldr worse Nothing (zipWith one as bs)
  (Nothing, _) -> Just (Just ("not a probability result: " ++ show own))
  _ -> differ
  where
    differ = Just (Just ("the interpreter has " ++ show own ++ ", the module " ++ show theirs))
    -- A disagreement outweighs an agreement, and that outweighs no evidence.
    worse a b | Just (Just _) <- a = a
              | Just (Just _) <- b = b
              | otherwise = a <|> b

    elements v = case resultAnswer v of
      Just a -> Just ([(a, branchCount v)], [])
      Nothing -> case decodePerValueCounted v of
        Right (pv, counts) -> Just ( [ (Answered p d i, n) | (p, d, i, n) <- zip4 (pvProbs pv) (pvDims pv) (pvImposs pv) (maybe (repeat Nothing) (map Just) counts) ]
                                   , map valueTokens (pvValues pv) )
        Left _ -> Nothing

    branchCount v = case v of { VProbDimBC _ _ n -> Just n; _ -> Nothing }

    one (a, countA) (b, countB)
      -- Check 5 has the last word on an answer that is no number.
      | Answered p _ _ <- a, isNaN p = Nothing
      | not (answersAgreeBy near a b) || not (sameCount countA countB) = differ
      | Answered p d _ <- a, Answered q _ _ <- b, not (evidence d p q) = Nothing
      | otherwise = Just Nothing

    sameCount a b = case (a, b) of
      (Just x, Just y) -> close configTolerance 1 x y
      _ -> isNothing a && isNothing b

    near d p q
      -- Only a mass is near another in absolute terms: a complement in log space may be
      -- -inf on one side and the log of a rounding error on the other. A density too small
      -- for a Double has a log like any other.
      | inLogs = p == q || nearLogs p q || (d == 0 && close configTolerance d (exp p) (exp q))
      | otherwise = close configTolerance d p q
    evidence d p q
      | inLogs = nearLogs p q || isJust (evident configTolerance d (exp p) (exp q) Nothing)
      | otherwise = isJust (evident configTolerance d p q Nothing)
    -- A relative error of 1e-6 in what they are the logs of. The rounding of a long sum
    -- grows with it.
    nearLogs p q = not (isInfinite p || isInfinite q) && abs (p - q) <= max (tolRelative configTolerance) (1e-12 * abs p)

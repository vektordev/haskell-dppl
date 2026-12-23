{-# LANGUAGE PatternSynonyms #-}
-- | What a backend answered, and when two answers agree: the protocol every
-- agreement driver prints (one line per query), the serializers a driver uses
-- to print a value, and the tolerance the comparison allows.
--
-- Part of @nest-ir:runner@, which @nest-ir:testkit@ re-exports (design
-- @ir-self-contained-test-suite@, S2). It
-- knows nothing of SPLL programs: the frontend's typed agreement property
-- ("BackendAgreement") and the IR fuzz generator ("IRFuzz") both read their
-- drivers' output through it.
module SPLL.TestKit.Answer
  ( probTolerance
  , Answer(..)
  , probAgrees
  , resultAnswer
  , answersAgree
  , answersAgreeBy
  , parseAnswerLine
  , readNum
  , oneLine
  , pythonSerializer
  , juliaSerializer
  ) where

import Data.Char (toLower, isSpace)
import Data.Maybe (fromMaybe)
import Text.Read (readMaybe)

import SPLL.IntermediateRepresentation (IRValue)
import SPLL.IR.PResult (pattern VProbDim, pattern VProbDimBC, resultImpossible)

-- | Absolute tolerance for probability comparisons: a backend against the
-- interpreter, and (spliced into generated Julia and Python assertion code)
-- the corpus's end2end checks against their expected values.
probTolerance :: Double
probTolerance = 0.0001

-- | What one engine said at one point. 'Raised' is any failure to produce a
-- number: an exception in the backend, a module that did not load, codegen
-- throwing on the Haskell side, or (for the interpreter) a 'Left'.
--
-- 'AnsweredVec' is a body query's vector: @[mu, sigma]@ or the logit vector.
-- A 'Nothing' slot is not compared: a writeLogits slot of a dead arm holds iid
-- noise (task @writelogits-dead-arm-nan@), recognised by the interpreter
-- answering it differently under two seeds.
--
-- A generate query's interpreter answer is 'Generates' (its own generate ran
-- without raising); a backend answers it 'Sampled' (the sample's tokens, as
-- 'pythonSerializer' prints them), and a sample the caller's support check
-- rejects is reported as 'BadSample' with the reason.
data Answer = Answered Double Int Bool      -- ^ probability, dim, impossible
            | AnsweredVec [Maybe Double]
            | Raised String
            | Generates
            | Sampled [String]
            | BadSample String
  deriving (Show, Eq)

-- | Probabilities agree when both are NaN, both are the same infinity, or
-- they are within 'probTolerance', relative above 1 (a density can be large,
-- and a fixed absolute tolerance on 1e4 would be a demand for bit-equality).
probAgrees :: Double -> Double -> Bool
probAgrees a b
  | isNaN a || isNaN b = isNaN a && isNaN b
  | isInfinite a || isInfinite b = a == b
  | otherwise = abs (a - b) <= probTolerance * max 1 (max (abs a) (abs b))

-- | An evaluated probability or integrate result, but for its branch count. topK drops the
-- impossibility flag.
resultAnswer :: IRValue -> Maybe Answer
resultAnswer r = case r of
  VProbDim p d -> Just (Answered p d flag)
  VProbDimBC p d _ -> Just (Answered p d flag)
  _ -> Nothing
  where flag = fromMaybe False (resultImpossible r)

answersAgree :: Answer -> Answer -> Bool
answersAgree = answersAgreeBy (const probAgrees)

-- | The same, given when two probabilities of a dimension agree. The dimension and the
-- impossibility flag agree exactly.
answersAgreeBy :: (Int -> Double -> Double -> Bool) -> Answer -> Answer -> Bool
answersAgreeBy near a b = case (a, b) of
  (Answered p1 d1 i1, Answered p2 d2 i2) -> near d1 p1 p2 && d1 == d2 && i1 == i2
  (AnsweredVec xs, AnsweredVec ys) -> length xs == length ys && and (zipWith slot xs ys)
  _ -> False
  where slot (Just x) (Just y) = near 0 x y
        slot _ _ = True

oneLine :: String -> String
oneLine = take 400 . map (\c -> if c == '\n' then ' ' else c)

-- | The Python definition of @_ser@: a value as prefix tokens, for a driver
-- that prints what a call returned. An ADT value is an instance of a class
-- the module defined (so its name is bound to it in the module's namespace);
-- its field values are in @_fields@, in order. A rank-1 tensor (a Python
-- list) is @v<length>@ and its elements; only the IR fuzz generator
-- ('IRFuzz.valueAgrees') reads that token so far. Expects @_pl@ to be the
-- imported @pythonLib@.
pythonSerializer :: [String]
pythonSerializer =
  [ "def _ser(v, ns):"
  , "    out = []"
  , "    def go(v):"
  , "        if isinstance(v, bool): out.append('b1' if v else 'b0')"
  , "        elif isinstance(v, int): out.append('i' + repr(v))"
  , "        elif isinstance(v, float): out.append('f' + repr(v))"
  , "        elif v is None: out.append('u')"
  , "        elif isinstance(v, _pl.T): out.append('t'); go(v.t1); go(v.t2)"
  , "        elif isinstance(v, _pl.Left): out.append('l'); go(v.val)"
  , "        elif isinstance(v, _pl.Right): out.append('r'); go(v.val)"
  , "        elif isinstance(v, _pl.ConsInferenceList): out.append('c'); go(v.value); go(v.next)"
  , "        elif isinstance(v, _pl.EmptyInferenceList): out.append('n')"
  , "        elif isinstance(v, list):"
  , "            out.append('v' + str(len(v)))"
  , "            for x in v: go(x)"
  , "        elif ns.get(type(v).__name__) is type(v):"
  , "            fs = getattr(v, '_fields', [])"
  , "            out.append('a' + type(v).__name__); out.append(str(len(fs)))"
  , "            for f in fs: go(f)"
  , "        else: out.append('?' + type(v).__name__)"
  , "    go(v)"
  , "    return ' '.join(out)"
  ]

-- | The Julia definition of @_ser@, 'pythonSerializer''s twin: an ADT value
-- is a struct of a program module (@ProgN@).
juliaSerializer :: [String]
juliaSerializer =
  [ "function _ser(v, out)"
  , "  if v isa Bool; push!(out, v ? \"b1\" : \"b0\")"
  , "  elseif v isa Integer; push!(out, \"i\" * string(v))"
  , "  elseif v isa AbstractFloat; push!(out, \"f\" * repr(Float64(v)))"
  , "  elseif v === nothing; push!(out, \"u\")"
  , "  elseif v isa JuliaSPPLLib.T; push!(out, \"t\"); _ser(v.t1, out); _ser(v.t2, out)"
  , "  elseif v isa JuliaSPPLLib.Left; push!(out, \"l\"); _ser(v.val, out)"
  , "  elseif v isa JuliaSPPLLib.Right; push!(out, \"r\"); _ser(v.val, out)"
  , "  elseif v isa JuliaSPPLLib.ConsInferenceList; push!(out, \"c\"); _ser(v.value, out); _ser(v.next, out)"
  , "  elseif v isa JuliaSPPLLib.EmptyInferenceList; push!(out, \"n\")"
  , "  elseif v isa AbstractVector; push!(out, \"v\" * string(length(v))); for x in v; _ser(x, out); end"
  , "  elseif isstructtype(typeof(v)) && startswith(string(nameof(parentmodule(typeof(v)))), \"Prog\")"
  , "    push!(out, \"a\" * string(nameof(typeof(v)))); push!(out, string(nfields(v)))"
  , "    for k in 1:nfields(v); _ser(getfield(v, k), out); end"
  , "  else; push!(out, \"?\" * replace(string(typeof(v)), ' ' => '_'))"
  , "  end"
  , "  return out"
  , "end"
  ]

-- | One line of driver output (@R@ an inference answer, @V@ a body query's
-- vector, @S@ a value's serializer tokens, @E@ a query that raised, @L@ a
-- module that did not load): @(program, Just query, answer)@ for a query,
-- @(program, Nothing, Raised msg)@ for a module that did not load.
parseAnswerLine :: String -> Maybe (Int, Maybe Int, Answer)
parseAnswerLine l = case words l of
  -- The dim is printed as the backend returned it, not through a float
  -- conversion, and must read back as an integer: @0 == 0.0@ holds in both
  -- Python and Julia, so a converted or compared dim would hide a backend
  -- that answers a float one (task presult-dim-as-int).
  ("R" : i : j : p : d : imp : _) -> do
    i' <- readMaybe i; j' <- readMaybe j
    p' <- readNum p; b <- readBool imp
    return (i', Just j', case readMaybe d of
      Just d' -> Answered p' d' b
      Nothing -> Raised ("the dim is not an integer: " ++ d))
  ("V" : i : j : xs) -> do
    i' <- readMaybe i; j' <- readMaybe j
    vs <- mapM readNum xs
    return (i', Just j', AnsweredVec (map Just vs))
  ("S" : i : j : toks) -> do
    i' <- readMaybe i; j' <- readMaybe j
    return (i', Just j', Sampled toks)
  ("E" : i : j : _) -> do
    i' <- readMaybe i; j' <- readMaybe j
    return (i', Just j', Raised (dropFields 3 l))
  ("L" : i : _) -> do
    i' <- readMaybe i
    return (i', Nothing, Raised ("module did not load: " ++ dropFields 2 l))
  _ -> Nothing
  where
    dropFields n = dropWhile isSpace . go n
      where go 0 s = s
            go k s = go (k - 1 :: Int) (dropWhile (not . isSpace) (dropWhile isSpace s))
    readBool s = case map toLower s of
      "true" -> Just True
      "false" -> Just False
      _ -> Nothing

-- | Python's @repr@ and Julia's @repr@ of a Float64, read back exactly:
-- @inf@/@Inf@, @nan@/@NaN@, an exponent with an explicit @+@, and Python's
-- @1e-05@ (no fractional part) all have to be handled, none of which
-- 'read' accepts.
readNum :: String -> Maybe Double
readNum s0 = case map toLower s0 of
  "inf" -> Just (1 / 0)
  "-inf" -> Just (-1 / 0)
  "nan" -> Just (0 / 0)
  "-nan" -> Just (0 / 0)
  s -> readMaybe (fixup s)
  where
    fixup s = let (mant, ex) = break (== 'e') s
                  mant' = if '.' `elem` mant then mant else mant ++ ".0"
                  ex' = case ex of
                          ('e' : '+' : r) -> 'e' : r
                          _ -> ex
              in mant' ++ ex'

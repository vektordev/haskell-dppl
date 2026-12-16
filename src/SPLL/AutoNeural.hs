module SPLL.AutoNeural(
  makeAutoNeural
, makeForwardDecl
, planLayoutString
, InputSlot (..)
, inputSlots
, inputWidth
, inputLayoutString
, makePartitionPlan
, resolvePartitionAnnotation
, neuralIRSignature
, PartitionPlan (..)
, makeProb
, getSize
, adtFlagSlots
, planIndexOf
, validateWriteLogitsGaussian
, makeTopLevelWriteLogitsFun
, topLevelWriteLogitsPlan
, fitPlanToSupport
, neuralReadLogitsSuffix
, deadSlotFill
, stripDeadSlotFills
, planReadOf
, planProjectedReadOf
, continuousSlots
, continuousSlotPaths
) where

import SPLL.Lang.Types
import SPLL.IntermediateRepresentation
import SPLL.IR.PResult (ResultLayout(..), ResultField(..), packFields)
import SPLL.CompilerConfig
import SPLL.Typing.RType
import SPLL.IR.Type (IRType(..))
import SPLL.IRTypeBridge (irTypeOfRType)
import SPLL.Lang.Lang
import SPLL.ReservedNames (neuralReadLogitsSuffix, queryParamName, componentNormalName, topKCutoffName)
import StandardLibrary
import SPLL.Semiring (Semiring (..), mkSemiring, fromLinearSR, scaledNormalDensity, sumAllSR)

import Data.List (find, elemIndex, intercalate, isPrefixOf)
import Utils
import Data.Maybe (fromJust, fromMaybe, isJust, listToMaybe, maybeToList)
import Control.Applicative ((<|>))
import Data.Either (isRight)

-- basic strucutre:
--  get the partition plan.
--  Let's call the actual network name_getSize.
--  Call the NN to receive a vector.
--  index into vector and interpret as distribution.
--  provide sampling and inference.

-- Neural declarations forward-declare a read-logits network (Symbol -> RType): NN1, which
-- SPLL reads. Each builds an `<name>_auto` IRFunGroup with sampling and probability/density
-- readers. It hosts NO writeLogits function: the logit-vector bridge ("turn an SPLL output
-- value into logits") belongs to whichever SPLL *function* produces that value, keyed to
-- that function's own prob/normal (see 'makeTopLevelWriteLogitsFun' / task
-- encode-per-function-endpoints).  The reverse (source -> Symbol) shape has been removed; it
-- is rejected at validation.
--
-- registry: the standalone PartitionPlan annotation registry (Program.writeLogitsDecls).
-- An entry for this declaration's target type takes precedence over the declaration's own
-- "of" clause -- see 'resolvePartitionAnnotation'.
makeAutoNeural :: [ADTDecl] -> CompilerConfig -> [(RType, MultiValue)] -> NeuralDecl -> IRFunGroup
makeAutoNeural adtDecls conf registry decl@(name, declType, tag) =
  case neuralValueType declType of
    Just target ->
      -- Read-logits case: input -> target, the input any admissible type
      -- ('isNeuralInputType'). The forward-decl string (NN1's input and required output
      -- layouts) rides along as the group's doc so codegen emits it beside the readers.
      makeReadLogitsFunGroup adtDecls conf name target (resolvePartitionAnnotation registry target tag) (makeForwardDecl adtDecls registry decl)
    Nothing -> error $ "Invalid neural declaration for " ++ name ++ ": a neural network must have the form (input -> target), "
                    ++ "its input Symbol, Float, a Tensor[...] of a scalar, or a tuple of those"

-- | Resolve the MultiValue annotation for a PartitionPlan target/source type: the tag
-- passed in directly (a declaration's own "of" clause) if there is one, else the
-- registry entry for the type (SPLL.Lang.Types.writeLogitsDecls, populated from "neural
-- writeLogits :: T of M" declarations and from every NeuralDecl's own "of" clause as
-- sugar). On a validated program the order is immaterial -- a declaration's clause is
-- registered under its type and the registry admits one annotation per type -- and it
-- is the order 'SPLL.Lang.Lang.resolveNeuralAnnotation' uses, so the two agree on any
-- program. 'makePartitionPlan' falls back to 'autoDeriveMultiValue' when this resolves
-- to 'Nothing'.
resolvePartitionAnnotation :: [(RType, MultiValue)] -> RType -> Maybe MultiValue -> Maybe MultiValue
resolvePartitionAnnotation registry ty tag = tag <|> lookup ty registry

-- | The IR type of a neural declaration of type @rt@, for the checker
-- ('SPLL.IR.Neural.neuralSignature'). In the IR a network maps its input to
-- its logit vector, a list of floats ("MockNN"). A 'TSymbol' input is opaque
-- to the IR (the interpreter's mocks read a tuple encoding out of it), so it
-- is typed as a variable. 'Nothing' for a declaration that is not
-- @input -> target@ with an admissible input.
neuralIRSignature :: RType -> Maybe IRType
neuralIRSignature rt = do
  inp <- neuralInputType rt
  t <- if inp == TSymbol then Just (ITVar 0) else irTypeOfRType inp
  return (ITArrow t (ITList ITFloat))

-- 'neuralReadLogitsSuffix' (re-exported above) is the naming convention
-- 'makeReadLogitsFunGroup' uses to mark a read-logits network's own
-- 'IRFunGroup': the network's declared name with that suffix appended. It is
-- owned by 'SPLL.ReservedNames', which rejects a user definition landing on it.

-- Read-logits: Symbol -> target. Generates sampling and probability reader functions for NN1.
-- It hosts no writeLogits function (that lives on the value-producing SPLL function).
-- fwdDecl is the human-readable forward declaration (NN1's required output layout); it is
-- stored as the group's doc so codegen emits it as a header comment beside the readers.
makeReadLogitsFunGroup :: [ADTDecl] -> CompilerConfig -> String -> RType -> Maybe MultiValue -> String -> IRFunGroup
makeReadLogitsFunGroup adtDecls conf name target tag fwdDecl =
  IRFunGroup (name ++ neuralReadLogitsSuffix)
    -- Under --noGenerate no generate function is emitted at all: Main.generate is gone, so
    -- nothing could reach this sampler, and at vocabulary scale it is dead weight
    -- (task nogenerate-keeps-neural-sampler).
    (if noGenerate conf then Nothing
     else Just (IRLambda symbol $ makeGen adtDecls plan name, "Wrapper for the neural network function"))
    (Just (makeProb adtDecls conf plan, "Inference function for neural network function"))
    Nothing
    Nothing
    Nothing
    fwdDecl
    []
    -- The read-logits network's own query domain is its target type's (M3). Every such
    -- group's prob also takes the symbol, so the batched backend's arity rule
    -- keeps dense mode off them for now; recording it here is the truthful
    -- answer rather than a placeholder.
    (fmap multiValueToIR $ listToMaybe $ filter multiValueIsFinite (maybeToList tag ++ [mv | Right mv <- [autoDeriveMultiValue adtDecls target]]))
    Nothing
    where plan = makePartitionPlan adtDecls target tag

-- | Forward declaration of a neural network (NN1): a human-readable description of the
-- read-logits network's input layout ('inputLayoutString') and required logit-vector
-- output layout ('planLayoutString').  Emitted by codegen via the group's doc (see
-- 'makeReadLogitsFunGroup').  The reverse (source -> Symbol) shape has been removed, so
-- only the read-logits shape is rendered.
makeForwardDecl :: [ADTDecl] -> [(RType, MultiValue)] -> NeuralDecl -> String
makeForwardDecl adtDecls registry (name, declType, tag) =
  case (neuralInputType declType, neuralValueType declType) of
    (Just input, Just target) ->
      "neural ReadLogits " ++ name ++ " :: (" ++ prettyRType input ++ " -> " ++ prettyRType target ++ ")\n"
        ++ "NN1 input " ++ inputLayoutString input ++ "\n"
        ++ "NN1 required output "
        ++ planLayoutString (makePartitionPlan adtDecls target (resolvePartitionAnnotation registry target tag))
    _ -> "neural Declaration " ++ name ++ " :: " ++ show declType ++ " (invalid: a neural network must be input -> target)"

-- | One leaf of a network input's flat packing (task tensor-type-shaped-neural-inputs):
-- the slots @[slotStart, slotStart + slotWidth)@ hold a scalar of type 'slotElem'. A
-- @Float@ or @Symbol@ leaf is one slot; a tensor leaf is 'shapeNumel' slots of its
-- element type, row-major ('slotShape' is its shape).
data InputSlot = InputSlot
  { slotStart :: Int
  , slotWidth :: Int
  , slotElem  :: RType
  , slotShape :: Maybe Shape
  , slotPath  :: String   -- ^ @fst / snd@ breadcrumb from the input's root, @""@ at the root
  } deriving (Show, Eq)

-- | The flat packing order of a network input: element-major, tuple fields left to
-- right, tensor elements row-major (outermost axis first). The order 'MockNN'
-- packs and unpacks a mock input in. It is /not/ a contract on a real network:
-- the emitted code passes the input structurally (a tuple stays a tuple, so a
-- denoiser receives @(x_t, t)@ apart for its timestep embedding; decision
-- D-input of task tensor-gaussian-heads-rd-diffusion), and nothing flattens it.
-- Only admissible input types ('isNeuralInputType') have a layout.
inputSlots :: RType -> [InputSlot]
inputSlots = fst . go 0 ""
  where
    sub p seg = if null p then seg else p ++ " / " ++ seg
    go ix path ty = case ty of
      Tuple a b ->
        let (sa, ix1) = go ix (sub path "fst") a
            (sb, ix2) = go ix1 (sub path "snd") b
        in (sa ++ sb, ix2)
      TTensor sh e -> ([InputSlot ix (shapeNumel sh) e (Just sh) path], ix + shapeNumel sh)
      _ | isNeuralInputType ty -> ([InputSlot ix 1 ty Nothing path], ix + 1)
        | otherwise -> error ("inputSlots: " ++ prettyRType ty ++ " is not a neural input type")

-- | The number of flat slots an input packs into.
inputWidth :: RType -> Int
inputWidth = sum . map slotWidth . inputSlots

-- | The input-layout table 'makeForwardDecl' prints beside the output layout. A bare
-- @Symbol@ input is an opaque handle the network receives unchanged, so it has no
-- table.
inputLayoutString :: RType -> String
inputLayoutString TSymbol = "Symbol (an opaque handle, passed to the network unchanged)"
inputLayoutString ty =
  intercalate "\n" (heading : map tableLine (headerRow : sepRow : rows))
  where
    heading = "layout (" ++ show (inputWidth ty) ++ " values; element-major: tuple fields left to right, tensor elements row-major; "
              ++ "the mocks' packing order -- a network receives the input structurally)"
    rows = [ (rangeStr (slotStart sl) (slotWidth sl), prettyRType (slotElem sl), meaning sl) | sl <- inputSlots ty ]
    meaning sl =
      let what = case slotShape sl of
            Just sh -> "Tensor" ++ prettyShape sh ++ " elements, row-major"
            Nothing | slotElem sl == TSymbol -> "opaque handle"
                    | otherwise -> "scalar"
      in if null (slotPath sl) then what else slotPath sl ++ ": " ++ what
    headerRow = ("idx", "type", "meaning")
    sepRow = (replicate w1 '-', replicate w2 '-', replicate (length "meaning") '-')
    fst3 (a, _, _) = a
    snd3 (_, b, _) = b
    w1 = maximum (map (length . fst3) (headerRow : rows))
    w2 = maximum (map (length . snd3) (headerRow : rows))
    pad w x = x ++ replicate (max 0 (w - length x)) ' '
    tableLine (a, b, c) = pad w1 a ++ "  " ++ pad w2 b ++ "  " ++ c
    rangeStr ix n = if n <= 1 then show ix else show ix ++ ".." ++ show (ix + n - 1)

-- | A human-readable, multi-line *table* describing a PartitionPlan's flat logit-vector
-- layout.  One row per leaf slot, with columns: index-range / constraint / semantic note.
-- The note carries the structural path (fst/snd, Either L/R, ctor/field) down to the leaf's
-- meaning, so every row names both its real logit slot(s) and what they encode.  Documents
-- both the read-logits network's forward-declaration (NN1's required output, via
-- 'makeForwardDecl') and each endpoint's writeLogits function (NN2's input, via the
-- writeLogits doc).  Multi-line output is safe: codegen comments every line of a doc
-- (see CodeGenPyTorch/CodeGenJulia).
--
-- __The layout is a wire format.__ A trained network's output head is laid out
-- by it, so changing any plan's slot order is a retraining event for every
-- checkpoint trained against it. In particular a tensor ('TensorPlan') is
-- laid out /element-major/, elements row-major: @[mu_1, sigma_1, mu_2,
-- sigma_2, ...]@ for a @Tensor[n] Float@ (decision D6 of design
-- tensors-in-core-language). That is what @n@ times the element plan gives,
-- and it is the layout of the equivalent nested-tuple program
-- (@(Float, (Float, ...))@), so a network trained against the tuple spelling
-- reads the tensor spelling unchanged. Should a tensor of tuples ever be
-- admitted and prefer field-major (structure-of-arrays) order, this table
-- would carry two conventions.
planLayoutString :: PartitionPlan -> String
planLayoutString plan =
  intercalate "\n" (heading : tableLine headerRow : tableLine sepRow : map tableLine rows)
  where
    heading       = "PartitionPlan layout (" ++ show (getSize plan) ++ " logits)"
    (rows, _)     = planRows 0 "" plan
    headerRow     = ("idx", "constraint", "meaning")
    fst3 (a,_,_)  = a
    snd3 (_,b,_)  = b
    w1            = maximum (map (length . fst3) (headerRow : rows))
    w2            = maximum (map (length . snd3) (headerRow : rows))
    sepRow        = (replicate w1 '-', replicate w2 '-', replicate (length "meaning") '-')
    pad w s       = s ++ replicate (max 0 (w - length s)) ' '
    tableLine (a, b, c) = pad w1 a ++ "  " ++ pad w2 b ++ "  " ++ c

    -- Append a child segment to a semantic path, "" being the root.
    sub p seg = if null p then seg else p ++ " / " ++ seg

    -- 'planRows ix path p' lays 'p' out starting at flat logit index 'ix', tagging each row
    -- with the breadcrumb 'path'. Indices match makeProbRec/makeGenRec exactly. Returns the
    -- rows and the next free index (ix + getSize p).
    planRows :: Int -> String -> PartitionPlan -> ([(String, String, String)], Int)
    planRows ix path (TuplePlan a b) =
      let (ra, ix1) = planRows ix  (sub path "fst") a
          (rb, ix2) = planRows ix1 (sub path "snd") b
      in (ra ++ rb, ix2)
    planRows ix path (EitherPlan l r) =
      let flagRow   = (show ix, "0..1", sub path "Either flag = P(left)")
          (rl, ix1) = planRows (ix + 1) (sub path "L") l
          (rr, ix2) = planRows ix1      (sub path "R") r
      in (flagRow : rl ++ rr, ix2)
    planRows ix path p@(Discretes rty tag) =
      let n    = getSize p
          desc = case tag of
                   MultiDiscretes vals -> "enum " ++ show rty ++ " " ++ showVals vals
                   _                   -> "enum " ++ show rty
      in ([(rangeStr ix n, "softmax", sub path desc)], ix + n)
    -- One row for the whole tensor rather than one per element, so the
    -- layout table, like the reader, is O(1) in the tensor's size.
    planRows ix path p@(TensorPlan sh elemPlan) =
      let n = getSize p
          w = getSize elemPlan
          desc = "Tensor" ++ prettyShape sh ++ " elements, element-major, row-major: element k is "
                 ++ (if elemPlan == Continuous
                       then "Gaussian mu at " ++ show ix ++ " + " ++ show w ++ "k, sigma (> 0) at "
                              ++ show (ix + 1) ++ " + " ++ show w ++ "k"
                       else "slots " ++ show ix ++ " + " ++ show w ++ "k ..")
      in ([(rangeStr ix n, "per element", sub path desc)], ix + n)
    planRows ix path Continuous =
      ([ (show ix,       "free", sub path "Gaussian mu")
       , (show (ix + 1), "> 0",  sub path "Gaussian sigma") ], ix + 2)
    planRows ix path (ADTPlan name constrs) =
      let nFlags   = adtFlagSlots constrs
          flagRows = [ (rangeStr ix nFlags, "softmax",
                        sub path (name ++ " ctor flags: " ++ intercalate "|" (map fst constrs)))
                     | nFlags > 0 ]
          renderConstr (acc, cix) (cName, fields) =
            let (frs, cix') = renderFields cix (sub path cName) fields
            in (acc ++ frs, cix')
          (constrRows, ixEnd) = foldl renderConstr ([], ix + nFlags) constrs
      in (flagRows ++ constrRows, ixEnd)

    -- a constructor's fields are laid out sequentially, each its own breadcrumb segment.
    renderFields ix _    [] = ([], ix)
    renderFields ix path fields =
      foldl (\(acc, cix) (j, f) ->
               let (rs, cix') = planRows cix (sub path ("f" ++ show j)) f
               in (acc ++ rs, cix'))
            ([], ix) (zip [0 :: Int ..] fields)

    showVals vals =
      let strs = map showLeafVal vals
      in if length strs <= 6
           then "{" ++ intercalate "," strs ++ "}"
           else "{" ++ intercalate "," (take 5 strs) ++ ",... +" ++ show (length strs - 5) ++ "}"
    showLeafVal (VBool b)  = show b
    showLeafVal (VInt i)   = show i
    showLeafVal (VFloat f) = show f
    showLeafVal v          = show v

    rangeStr ix n = if n <= 1 then show ix else show ix ++ ".." ++ show (ix + n - 1)


-- | The @data@ declaration a plan names. Plans are built against the same
-- declaration list they are later walked with, so a miss is a mismatched
-- environment rather than anything the SPLL program can express.
lookupADTDecl :: String -> [ADTDecl] -> ADTDecl
lookupADTDecl name adtDecls = fromMaybe
  (error ("AutoNeural: no `data` declaration for ADT '" ++ name ++ "'"))
  (find ((== name) . dataName) adtDecls)

-- | 'makePartitionPlan' is the only producer of 'Discretes', and it only builds
-- one from an explicit enumeration. Any other tag in that slot means a plan was
-- assembled by hand and its logit layout is undefined.
discretesTagError :: String -> RType -> MultiValue -> a
discretesTagError fn ty tag = error
  (fn ++ ": Discretes plan for " ++ show ty ++ " carries " ++ show tag
      ++ " instead of an explicit enumeration")

data PartitionPlan = TuplePlan PartitionPlan PartitionPlan -- Logit layout: first, then second.
                   | EitherPlan PartitionPlan PartitionPlan -- Logit layout: flag, then left, then right
                   | Discretes RType MultiValue -- Logit layout: Enumerated values in order of "tagToValues"
                   | ADTPlan String [(String, [PartitionPlan])] -- Logit layout: Flag for each constructor (none for a single one, see 'adtFlagSlots'), then each field of each constructor
                   | Continuous -- Logit layout: Mu, Sigma
                   -- | A tensor of independent elements, each laid out by the
                   -- element plan (task tensor-gaussian-heads-rd-diffusion).
                   -- Logit layout: element-major, elements row-major -- the
                   -- whole element plan of element 0, then of element 1, ...
                   -- See 'planLayoutString' for why that order is a wire format.
                   -- Only a 'Continuous' element is built ('makePartitionPlan'):
                   -- a tensor is probabilistic only over Float (decision C of
                   -- design tensors-in-core-language).
                   | TensorPlan Shape PartitionPlan
                   deriving (Show, Eq)

vector :: String
vector = "l_x_neural_out"

symbol :: String
symbol = "l_x_neural_in"

-- | The element-position binder of a tensor plan's reader and sampler.
tensorElemVar :: String
tensorElemVar = "l_x_neural_el"

-- The read-logits network's reader assembles its result tuple by hand rather than through
-- IRCompiler's PResult algebra, so the impossibility flag (design
-- inference-result-side-channels) has to be supplied here too -- callers unpack
-- all four fields. There is no guard or indicator to take the fact from: the
-- value is a product of logit reads. What can be said soundly is that a
-- vanishing *mass* means no slot was selected, i.e. an impossible sample, while
-- a vanishing density is just a small density -- so the flag is derived from
-- the value only on the dim-0 side. Both dim and the probability are let-bound
-- (dim is a constant for every non-mixed plan and folds away).
--
-- The probability is built over the compile's 'Semiring' (task
-- read-logits-network-linear-under-logspace): a slot is a linear softmax value,
-- carried in with 'fromLinearSR'; a Gaussian slot pair reads the native log-pdf
-- leaf ('scaledNormalDensity'); factors combine with 'srTimes', the Either
-- right flag is 'srComplement' of the left one, and constructor alternatives
-- with 'sumAllSR'. Under the linear semiring every one of these is the
-- arithmetic this function always emitted, so a default compile is unchanged;
-- under --logSpace the reader answers a log-probability like every other
-- PResult producer. The branch count stays linear in both (it is a count).
makeProb :: [ADTDecl] -> CompilerConfig -> PartitionPlan -> IRExpr
makeProb adtDecls conf plan = IRLambda vector (IRLambda queryParamName
  (IRLetIn probVar m (IRLetIn dimVar dim
    (packFields WithBranchCount resultField))))
  where
    -- Only the arithmetic domain matters here: the reader has no alternatives
    -- to maximize over (its constructor sum has one live term), so the
    -- sum-product family stands for every family.
    sr = mkSemiring SRSumProduct (logSpace conf)
    (m, dim, bc) = makeProbRec sr adtDecls plan 0 (IRVar queryParamName)
    probVar = "l_dec_p"
    dimVar  = "l_dec_dim"
    imposs  = IRIf (IROp OpEq (IRVar dimVar) (IRConst (VInt 0)))
                   (IROp OpEq (IRVar probVar) (srZero sr))
                   (IRConst (VBool False))
    resultField f = case f of
      FieldProb       -> IRVar probVar
      FieldDim        -> IRVar dimVar
      FieldBranches   -> bc
      FieldImpossible -> imposs

-- Takes a Tag from a Discretes type and a sample, and builds code that returns the index of the sample in the tag.
-- step 1: turn the tag into a list of values.
-- step 2: Use IRApply "indexOf" to find the index of the value in the list
indexOf :: MultiValue -> IRExpr -> IRExpr
indexOf (MultiDiscretes vals) sample = invokeStandardFunction stdIndexOf [sample, IRConst (constructVList (map valueToIR vals))]
indexOf tag _ = error ("indexOf: expected an explicit enumeration, got " ++ show tag)


-- | (probability in @sr@, dim, linear branch count) of @sample@ under @plan@,
-- whose logit region starts at slot @ix@.
makeProbRec :: Semiring -> [ADTDecl] -> PartitionPlan -> Int -> IRExpr -> (IRExpr, IRExpr, IRExpr)
makeProbRec sr _adtDecls (Discretes _rty tag) ix sample = (noAny sr sample guarded, IRConst (VInt 0), IRConst (VFloat 0))
  where
    -- 'indexOf' is total only on members of the declared `of` domain (it folds
    -- to a fall-through select chain or to the sample itself), so a query at
    -- any other value would read another slot or index out of bounds. Such a
    -- sample is impossible: the guard answers the semiring zero, from which
    -- 'makeProb' derives the impossibility flag (task
    -- neural-read-query-outside-domain-unchecked).
    guarded = IRIf (IRIsPossible (multiValueToIR tag) sample) p (srZero sr)
    p = fromLinearSR sr (IRBuiltin BListIndex [IRVar vector, IROp OpPlus (indexOf tag sample) (IRConst (VInt ix))])
makeProbRec sr _adtDecls Continuous ix sample = (noAny sr sample p, noAnyDim0 sample (IRConst (VInt 1)), IRConst (VFloat 0))
  where
    -- density of μ + σ·z at x: φ((x − μ)/σ)/σ, with μ = vec[ix], σ = vec[ix+1]
    sigma = IRBuiltin BListIndex [IRVar vector, IRConst (VInt $ ix + 1)]
    mu = IRBuiltin BListIndex [IRVar vector, IRConst (VInt ix)]
    p = scaledNormalDensity sr (IROp OpDiv (IROp OpSub sample mu) sigma) [sigma]
-- A tensor of independent Gaussians, one BMap over the element axis
-- ('BIota'): element k reads its (mu, sigma) at slots ix + 2k, ix + 2k + 1 --
-- the element-major layout -- so the emitted reader is O(1) in the tensor's
-- size. The per-element log-densities are summed (a product of densities is a
-- sum of logs, and 'BReduce' has no product operator), then carried into the
-- compile's semiring. Under the log semiring an element's log-density is the
-- native log-pdf leaf; under the linear one it is the log of the linear leaf,
-- which is what the batched backend lowers (it has no log-pdf leaf) and the
-- same leaf the scalar Gaussian slot reads. The dim is the element count: one per element, as the
-- equivalent tuple program's 'prodP' would add up. Rank 1 only, the one rank
-- the Validator admits for an output (the text backends render no other).
makeProbRec sr _adtDecls (TensorPlan sh Continuous) ix sample =
  (noAny sr sample p, noAnyDim0 sample (IRConst (VInt (shapeNumel sh))), IRConst (VFloat 0))
  where
    k = tensorElemVar
    slot off = IRBuiltin BListIndex [IRVar vector,
                 IROp OpPlus (IRConst (VInt (ix + off))) (IROp OpMult (IRConst (VInt 2)) (IRVar k))]
    mu = slot 0
    sigma = slot 1
    x = IRBuiltin (BIndex 0) [sample, IRVar k]
    dens = scaledNormalDensity sr (IROp OpDiv (IROp OpSub x mu) sigma) [sigma]
    logDens = if srLogSpace sr then dens else IRUnaryOp OpLog dens
    logP = IRBuiltin (BReduce ROpAdd 0) [IRBuiltin BMap [IRLambda k logDens, IRBuiltin (BIota sh) []]]
    p = if srLogSpace sr then logP else IRUnaryOp OpExp logP
makeProbRec _ _ plan@(TensorPlan _ _) _ _ = error ("makeProbRec: only a Float tensor has a plan, got " ++ show plan)
--Not entirely sure how to combine elements in the next case. For now:
--  probabilities of the two tuple elements are multiplied.
--  dims should be added.
--  branch counts of both sides should be added.
makeProbRec sr adtDecls (TuplePlan a b) ix sample = (noAny sr sample (srTimes sr pa pb), noAnyDim0 sample (IROp OpPlus dima dimb), noAny0 sample (IROp OpPlus bca bcb))
  where
    (pa, dima, bca) = makeProbRec sr adtDecls a ix (IRDestruct AcFst sample)
    (pb, dimb, bcb) = makeProbRec sr adtDecls b (ix + getSize a) (IRDestruct AcSnd sample)
makeProbRec sr adtDecls (EitherPlan a b) ix sample = (noAny sr sample
  (IRIf (IRDestruct AcIsLeft sample)
    (srTimes sr pIsLeft aP)
    (srTimes sr pIsRight bP)),
  -- Dim and branch count are both selected by the flag, never added or
  -- weighted: exactly one arm is live, and a count is not a probability
  -- (same rule as the ADTPlan case below).
  noAnyDim0 sample (IRIf (IRDestruct AcIsLeft sample) aDim bDim), noAny0 sample (IRIf (IRDestruct AcIsLeft sample) aBc bBc))
  where
    (aP, aDim, aBc) = makeProbRec sr adtDecls a (ix + 1) (IRDestruct AcFromLeft sample)
    (bP, bDim, bBc) = makeProbRec sr adtDecls b (ix + 1 + getSize a) (IRDestruct AcFromRight sample)
    pIsLeft = fromLinearSR sr (IRBuiltin BListIndex [IRVar vector, IRConst (VInt ix)])
    pIsRight = srComplement sr pIsLeft
makeProbRec sr adtDecls (ADTPlan adtName plans) ix sample = (noAny sr sample p, noAnyDim0 sample dim, noAny0 sample bc)
  where
    adt = lookupADTDecl adtName adtDecls
    constrsInPlan = filter ((`elem` map fst plans) . fst) (constructors adt)
    constrsWithPlan = mapToTup (fromJust . (`lookup` plans) . fst) constrsInPlan
    constrsWithPlanAndIx = mapAppendTup constrsWithPlan constrIx
    constrsWithPlanAndIxAndFlag = mapAppendTup3 constrsWithPlanAndIx flagSlots
    constrIx = scanl (+) (ix + adtFlagSlots plans) (map totalSize plans)
    isConstr constr = IRApply (IRVar ("is" ++ fst constr)) sample
    -- A lone constructor has no flag slot: its flag is statically 1, so the
    -- factor is dropped rather than multiplied in (see 'adtFlagSlots').
    constrGuard constr constrFlag v = IRIf (isConstr constr) (maybe v (\f -> srTimes sr (fromLinearSR sr f) v) constrFlag) (srZero sr)
    -- The dim and the branch count are counts, not weights: they are selected by the constructor test
    -- but never scaled by the constructor's flag probability (which, applied to
    -- a continuous field's dim 1, used to report a fractional dimension).
    constrDimGuard constr d = IRIf (isConstr constr) d (IRConst (VInt 0))
    constrBcGuard constr bc' = IRIf (isConstr constr) bc' (IRConst (VFloat 0))
    constrProbFields constr cPlan cIx constrFlag =
      let (cp, cd, cbc) = makeProbADTConstr sr adtDecls cPlan constr cIx sample
      in (constrGuard constr constrFlag cp, constrDimGuard constr cd, constrBcGuard constr cbc)
    constrProbsFields = map (uncurry4 constrProbFields) constrsWithPlanAndIxAndFlag
    -- Exactly one constructor test holds, so the semiring sum has one live term.
    p = sumAllSR sr [cp | (cp, _, _) <- constrProbsFields]
    (dim, bc) = foldr (\(_, d1, b1) (d2, b2) -> (IROp OpPlus d1 d2, IROp OpPlus b1 b2)) (IRConst (VInt 0), IRConst $ VFloat 0) constrProbsFields
    flagSlots
      | adtFlagSlots plans == 0 = repeat Nothing
      | otherwise = map (\fIx -> Just (IRBuiltin BListIndex [IRVar vector, IRConst (VInt fIx)])) [ix ..]


makeProbADTConstr :: Semiring -> [ADTDecl] -> [PartitionPlan] -> ADTConstructorDecl -> Int -> IRExpr -> (IRExpr, IRExpr, IRExpr)
makeProbADTConstr sr adtDecls plans (_cName, fields) ix sample = foldr multProbs prob1 fieldsProb
  where
    prob1 = (srOne sr, IRConst (VInt 0), IRConst (VFloat 0))
    multProbs (p0, d0, bc0) (p1, d1, bc1) = (srTimes sr p0 p1, IROp OpPlus d0 d1, IROp OpPlus bc0 bc1)
    fieldIx = scanl (+) ix (map getSize plans)
    fieldsProb = map (\(plan, pIx, fName) -> makeProbRec sr adtDecls plan pIx (IRApply (IRVar fName) sample)) (zip3 plans fieldIx (map fst fields))


makeGen :: [ADTDecl] -> PartitionPlan -> String ->  IRExpr
makeGen adtDecls plan nn_name = IRLetIn vector (IRApply (IRVar nn_name) (IRVar "l_x_neural_in")) (makeGenRec adtDecls plan 0)

makeGenRec :: [ADTDecl] -> PartitionPlan -> Int -> IRExpr
makeGenRec adtDecls (TuplePlan a b) ix = IRConstruct TgTuple [makeGenRec adtDecls a ix, makeGenRec adtDecls b (ix + getSize a)]
makeGenRec adtDecls (EitherPlan a b) ix = IRIf
  (IROp OpLessThan (IRSample IRUniform) (IRBuiltin BListIndex [IRVar vector, IRConst (VInt ix)]))
    (IRConstruct TgLeft [makeGenRec adtDecls a (ix + 1)])
    (IRConstruct TgRight [makeGenRec adtDecls b (ix + 1 + getSize a)])
makeGenRec _adtDecls (Discretes _rty (MultiDiscretes vals)) ix = lottery (map valueToIR vals) ix
makeGenRec _adtDecls Continuous ix = IROp OpPlus
  (IROp OpMult (IRSample IRNormal) (IRBuiltin BListIndex [IRVar vector, IRConst (VInt $ ix + 1)]))
  (IRBuiltin BListIndex [IRVar vector, IRConst (VInt ix)])
-- A Float tensor: element k is mu_k + sigma_k * z_k with a fresh z_k per
-- element, its slots read as in 'makeProbRec'.
makeGenRec _adtDecls (TensorPlan sh Continuous) ix =
  IRBuiltin BMap [IRLambda k (IROp OpPlus (IROp OpMult (IRSample IRNormal) (slot 1)) (slot 0)), IRBuiltin (BIota sh) []]
  where
    k = tensorElemVar
    slot off = IRBuiltin BListIndex [IRVar vector,
                 IROp OpPlus (IRConst (VInt (ix + off))) (IROp OpMult (IRConst (VInt 2)) (IRVar k))]
makeGenRec _ plan@(TensorPlan _ _) _ = error ("makeGenRec: only a Float tensor has a plan, got " ++ show plan)
-- Flags occupy one slot per constructor *present in the plan* ('adtFlagSlots'), then the
-- fields follow -- matching getSize and makeProbRec.  A depth-limited recursive ADT prunes
-- constructors at its deepest level, so the plan's constructor count can be smaller than the
-- full `constructors adt`; the value region must start right after the flags that actually
-- exist.  A lone constructor has no flag at all: there is no lottery to draw, it is built
-- directly from its fields.
makeGenRec adtDecls (ADTPlan _ [(cName, cPlans)]) ix = makeGenADTConstr adtDecls cPlans cName ix
makeGenRec adtDecls (ADTPlan _ plans) ix = constructorLottery adtDecls plans ix (ix + adtFlagSlots plans)
makeGenRec _adtDecls (Discretes ty tag) _ = discretesTagError "makeGenRec" ty tag

makeGenADTConstr :: [ADTDecl] -> [PartitionPlan] -> String -> Int -> IRExpr
makeGenADTConstr adtDecls plans name ix = foldl IRApply (IRVar name) gens
  where
    ixForField = scanl (+) ix (map (getSize) plans) -- Cumulative field offsets from this constructor's base index
    gens = map (uncurry (makeGenRec adtDecls)) (zip plans ixForField)

totalWeight :: Int -> Int -> IRExpr
-- The accumulator seed must be a float: vecAt indexes the (float) neural output
-- vector, so summing onto a VInt 0 is a type error the interpreter rejects at -O0
-- (the optimizer's `0 + x` identity rule happens to delete it at higher -O levels).
totalWeight nValues startIx = foldl (\rest ix -> IROp OpPlus rest (vecAt ix)) (IRConst (VFloat 0)) [startIx.. startIx + nValues-1]

totalSize :: (String, [PartitionPlan]) -> Int
totalSize ps = sum (map getSize (snd ps))

vecAt :: Int -> IRExpr
vecAt ix = IRBuiltin BListIndex [IRVar vector, IRConst (VInt ix)]

-- | Draw one of @values@ with probability proportional to its weight, the
-- logit slots @startIx .. startIx + length values - 1@.
--
-- One 'BCategoricalIndex' over one 'IRUniform' picks the slot, and the slot is
-- mapped back to its value (task neural-categorical-sampler-nests-v-deep). This
-- used to be a chain of nested 'IRIf's, one per value, each re-summing the
-- remaining weights to condition on not having stopped yet: the same
-- distribution, but O(V^2) emitted text and V levels of nesting, which CPython
-- refuses to import past 98 values ("too many levels of indentation").
--
-- A contiguous ascending 'VInt' domain -- @[0, .., V-1]@, the vocabulary and
-- class-index shape -- maps slot to value arithmetically, and a Bool domain by a
-- comparison; any other domain reads the value out of a constant table, which is
-- O(V) text but no nesting.
lottery :: [IRValue] -> Int -> IRExpr
lottery [value] _ = IRConst value
lottery values startIx = slotToValue values
  (IRBuiltin (BCategoricalIndex startIx (length values)) [IRSample IRUniform, IRVar vector])

slotToValue :: [IRValue] -> IRExpr -> IRExpr
slotToValue values@(VInt k0 : _) slot
  | values == map VInt [k0 .. k0 + length values - 1] =
      if k0 == 0 then slot else IROp OpPlus slot (IRConst (VInt k0))
-- A Bool domain is a comparison rather than a table, so the result is a boolean
-- in every backend -- the batched runtime's table read ('tensor_index') would
-- widen a constant table's entries to floats.
slotToValue [VBool a, VBool b] slot | a /= b =
  IROp OpEq slot (IRConst (VInt (if b then 1 else 0)))
slotToValue values slot =
  IRBuiltin (BIndex 0) [IRBuiltin (BTensor [EFixed (length values)]) (map IRConst values), slot]

constructorLottery :: [ADTDecl] -> [(String, [PartitionPlan])] -> Int -> Int -> IRExpr
constructorLottery _adtDecls [] _flagIx _valueIx = IRError "No element was sampled. There was an error calculating weights!"
constructorLottery adtDecls (plan:plans) flagIx valueIx = IRIf (IROp OpLessThan (IRSample IRUniform) (wtfirst))
  (makeGenADTConstr adtDecls (snd plan) (fst plan) valueIx)
  (constructorLottery adtDecls plans (flagIx + 1) (valueIx + totalSize plan))
  where
    wtfirst = IROp OpDiv (vecAt flagIx) (totalWeight (length plans + 1) flagIx)

getSize :: PartitionPlan -> Int
getSize (TuplePlan a b) = getSize a + getSize b
getSize (EitherPlan a b) = getSize a + getSize b + 1
getSize (Discretes _ (MultiDiscretes vals)) = length vals
getSize (Discretes ty tag) = discretesTagError "getSize" ty tag
getSize (ADTPlan _ plans) = sum (map (sum . map getSize . snd) plans) + adtFlagSlots plans
getSize Continuous = 2
getSize (TensorPlan sh p) = shapeNumel sh * getSize p

-- | Constructor-flag slots an 'ADTPlan' region carries ahead of its field blocks: one
-- softmax slot per constructor present in the plan -- except a lone constructor, which
-- carries none. A width-1 softmax is identically 1.0 whatever the network outputs, so the
-- slot would hold no information, receive no gradient, and leave the readers multiplying
-- by a value that is only correct because it is guaranteed to be 1 (task
-- plan-emits-vacuous-single-constructor-flags). The constructor test is then statically
-- true and every reader drops the flag factor. Every consumer of plan offsets -- here, in
-- 'SPLL.IRCompiler''s plan traversal, and in "MockNN" -- goes through this one function.
--
-- Only the n = 1 case is special. Laying every n-constructor region out with n-1 flags,
-- the way 'EitherPlan' already does, is the consistent endpoint but would re-lay-out every
-- existing plan; it is a separate decision.
adtFlagSlots :: [(String, [PartitionPlan])] -> Int
adtFlagSlots [_]   = 0
adtFlagSlots ctors = length ctors

isDiscrete :: RType -> Bool
isDiscrete TBool = True
isDiscrete TInt = True
isDiscrete (ListOf ty) = isDiscrete ty
isDiscrete (Tuple ty1 ty2) = isDiscrete ty1 && isDiscrete ty2
isDiscrete _other = False

-- | Build the logit-vector layout for an RType paired with an (optional) MultiValue
-- enumeration annotation.
--
-- 'Nothing' and the "_" placeholder (MultiAuto) are auto-derived from the RType where
-- possible (Bool, Float, Tuple/Either/non-recursive ADT of such types); Int and Symbol
-- cannot be auto-derived (unbounded domain) and require an explicit enumeration.
makePartitionPlan :: [ADTDecl] -> RType -> Maybe MultiValue -> PartitionPlan
makePartitionPlan adtDecls ty Nothing = case autoDeriveMultiValue adtDecls ty of
  Right mv -> makePartitionPlan adtDecls ty (Just mv)
  Left err -> error ("AutoNeural: " ++ err ++ " (for neural output type " ++ show ty ++ ")")
makePartitionPlan adtDecls ty (Just MultiAuto) = makePartitionPlan adtDecls ty Nothing
makePartitionPlan adtDecls (Tuple a b) (Just (MultiTuple tag1 tag2)) = TuplePlan (makePartitionPlan adtDecls a (Just tag1)) (makePartitionPlan adtDecls b (Just tag2))
makePartitionPlan adtDecls (TEither l r) (Just (MultiEither lVal rVal)) = EitherPlan (makePartitionPlan adtDecls l (Just lVal)) (makePartitionPlan adtDecls r (Just rVal))
makePartitionPlan adtDecls (TADT name) (Just (MultiADT cVals)) = ADTPlan name (map (\(cn, fields) -> (cn, map (uncurry (makePartitionPlan adtDecls)) fields)) fieldMultiVals)
  where
    adt = lookupADTDecl name adtDecls
    constrs = constructors adt
    fieldRTypes = map (\(c, fs) -> (c, map snd fs)) constrs
    -- An annotation may cover a subset of the constructors (a depth-limited
    -- recursive type prunes some), but never one the `data` declaration lacks.
    constrFieldRTypes mCn = fromMaybe
      (error ("MultiValue annotation for ADT '" ++ name ++ "' names constructor '"
              ++ mCn ++ "', which that type does not declare"))
      (lookup mCn fieldRTypes)
    fieldMultiVals = map (\(mCn, mVals) -> (mCn, zip (constrFieldRTypes mCn) (map Just mVals))) cVals
makePartitionPlan _adtDecls ty@(Tuple {}) (Just tag) = error ("MultiValue annotation for tuple type " ++ show ty ++ " must be a matching tuple, e.g. (..., ...), but got: " ++ show tag)
makePartitionPlan _adtDecls ty@(TEither {}) (Just tag) = error ("MultiValue annotation for Either type " ++ show ty ++ " must be a matching Either, e.g. (... | ...), but got: " ++ show tag)
makePartitionPlan _adtDecls ty@(TADT _) (Just tag) = error ("MultiValue annotation for ADT type " ++ show ty ++ " must be a matching ADT, e.g. {...}, but got: " ++ show tag)
makePartitionPlan _adtDecls ty (Just tag@(MultiDiscretes _)) | isDiscrete ty = Discretes ty tag
makePartitionPlan _adtDecls TFloat (Just MultiContinuous) = Continuous
-- A Float tensor: an independent Gaussian per element (a diagonal head). The
-- annotation is the element's, so @of Real@ (or none) is the only one.
makePartitionPlan _adtDecls (TTensor sh TFloat) (Just MultiContinuous) = TensorPlan sh Continuous
makePartitionPlan _adtDecls ty (Just tag) | isDiscrete ty = error ("MultiValue annotation for discrete type " ++ show ty ++ " must be an explicit enumeration (e.g. [0,1,2]), but got: " ++ show tag)
makePartitionPlan _adtDecls TFloat (Just tag) = error ("enum range supplied to continuous (Float) value in AutoNeural: " ++ show tag ++ ". Use 'Real' or '_' for a continuous value instead.")
makePartitionPlan _adtDecls x y = error ("erroneous combination of type and tag in AutoNeural: " ++ show x ++ " / " ++ show y)

-- Encode dispatch: lay one plan (sub-)tree out into its slice of the flat logit vector.
--
-- Every slot is a *marginal query* against the host function's own prob function.  Two
-- parameters carry the context that makes such a query correct at an arbitrary depth:
--
-- * @wrap@ rebuilds the full sample value from a value at this position, filling every
--   other position with 'VAny' -- identity at the root, @\v -> VTuple v VAny@ inside a
--   tuple's first component, @\v -> VADT "Obj" [v, VAny]@ inside an ADT field, and so on.
--   Composing it on the way down is what keeps a nested slot a marginal rather than a
--   point query.
--
-- * @norm@ is the conditioning normaliser.  It is 'Nothing' at the root, where slots are
--   absolute probabilities.  Inside an Either/ADT arm it is @Just p@ with @p = P(arm)@,
--   and every slot below divides by it -- so a constructor's flag slot holds P(ctor) while
--   its field slots hold P(field value | ctor).  That categorical-times-conditional
--   factorisation is exactly what 'makeProbRec' reads back, which is why the two must
--   agree on it.
--
-- Slot counts per case match 'getSize' exactly (an EitherPlan contributes ONE flag slot,
-- P(Left), since P(Right) is its complement; an ADTPlan contributes one per constructor,
-- or none for a lone constructor -- 'adtFlagSlots').
--
-- outerArgs: IRExprs for the outer lambda parameters already in scope (e.g. [IRVar "sym"]
-- for `main sym = ...`; [] for `main = expr`).  These are forwarded as trailing arguments
-- to the compiled SPLL inference functions (prob, normal).
--
-- This one walker serves both the root and the arms.  It used to be two -- a full
-- top-level dispatch plus a `makeWriteLogitsEitherArm` that handled only Discretes arms and
-- zero-stubbed every composite one, so an ADT field of any non-Discretes plan (a nested
-- enum ADT, a tuple, an Either) was written as zeros while still occupying its slots.  Keeping
-- them separate is what let the arm walker fall behind; hence the single function.
makeWriteLogitsPlan :: (IRValue -> IRValue)  -- ^ wrap: rebuild the full sample value for a marginal query
               -> String                -- ^ prob function name
               -> String                -- ^ normal function name for this position
               -> Maybe IRExpr          -- ^ arm normaliser: P(enclosing arm), or Nothing at the root
               -> [IRExpr]              -- ^ extra arguments of a prob call after the sample (topK's)
               -> PartitionPlan
               -> [IRExpr]              -- ^ outer parameters in scope
               -> IRExpr
makeWriteLogitsPlan wrap probFnName normalFnName norm probExtra plan outerArgs = case plan of
  Discretes _ (MultiDiscretes vals) ->
    irList [ slot (marginal (wrap (valueToIR v))) | v <- vals ]

  Continuous ->
    -- Call normalFnName(outerArgs...) → a (mu, sigma) tuple, then emit [mu, sigma].
    -- 'norm' is not applied: inside an Either/ADT arm normalFnName is already the payload's
    -- (mu, sigma) *given* the arm (IRCompiler generates it only where that is one Normal;
    -- task writelogits-continuous-leaf-under-sum-type), and where it is absent
    -- 'requiredNormalFns' makes 'makeTopLevelWriteLogitsFun'/'validateWriteLogitsGaussian'
    -- refuse the whole writeLogits build before reaching this point.
    let normalResult = foldl IRApply (IRVar normalFnName) outerArgs
    in irList [IRDestruct AcFst normalResult, IRDestruct AcSnd normalResult]

  TuplePlan a b -> concatLists
    [ rec (\v -> wrap (VTuple v VAny)) (normalFnName ++ "_fst") norm a
    , rec (\v -> wrap (VTuple VAny v)) (normalFnName ++ "_snd") norm b
    ]

  -- One flag slot, P(Left); each arm's own slots are conditional on that arm, so they
  -- normalise by the arm probability rather than by the enclosing 'norm'.
  --
  -- Each arm probability is let-bound once and shared by the flag slot, the dead-arm guard
  -- and every conditional slot below it ('guardArm').
  EitherPlan a b ->
    let leftName  = normalFnName ++ "_left"
        rightName = normalFnName ++ "_right"
        pL = armProbName leftName
        pR = armProbName rightName
    in IRLetIn pL (marginal (wrap (VEither (Left  VAny)))) $
       IRLetIn pR (marginal (wrap (VEither (Right VAny)))) $
       concatLists
         [ irList [slot (IRVar pL)]
         , guardArm pL (deadSlotFill pL a) (rec (wrap . VEither . Left)  leftName  (Just (IRVar pL)) a)
         , guardArm pR (deadSlotFill pR b) (rec (wrap . VEither . Right) rightName (Just (IRVar pR)) b)
         ]

  -- One flag slot per constructor ('adtFlagSlots': none for a lone constructor), then each
  -- constructor's field block.  Field slots are conditional on their constructor (see
  -- EitherPlan above).  The normal-function names
  -- mirror 'requiredNormalFns' so its refusal check and this emission cannot disagree.
  --
  -- A constructor's probability is bound only where something reads it: its flag slot
  -- (absent for a lone constructor) or its fields' normaliser and guard (absent for a
  -- fieldless one).
  ADTPlan _ ctors ->
    let ctorAnyVal (cName, fps) = wrap (VADT cName (replicate (length fps) VAny))
        pName (cName, _) = armProbName (normalFnName ++ "_" ++ cName)
        replaceAtLocal j v args = take j args ++ [v] ++ drop (j + 1) args
        fieldWrap cName n j v = wrap (VADT cName (replaceAtLocal j v (replicate n VAny)))
        ctorFields cp@(cName, fps) = guardArm (pName cp) (fillPlans (pName cp) fps) $ concatLists
          [ rec (fieldWrap cName (length fps) j)
                (normalFnName ++ "_" ++ cName ++ "_" ++ show j)
                (Just (IRVar (pName cp))) fp
          | (j, fp) <- zip [0 :: Int ..] fps ]
        flagSlots = if adtFlagSlots ctors == 0 then emptyList
                    else irList [ slot (IRVar (pName cp)) | cp <- ctors ]
        used (_, fps) = adtFlagSlots ctors > 0 || not (null fps)
        bindAll body = foldr (\cp -> IRLetIn (pName cp) (marginal (ctorAnyVal cp))) body (filter used ctors)
    in bindAll (concatLists (flagSlots : map ctorFields ctors))

  Discretes ty tag -> discretesTagError "makeWriteLogitsPlan" ty tag

  -- Invariant: a tensor's continuous slots name no generated normal function
  -- ('requiredNormalFns'), so every writeLogits over one is refused before this.
  TensorPlan _ _ -> error "makeWriteLogitsPlan: a tensor plan has no writeLogits (refused by requiredNormalFns)"
  where
    rec w nf n p = makeWriteLogitsPlan w probFnName nf n probExtra p outerArgs
    irList       = irListE
    emptyList    = IRConst (VList EmptyList)
    marginal s   = IRDestruct AcFst (foldl IRApply (IRVar probFnName) (IRConst s : probExtra ++ outerArgs))
    slot p       = maybe p (IROp OpDiv p) norm

    -- An arm whose probability is exactly zero is dead: its conditional slots would be
    -- 0/0.  Its slots get 'deadSlotFill' instead (task writelogits-dead-arm-nan).  Only
    -- exact zero counts -- an arm of probability 1e-300 is reachable and its conditionals,
    -- though rounding-noisy, are its own.  A statically empty arm has nothing to guard.
    guardArm pVar fill live
      | isEmptyList live = live
      | otherwise        = IRIf (IROp OpEq (IRVar pVar) (IRConst (VFloat 0))) fill live

    -- Statically-empty segments are dropped before folding rather than concatenated
    -- with: a fieldless constructor contributes one, and every nesting level would
    -- otherwise add an identity `listConcat(x, [])` to the emitted vector expression.
    concatLists  = concatIR
    isEmptyList (IRConst (VList EmptyList)) = True
    isEmptyList _                           = False

-- | Name of the let-bound probability of the arm at a plan position.  The position path
-- reuses the normal-function name threading ('requiredNormalFns'), which is already unique
-- per position; the reserved IR-temporary prefix @l_@ keeps it out of the user namespace,
-- and 'deadArmPrefix' is what 'stripDeadSlotFills' recognises a dead-arm guard by.
armProbName :: String -> String
armProbName pos = deadArmPrefix ++ pos

deadArmPrefix :: String
deadArmPrefix = "l_wlarm_"

-- | Fill for a dead region made of several sibling plans (an ADT constructor's fields).
fillPlans :: String -> [PartitionPlan] -> IRExpr
fillPlans pre fps = concatIR [ deadSlotFill (pre ++ "_" ++ show j) fp | (j, fp) <- zip [0 :: Int ..] fps ]

-- | The slots of a dead arm (task writelogits-dead-arm-nan; design 00_bidirectional-autoNeural,
-- "Constructor changes and voided slots").  The design fills them with iid N(0, 1) noise so
-- the decoder learns to gate on the constructor flag; its "Per-slot validity" constraint
-- additionally requires every slot to stay on-manifold.  Both hold here: each slot gets an
-- iid N(0, 1) draw in its *unconstrained* parameterisation, pushed through the slot's link:
--
-- * Continuous: mu = z, sigma = exp z'  (sigma > 0)
-- * Discretes / ADT constructor flags: softmax of k draws  (nonnegative, sum to 1)
-- * Either flag: sigmoid z  (in [0, 1])
--
-- A dead region is dead throughout, so nested Either/ADT regions inside it are filled
-- whole (flags and every arm), with no further guards.  The fill is the only randomness a
-- writeLogits body may hold; 'stripDeadSlotFills' is how the compile-time purity guard
-- tells it apart from a generate-backed live slot.  @pre@ is a unique name prefix for the
-- let-bound draws.
deadSlotFill :: String -> PartitionPlan -> IRExpr
deadSlotFill pre plan = case plan of
  Continuous -> irListE [IRSample IRNormal, IRUnaryOp OpExp (IRSample IRNormal)]
  Discretes _ (MultiDiscretes vals) -> softmaxNoise (pre ++ "_d") (length vals)
  Discretes ty tag -> discretesTagError "deadSlotFill" ty tag
  TuplePlan a b -> concatIR [deadSlotFill (pre ++ "_fst") a, deadSlotFill (pre ++ "_snd") b]
  EitherPlan a b -> concatIR
    [ irListE [sigmoid (IRSample IRNormal)]
    , deadSlotFill (pre ++ "_left") a
    , deadSlotFill (pre ++ "_right") b ]
  -- Invariant: the Validator admits a tensor output only outside every
  -- Either/ADT arm, so no dead region holds one.
  TensorPlan _ _ -> error "deadSlotFill: a tensor plan inside an Either/ADT arm (refused by the Validator)"
  ADTPlan _ ctors -> concatIR $
    (if adtFlagSlots ctors == 0 then irListE [] else softmaxNoise (pre ++ "_flags") (length ctors))
    : [ fillPlans (pre ++ "_" ++ cName) fps | (cName, fps) <- ctors ]
  where
    one = IRConst (VFloat 1)
    sigmoid z = IROp OpDiv one (IROp OpPlus one (IRUnaryOp OpExp (IRUnaryOp OpNeg z)))

-- | k slots of softmax(z_1..z_k), z_i iid N(0, 1).  Each exp z_i is let-bound: it is read
-- twice (numerator and the shared sum), and a sample must not be re-drawn per read.
softmaxNoise :: String -> Int -> IRExpr
softmaxNoise _ 0 = irListE []
softmaxNoise _ 1 = irListE [IRConst (VFloat 1)]
softmaxNoise pre k =
  foldr (\n -> IRLetIn n (IRUnaryOp OpExp (IRSample IRNormal))) body es
  where
    es = [ pre ++ "_e" ++ show i | i <- [0 .. k - 1] ]
    total = pre ++ "_sum"
    body = IRLetIn total (foldr1 (IROp OpPlus) (map IRVar es)) $
           irListE [ IROp OpDiv (IRVar e) (IRVar total) | e <- es ]

-- | Replace every dead-arm fill in a writeLogits body by an empty list, leaving the live
-- slots and the guards' conditions in place.  For the compile-time purity guard
-- ('IRCompiler.requireNoGenerateBacked') only: the dead-slot noise is the one randomness a
-- writeLogits body is allowed, and every live slot must still be exact.  Recognises exactly
-- the guard 'makeWriteLogitsPlan' emits -- an @if l_wlarm_* == 0@ -- which no user program
-- can spell, the @l_@ prefix being reserved.
stripDeadSlotFills :: IRExpr -> IRExpr
stripDeadSlotFills e = case e of
  IRIf c@(IROp OpEq (IRVar v) (IRConst (VFloat 0))) _ live
    | deadArmPrefix `isPrefixOf` v -> IRIf c (irListE []) (stripDeadSlotFills live)
  _ -> irDescend stripDeadSlotFills e

irListE :: [IRExpr] -> IRExpr
irListE = foldr (\x acc -> IRConstruct TgCons [x, acc]) (IRConst (VList EmptyList))

-- | 'stdListConcat' over segments, dropping statically empty ones (see 'makeWriteLogitsPlan').
concatIR :: [IRExpr] -> IRExpr
concatIR xs = case filter (not . isEmptyIR) xs of
  []  -> IRConst (VList EmptyList)
  ys  -> foldr1 (\x acc -> invokeStandardFunction stdListConcat [x, acc]) ys
  where
    isEmptyIR (IRConst (VList EmptyList)) = True
    isEmptyIR _                           = False

-- Build the writeLogits function body, wrapped in one lambda per outer parameter of main.
-- writeLogits(p1)(p2)... derives the logit vector from compiled SPLL inference functions
-- (main_prob, main_normal) — it does NOT call the NN or accept a sample argument.
makeWriteLogits :: [ADTDecl] -> CompilerConfig -> PartitionPlan -> String -> String -> [String] -> IRExpr
makeWriteLogits _adtDecls conf plan probFnName normalFnName paramNames =
  foldr IRLambda body paramNames
  where
    outerArgs = map IRVar paramNames
    body = makeWriteLogitsPlan id probFnName normalFnName Nothing (topKProbArgs conf) plan outerArgs

-- | The arguments a writeLogits body passes its prob function after the sample.
-- Under 'topKThreshold' a prob function also takes the accumulated path
-- probability and the runtime cutoff (as every other caller passes them,
-- 'IRCompiler.unpruned'). writeLogits wants each slot's exact marginal, so the
-- accumulated probability is infinite -- no arm is cut whatever the cutoff --
-- and the cutoff is the compiled-in default (task
-- writelogits-calls-prob-without-topk-arguments). A normal function takes
-- neither.
topKProbArgs :: CompilerConfig -> [IRExpr]
topKProbArgs conf = case topKThreshold conf of
  Nothing -> []
  Just _  -> [IRConst (VFloat (1 / 0)), IRVar topKCutoffName]

-- Find the flat logit-vector index for a given value within a plan.
-- For TuplePlan, searches the left sub-plan first, then the right at offset getSize a.
planIndexOf :: PartitionPlan -> IRValue -> Int
planIndexOf plan v = case planIndexOfMaybe plan v of
  Just i  -> i
  Nothing -> error $ "planIndexOf: value not found in plan"

planIndexOfMaybe :: PartitionPlan -> IRValue -> Maybe Int
planIndexOfMaybe (Discretes _ (MultiDiscretes vals)) v = elemIndex v (map valueToIR vals)
planIndexOfMaybe (TuplePlan a b) v =
  case planIndexOfMaybe a v of
    Just i  -> Just i
    Nothing -> (getSize a +) <$> planIndexOfMaybe b v
planIndexOfMaybe (EitherPlan a _) (VEither (Left v))  = (1 +)             <$> planIndexOfMaybe a v
planIndexOfMaybe (EitherPlan a b) (VEither (Right v)) = (1 + getSize a +) <$> planIndexOfMaybe b v
planIndexOfMaybe _ _ = Nothing

noAny :: Semiring -> IRExpr -> IRExpr -> IRExpr
noAny sr sample = IRIf (IRUnaryOp OpIsAny sample) (srOne sr)

noAny0 :: IRExpr -> IRExpr -> IRExpr
noAny0 sample = IRIf (IRUnaryOp OpIsAny sample) (IRConst $ VFloat 0)

-- | 'noAny0' for a dimension, which is an Int.
noAnyDim0 :: IRExpr -> IRExpr -> IRExpr
noAnyDim0 sample = IRIf (IRUnaryOp OpIsAny sample) (IRConst (VInt 0))

------------------------------------------------------------------------
-- WriteLogits-mode Gaussian validation.
--
-- A `Continuous` slot in a read-logits network's plan is written by querying the SPLL
-- program's normal-parameter function (`main_normal`, or `main_normal_fst`/`_snd` for tuple
-- components) — see `makeWriteLogitsPlan`.  That function only exists when the
-- corresponding output node is Gaussian (PType `PNormal`/`PLogNormal`); for a non-Gaussian
-- continuous output (a mixture produced by `if`, a product of random variables, etc.) the
-- IRCompiler does not generate it.  Writing such an output would otherwise dangle on a
-- missing function reference at runtime.  This check turns that into a clean, attributed
-- compile error pointing at `collapse` (task encode-07).
--
-- The check is writeLogits-specific: a non-Gaussian continuous program is perfectly valid for
-- probability/generate/integrate inference, so this must not be folded into the shared
-- `compile` path.
validateWriteLogitsGaussian :: [ADTDecl] -> [(RType, MultiValue)] -> [NeuralDecl] -> IREnv -> Either CompilerError ()
validateWriteLogitsGaussian adtDecls registry neuralDecls env = mapM_ checkDecl readLogitsDecls
  where
    -- Only read-logits declarations (input -> target) build a query-based writeLogits function.
    readLogitsDecls = [ (name, target, tag) | (name, declTy, tag) <- neuralDecls, Just target <- [neuralValueType declTy] ]
    available = availableNormalFns env
    checkDecl (name, target, tag) =
      let plan     = makePartitionPlan adtDecls target (resolvePartitionAnnotation registry target tag)
          required = requiredNormalFns "main_normal" plan
          missing  = filter (`notElem` available) required
      in if null missing then Right () else Left (writeLogitsGaussianError name missing)
    writeLogitsGaussianError name missing =
      "writeLogits: neural declaration '" ++ name ++ "' has a continuous output slot that cannot "
      ++ "be written (no " ++ intercalate ", " missing ++ "). Either it is not Gaussian (a mixture "
      ++ "produced by `if`, a product of random variables), or it is a continuous payload inside "
      ++ "an Either/ADT that is not one Gaussian given its constructor (a mixture, a payload gated "
      ++ "by its own value, or one produced where the compiler cannot see it), so it is refused "
      ++ "rather than silently zero-stubbed. To fit such a value into the slot, wrap it in "
      ++ "`collapse`, which moment-matches it to a Gaussian."

-- | Normal-parameter function names that `writeLogits` references for the Continuous slots of a
-- plan.  Mirrors the name threading in `makeWriteLogitsPlan` (top-level `main_normal`,
-- tuple components suffixed `_fst`/`_snd`).
--
-- Either/ADT arms recurse too: a continuous leaf inside an arm names an arm-conditional
-- normal function (`_left`/`_right`, `_<ctor>_<field>`), which the IRCompiler generates only
-- where the payload is one Gaussian given its constructor.  Where it is absent,
-- `makeTopLevelWriteLogitsFun`'s `normalsOk` check refuses to build such a writeLogits function
-- (and `validateWriteLogitsGaussian` refuses to run it) rather than silently emitting a zero for
-- the arm's `(mu, sigma)`.  A fully-discrete arm contributes no requirement, so a discrete
-- Either/ADT of any nesting depth stays buildable — `makeWriteLogitsPlan` writes those arms
-- for real, and this list is exactly the continuous residue it cannot.
--
-- The names generated here must match `makeWriteLogitsPlan`'s `normalFnName` threading case for
-- case; they are a single scheme spelled in two places, one deciding refusal and one
-- deciding emission.
requiredNormalFns :: String -> PartitionPlan -> [String]
requiredNormalFns nf Continuous        = [nf]
requiredNormalFns nf (TuplePlan a b)   = requiredNormalFns (nf ++ "_fst") a
                                      ++ requiredNormalFns (nf ++ "_snd") b
requiredNormalFns nf (EitherPlan a b)  = requiredNormalFns (nf ++ "_left") a
                                      ++ requiredNormalFns (nf ++ "_right") b
requiredNormalFns nf (ADTPlan _ ctors) =
  concat [ requiredNormalFns (nf ++ "_" ++ cName ++ "_" ++ show j) fp
         | (cName, fps) <- ctors, (j, fp) <- zip [0 :: Int ..] fps ]
requiredNormalFns _  (Discretes _ _)   = []
-- A tensor has no scalar normal function: a name no compile generates, so a
-- writeLogits over it is refused rather than built (task
-- tensor-gaussian-heads-rd-diffusion; writing a tensor's logits is not built).
requiredNormalFns nf (TensorPlan _ _)  = [nf ++ "_tensor"]

-- | Every Continuous slot of a plan: its position suffix in the 'requiredNormalFns' name
-- scheme (@""@ for a bare Continuous plan) and the offset of its mu (sigma follows).  The
-- offsets are 'makeProbRec''s.  This is how a network read's own Gaussian fields get their
-- component normal functions (task writelogits-continuous-leaf-under-sum-type).
continuousSlots :: PartitionPlan -> [(String, Int)]
continuousSlots plan = [ (concat path, k) | (path, k) <- continuousSlotPaths plan ]

-- | 'continuousSlots' with each suffix kept as its list of path components
-- (@["_Scene_0", "_Obj_1"]@), so a caller can match a prefix component-wise:
-- @"_Scene_1"@ is a string prefix of @"_Scene_10"@ but not a component of it.
continuousSlotPaths :: PartitionPlan -> [([String], Int)]
continuousSlotPaths = go [] 0
  where
    go p ix Continuous      = [(p, ix)]
    go _ _  (Discretes _ _) = []
    go _ _  (TensorPlan _ _) = []
    go p ix (TuplePlan a b)  = go (p ++ ["_fst"]) ix a ++ go (p ++ ["_snd"]) (ix + getSize a) b
    go p ix (EitherPlan a b) = go (p ++ ["_left"]) (ix + 1) a ++ go (p ++ ["_right"]) (ix + 1 + getSize a) b
    go p ix (ADTPlan _ ctors) =
      concat [ go (p ++ ["_" ++ cName ++ "_" ++ show j]) fIx fp
             | ((cName, fps), cIx) <- zip ctors (scanl (+) (ix + adtFlagSlots ctors) (map (sum . map getSize . snd) ctors))
             , (j, fp, fIx) <- zip3 [0 :: Int ..] fps (scanl (+) cIx (map getSize fps)) ]

-- | Normal-parameter function names actually present in the compiled environment.  Mirrors
-- the registration in `reduceIREnv`: `_component_<name>` groups register under `<name>`,
-- every other group's normal function registers under `<groupName>_normal`.
availableNormalFns :: IREnv -> [String]
availableNormalFns (IREnv groups _ _) =
  [ fromMaybe (groupName g ++ "_normal") (componentNormalName (groupName g))
  | g <- groups, isJust (normalFun g) ]

-- MAR semantics for EitherPlan writing are implemented in makeWriteLogitsPlan.

------------------------------------------------------------------------
-- A top-level function's own writeLogits function (auto-derive slice of PartitionPlan decoupling).
--
-- `makeWriteLogits`'s logic only needs a PartitionPlan for some RType plus that function's
-- `<fn>_prob`/`<fn>_normal` functions; it does not need a `neural :: Symbol -> target`
-- declaration -- that's merely a historical trigger.  This builds a writeLogits function for any
-- logit-representable top-level binding directly from its own output RType, querying that
-- function's own prob/normal functions, with no neural declaration involved.  `main` is just
-- the `fn == "main"` case.  See tasks encode-main-auto-derived / encode-per-function-endpoints
-- and design encode-partitionplan-decoupling.
--
-- This is purely additive: it returns Nothing (never an error) when
--   * the type is neither in the writeLogitsDecls registry nor auto-derivable -- i.e. it
--     involves Int, Symbol, or a recursive ADT (these need an explicit annotation that the
--     auto-derive-only slice does not supply), or
--   * a Continuous slot would reference a `main_normal` function that wasn't generated
--     because the output isn't Gaussian -- the same requiredNormalFns/availableNormalFns
--     check `validateWriteLogitsGaussian` applies to read-logits declarations, or
--   * a discrete/Either/ADT slot would reference an absent `main_prob` function.
makeTopLevelWriteLogitsFun :: [ADTDecl] -> CompilerConfig -> [(RType, MultiValue)]
                      -> String       -- ^ host function name (e.g. "main", "isRed")
                      -> RType        -- ^ the binding's (return) RType
                      -> Maybe MultiValue -- ^ the binding's output support (its @DiscreteValues@ tag)
                      -> [String]     -- ^ outer parameter names of the host function
                      -> Bool         -- ^ whether the host's prob function was generated
                      -> [IRFunGroup] -- ^ groups carrying the host's normal functions (base + tuple components)
                      -> [String]     -- ^ normal functions (by 'availableNormalFns' name) that are not the output's own Gaussian (a log-normal's underlying Normal)
                      -> Maybe IRFunDecl
makeTopLevelWriteLogitsFun adtDecls conf registry fnName rty support paramNames probAvailable normalGroups nonGaussian
  = case topLevelWriteLogitsPlan adtDecls registry rty support of
      Nothing -> Nothing
      Just plan
        | normalsOk plan && probOk plan ->
            Just (makeWriteLogits adtDecls conf plan probFnName normalFnName paramNames, doc plan)
        | otherwise -> Nothing
  where
    probFnName   = fnName ++ "_prob"
    normalFnName = fnName ++ "_normal"
    available    = filter (`notElem` nonGaussian) (availableNormalFns (IREnv normalGroups [] []))
    normalsOk plan = all (`elem` available) (requiredNormalFns normalFnName plan)
    probOk plan    = not (planUsesProb plan) || probAvailable
    doc plan       = "WriteLogits function for " ++ fnName ++ "'s own output type; " ++ planLayoutString plan

-- | The 'PartitionPlan' a top-level function's own writeLogits is laid out by:
-- the registry's entry for its return type, else the auto-derived one. Nothing
-- when the type is in neither (Int, Symbol, a recursive ADT). Whether the
-- writeLogits is then actually built also depends on which prob/normal
-- functions the compile generated ('makeTopLevelWriteLogitsFun').
--
-- The registry is keyed by type, but a function's output need not lie in its
-- type's registered domain: @readD a + readD b@ over digits @0..6@ ranges over
-- @0..12@. So each discrete leaf is then fitted to the function's own output
-- support, its 'SPLL.Analysis' @DiscreteValues@ tag @support@
-- ('fitPlanToSupport'; task writelogits-int-output-truncated-to-registry-domain).
topLevelWriteLogitsPlan :: [ADTDecl] -> [(RType, MultiValue)] -> RType -> Maybe MultiValue -> Maybe PartitionPlan
topLevelWriteLogitsPlan adtDecls registry rty support = case tag of
  Just _  -> Just (fitted (makePartitionPlan adtDecls rty tag))   -- explicit registry entry
  Nothing -> case autoDeriveMultiValue adtDecls rty of
               Right _ -> Just (fitted (makePartitionPlan adtDecls rty tag))
               Left _  -> Nothing
  where
    tag = resolvePartitionAnnotation registry rty Nothing
    fitted = fst . fitPlanToSupport support

-- | Fit a writeLogits plan's discrete leaves to the host function's own output
-- support (its @DiscreteValues@ tag, the matching sub-tag at each plan
-- position). A leaf whose support lies inside the registered domain keeps the
-- registered layout, so a function that returns a network read writes exactly
-- the layout that network's reader expects. A leaf whose support reaches outside
-- it is laid out over the support instead: the registered layout would drop the
-- mass of every value it does not list, and the vector would no longer sum to
-- one. Per function, so one program can read digits over @0..6@ and write their
-- sum over @0..12@.
--
-- The second component lists the discrete leaves (by type) whose support is not
-- statically known and whose registered domain is not the type's whole domain:
-- for those the registered layout is kept, but nothing shows the output lies in
-- it ('SPLL.CompileWarnings.WriteLogitsSupportUnverified').
fitPlanToSupport :: Maybe MultiValue -> PartitionPlan -> (PartitionPlan, [RType])
fitPlanToSupport support plan = case plan of
  Discretes ty (MultiDiscretes ds) -> case support of
    Just mv | not (multiValueContainsContinuous mv), multiValueIsFinite mv ->
      let vs = multiValueToValueList mv
      in if allValuesIn vs ds then (plan, []) else (Discretes ty (MultiDiscretes vs), [])
    _ | closedDomainCovered ty ds -> (plan, [])
      | otherwise                 -> (plan, [ty])
  TuplePlan a b -> case support of
    Just (MultiTuple sa sb) -> both TuplePlan (fitPlanToSupport (Just sa) a) (fitPlanToSupport (Just sb) b)
    _                       -> both TuplePlan (fitPlanToSupport Nothing a) (fitPlanToSupport Nothing b)
  EitherPlan a b -> case support of
    Just (MultiEither sa sb) -> both EitherPlan (fitPlanToSupport (Just sa) a) (fitPlanToSupport (Just sb) b)
    _                        -> both EitherPlan (fitPlanToSupport Nothing a) (fitPlanToSupport Nothing b)
  ADTPlan name ctors ->
    let ctorSupport cn = case support of
          Just (MultiADT cs) -> Just (lookup cn cs)
          _                  -> Nothing
        fitCtor (cn, fps) = case ctorSupport cn of
          -- The support omits this constructor: it is never produced, so its
          -- fields have nothing to fit and nothing to verify.
          Just Nothing -> ((cn, fps), [])
          Just (Just fss) | length fss == length fps ->
            let rs = zipWith (fitPlanToSupport . Just) fss fps in ((cn, map fst rs), concatMap snd rs)
          _ -> let rs = map (fitPlanToSupport Nothing) fps in ((cn, map fst rs), concatMap snd rs)
        rs' = map fitCtor ctors
    in (ADTPlan name (map fst rs'), concatMap snd rs')
  Continuous -> (plan, [])
  TensorPlan _ _ -> (plan, [])
  Discretes _ _ -> (plan, [])
  where
    both k (p1, u1) (p2, u2) = (k p1 p2, u1 ++ u2)

-- | Whether a registered discrete domain already lists every value of its type,
-- so no output support can reach outside it: a 'TBool' (or a tuple of them)
-- with every combination listed. 'TInt' and lists have no finite whole domain.
closedDomainCovered :: RType -> [Value] -> Bool
closedDomainCovered ty ds = maybe False (all (`elem` ds)) (closedDomain ty)
  where
    closedDomain TBool         = Just [VBool True, VBool False]
    closedDomain (Tuple t1 t2) = (\xs ys -> [VTuple x y | x <- xs, y <- ys]) <$> closedDomain t1 <*> closedDomain t2
    closedDomain _             = Nothing

-- | Whether a writeLogits plan references the program's prob function: true for any discrete /
-- Either / ADT slot, false for a pure-Continuous plan (which queries only the normal
-- function).
planUsesProb :: PartitionPlan -> Bool
planUsesProb Continuous       = False
planUsesProb (TensorPlan _ _) = False
planUsesProb (TuplePlan a b)  = planUsesProb a || planUsesProb b
planUsesProb (Discretes _ _)  = True
planUsesProb (EitherPlan _ _) = True
planUsesProb (ADTPlan _ _)    = True

-- | The plan engine's applicability to a binding's argument (design
-- plan-guided-lazy-enumeration; law-carrying-modality M5): a neural read whose
-- declaration yields a 'PartitionPlan' -- from its @of@ annotation, else
-- auto-derived from its type, so no annotation is required. Answers the
-- network's name, the plan, and the symbol argument. Read alike by the
-- modality engine (the plan certificate of a binding) and by IRCompiler's
-- dispatch. The plan traversal's per-node support is fused with its IR
-- construction, so this is the engine's necessary condition only.
planReadOf :: Program -> Expr -> Maybe (String, PartitionPlan, Expr)
planReadOf prog v
  | Expr _ (ReadNN nnName symArg) <- v
  , Just (_, declTy, declTag) <- find (\(n, _, _) -> n == nnName) (neurals prog)
  , Just targetTy <- neuralValueType declTy
  , let resolved = resolvePartitionAnnotation (writeLogitsDecls prog) targetTy declTag
  , isJust resolved || isRight (autoDeriveMultiValue (adts prog) targetTy)
  = Just (nnName, makePartitionPlan (adts prog) targetTy resolved, symArg)
  | otherwise = Nothing

-- | A plan read seen through a chain of field accessors (@fst@, @snd@, an
-- ADT field accessor): @draw a = ob1 (readScene sym) in ...@ binds a slice of
-- the read rather than the whole of it (task
-- scene-rebuild-with-float-leaf-loses-probability). Answers 'planReadOf' of
-- the read at the bottom of the chain, and the read node itself, whose chain
-- name the plan traversal binds so the chain evaluates to the slice. The
-- empty chain is 'planReadOf' itself.
planProjectedReadOf :: Program -> Expr -> Maybe (String, PartitionPlan, Expr, Expr)
planProjectedReadOf prog v = case v of
  Expr _ (InjF (Named nm) [e]) | isAccessor nm -> planProjectedReadOf prog e
  _ -> (\(n, plan, sym) -> (n, plan, sym, v)) <$> planReadOf prog v
  where
    isAccessor nm = nm `elem` ["fst", "snd"]
      || any (\(_, fields) -> nm `elem` map fst fields) (concatMap constructors (adts prog))

-- | The partition plan of a neural declaration (the flat logit-vector layout
-- of its target type), a network input's flat packing, and the checks that
-- read plans without generating code: the part of "SPLL.AutoNeural" that the
-- interpreter's neural oracle ("MockNN") and the @run*C@ entry points
-- ("SPLL.RunCompiled") need.
--
-- Kept apart from the reader/writeLogits generator so that it does not import
-- the compiler's semiring machinery: the test suite's interpreter fingerprint
-- (@test/ImpactManifest.hs@) hashes this module's import closure, and every
-- module in it reruns every interpreter-run corpus check when edited.
-- "SPLL.AutoNeural" re-exports everything here.
module SPLL.PartitionPlan
  ( PartitionPlan (..)
  , getSize
  , adtFlagSlots
  , makePartitionPlan
  , resolvePartitionAnnotation
  , neuralIRSignature
  , InputSlot (..)
  , inputSlots
  , inputWidth
  , validateWriteLogitsGaussian
  , requiredNormalFns
  , availableNormalFns
  , continuousSlots
  , continuousSlotPaths
  , lookupADTDecl
  , discretesTagError
  ) where

import SPLL.Lang.Types
import SPLL.Lang.Lang
import SPLL.Typing.RType
import SPLL.IR.Type (IRType(..))
import SPLL.IRTypeBridge (irTypeOfRType)
import SPLL.IntermediateRepresentation
import SPLL.ReservedNames (componentNormalName)

import Control.Applicative ((<|>))
import Data.List (find, intercalate)
import Data.Maybe (fromMaybe, isJust)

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


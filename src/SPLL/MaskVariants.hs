-- | Per-mask inference variants and the runtime mask dispatcher (task
-- @per-mask-variants-by-pruning@, task 3 of design
-- @witnessed-per-query-capability@).
--
-- "SPLL.ObservationMask" says which slots of a function's observation a query
-- can mask, and how to turn a mask into an ordinary program (pruning). This
-- module is the IR half: given what "SPLL.Prelude" compiled from the pruned
-- programs, it builds the variant groups @f__m\<bits\>@ and turns the base
-- function's own probability and integrate bodies into a /dispatcher/ that
-- reads the query's mask with @isAny@ tests and hands the query to the
-- matching variant.
--
-- Everything here is pure IR construction. Compiling the variants is
-- 'SPLL.Prelude.compileRTyped''s job, because only the module that drives the
-- pipeline can run it again on a pruned program.
module SPLL.MaskVariants
  ( MaskVariant(..)
  , variantGroupName
  , maskBits
  , withDispatcher
  , factorGroupName
  , withFactoredDispatcher
  , maskedAtIR
  , overBudgetNote
  ) where

import SPLL.IntermediateRepresentation
import SPLL.Lang.Types (GenericValue(..), GenericList(..))
import SPLL.IR.Type (IRADTDecl(..))
import SPLL.ObservationMask (Accessor(..), Slot, Mask, prettyMask)
import SPLL.IR.PResult (ResultLayout(..), zeroImpossibleDim)
import SPLL.Semiring (Semiring, prodP, packResult, unpackResult)

import Data.List (intercalate)
import Data.Maybe (isJust, catMaybes)
import qualified Data.Set as Set
import qualified Data.Map.Strict as Map

-- | One non-empty mask of a function, and what its masked program offers per
-- mode.
--
-- Each mode is @Nothing@ when the lattice does not admit the masked program
-- for it (or the mode is suppressed), and otherwise @Just@ the compiled body
-- or, on 'Left', why compiling it failed. The two layers are deliberately of
-- different cost: whether a mode is admitted is a modality verdict, read
-- without compiling any IR, while the body is the whole IR compile of the
-- masked program, and stays an unevaluated thunk until something reads it. So
-- the dispatcher can be built, and a query that never masks anything can be
-- answered, without paying for the variants — which matters, because a masked
-- program can cost far more than its unmasked one (a latent that the full
-- observation recovers is enumerated once a slot no longer pins it).
data MaskVariant = MaskVariant
  { mvMask  :: Mask
  , mvProb  :: Maybe (Either String IRFunDecl)
  , mvInteg :: Maybe (Either String IRFunDecl)
  }

-- | The mask's bits over the enumerated slots, in tree order: @1@ for a masked
-- slot, @0@ for a concrete one. W's @(ANY, _)@ is @"10"@.
maskBits :: [Slot] -> Mask -> String
maskBits slots m = [ if s `Set.member` m then '1' else '0' | s <- slots ]

-- | @f__m\<bits\>@: the group a mask's variant is emitted as.
--
-- A user may name a function @f__m10@ beside an @f@ with two enumerated slots;
-- 'SPLL.Prelude' checks for that collision and compiles no variants for @f@
-- rather than emit two groups of one name. Monomorphization's
-- @__int@/@__float@ clones use the same separator and never end in @m@
-- followed by bits.
variantGroupName :: String -> [Slot] -> Mask -> String
variantGroupName f slots m = f ++ "__m" ++ maskBits slots m

-- | A base group with its probability and integrate functions turned into
-- dispatchers, followed by its variant groups.
--
-- The dispatcher sits where the design puts it: under the parameter lambdas
-- and the query-type guard, so a wrong-typed query is still refused before any
-- accessor runs, and /around/ the unchanged all-concrete body, which keeps its
-- own root @isAny sample@ unit factor. Its shape, for enumerated slots
-- @s_1 .. s_k@:
--
-- > if (not (isAny sample)) && (<s_1 is ANY> || ... || <s_k is ANY>)
-- >   then <decision tree over the same tests>
-- >   else <the all-concrete body, byte-identical to before>
--
-- The all-concrete body appears exactly once. A root @ANY@ falls through to it
-- (its own root unit factor answers), and so does a query whose enumerated
-- slots are all concrete. Each leaf of the decision tree calls the mask's
-- variant with the dispatcher's own arguments, or, for a mask the lattice does
-- not admit, is an 'IRError' naming the function, the mask, and the masks it
-- does answer.
--
-- A variant group carries only the modes its base group has: the dispatcher
-- replaces a base body, and with no base body there is nothing to dispatch
-- from. Generate stays the base function's (a mask is a property of a query,
-- not of a sample), as do the normal shortcut and writeLogits.
withDispatcher :: [IRADTDecl] -> [Slot] -> [MaskVariant] -> IRFunGroup -> [IRFunGroup]
withDispatcher decls slots variants g =
  g { probFun  = fmap (dispatch "prob" "probability" mvProb) (probFun g)
    , integFun = fmap (dispatch "integ" "integrate" mvInteg) (integFun g)
    , groupDoc = groupDoc g ++ dispatchNote
    }
  : variantGroups
  where
    fname = groupName g
    vname = variantGroupName fname slots

    variantGroups =
      [ IRFunGroup { groupName = vname (mvMask v)
                   , genFun = Nothing
                   , probFun = realise "probability" (mvMask v) (probFun g) (mvProb v)
                   , integFun = realise "integrate" (mvMask v) (integFun g) (mvInteg v)
                   , writeLogitsFun = Nothing
                   , normalFun = Nothing
                   , groupDoc = "Per-mask inference variant of " ++ fname ++ " at query mask "
                                ++ prettyMask slots (mvMask v) ++ " (" ++ show (length slots)
                                ++ " correlated slots): compiled from the program with those slots unobserved"
                   , refusedVariants = []
                   , sampleDomain = Nothing
                   , maskVariantOf = Just fname }
      | v <- variants
      , isJust (realise "" (mvMask v) (probFun g) (mvProb v)) || isJust (realise "" (mvMask v) (integFun g) (mvInteg v)) ]

    -- A base mode and an admitted variant mode give a variant body: the
    -- compiled one, or -- if compiling the masked program failed -- a refusal
    -- with the base body's parameter spine, so the dispatcher's call still has
    -- a function of the right arity to call.
    realise modeWord m base vmode = case (base, vmode) of
      (Just (baseBody, _), Just compiled) -> Just $ case compiled of
        Right (d, doc) -> (assumeObserved decls (observedPaths m) d, doc)
        Left why  -> ( spineOf baseBody (IRError (refusal modeWord m ("NeST refused to compile it: " ++ why)))
                     , "Refused per-mask variant" )
      _ -> Nothing

    dispatchNote =
      "\nPer-mask dispatcher over " ++ show (length slots) ++ " correlated slots; variants: "
      ++ intercalate ", " (map groupName variantGroups)

    dispatch :: String -> String -> (MaskVariant -> Maybe (Either String IRFunDecl)) -> IRFunDecl -> IRFunDecl
    dispatch suffix modeWord field (body, doc) = (underLambdas [] body, doc)
      where
        underLambdas ps (IRLambda n b) = IRLambda n (underLambdas (ps ++ [n]) b)
        underLambdas ps (IRIf c@(IRConformsTo _ _) b err) = IRIf c (wrap ps b) err
        underLambdas ps b = wrap ps b

        wrap [] inner = inner   -- no query parameter: nothing to dispatch on
        wrap ps@(q : _) inner =
          let sample = IRVar q
              flags = [ maskedAtIR decls sample s | s <- slots ]
              anyMasked = IRIf (IRUnaryOp OpIsAny sample) falseIR (orAll flags)
          in IRIf anyMasked (decide ps flags []) inner

        -- Branch on each slot's mask flag in tree order; a leaf is a full mask.
        -- The flags are written out at each use rather than let-bound: they are
        -- a handful of isAny and tag tests, the optimizer's CSE shares them
        -- anyway, and an inline isAny test is what the batched backend and the
        -- select pass recognise as a structural (bucket-uniform) condition, so
        -- the dispatch stays a real branch there instead of a select that
        -- evaluates every variant eagerly.
        decide ps (f : fs) acc = IRIf f (decide ps fs (acc ++ [True])) (decide ps fs (acc ++ [False]))
        decide ps [] acc = leaf ps (Set.fromList [ s | (s, True) <- zip slots acc ])

        leaf ps m
          | Set.null m = IRError ("internal: the mask dispatcher of '" ++ fname
                                  ++ "' reached the all-concrete leaf, which it never selects")
          | any (\v -> mvMask v == m && isJust (field v)) variants =
              foldl IRApply (IRVar (vname m ++ "_" ++ suffix)) (map IRVar ps)
          | otherwise = IRError (refusal modeWord m
              ("the masked program is intractable for this mode (typically, a latent the "
               ++ "remaining slots share could only be integrated out by a convolution)"))

    -- The masks the lattice admits for a mode, all-concrete first.
    viable modeWord = prettyMask slots Set.empty
      : [ prettyMask slots (mvMask v) | v <- variants, isJust (modeOf modeWord v) ]
    modeOf modeWord = if modeWord == "integrate" then mvInteg else mvProb

    refusal modeWord m reason =
      "cannot compute marginal of '" ++ fname ++ "' at query mask " ++ prettyMask slots m
      ++ ": there is no " ++ modeWord ++ " function for the observation with "
      ++ maskedNames m ++ " unobserved; " ++ reason ++ ". The masks over its "
      ++ show (length slots) ++ " correlated slots that '" ++ fname ++ "' answers are: "
      ++ intercalate ", " (viable modeWord) ++ "."

    maskedNames m = case [ show i | (i, s) <- zip [1 :: Int ..] slots, s `Set.member` m ] of
      [one] -> "slot " ++ one
      many  -> "slots " ++ intercalate ", " many

    spineOf (IRLambda n b) e = IRLambda n (spineOf b e)
    spineOf _ e = e

    -- What the dispatcher has established when it calls mask m's variant: the
    -- root is not ANY, and neither is any node on the path to a slot m leaves
    -- concrete (that slot's flag tested each of them, outer node first).
    observedPaths m = Set.fromList ([] : [ take n s | s <- slots, not (s `Set.member` m)
                                                     , n <- [1 .. length s] ])

    falseIR = IRConst (VBool False)
    trueIR = IRConst (VBool True)
    orAll [] = falseIR
    orAll [e] = e
    orAll (e : es) = IRIf e trueIR (orAll es)

-- | @f__c\<i\>m\<bits\>@: the group of correlation class @i@'s factor at a
-- mask over that class's slots (bits over the class's slots, in tree order).
-- Classes are numbered from 1 in the order of their first slot.
factorGroupName :: String -> Int -> [Slot] -> Mask -> String
factorGroupName f i classSlots m = f ++ "__c" ++ show i ++ "m" ++ maskBits classSlots m

-- | 'withDispatcher' for a function whose enumerated slots fall into several
-- correlation classes (task @any-slots-keep-fields-shared-in-answer-group@,
-- the per-class variant of @mask-variants-per-class-factoring@).
--
-- Two classes share no latent, so their observations are independent and the
-- density of a masked query is the product, over the classes, of each class's
-- density at its part of the mask. Each class @C@ therefore gets one /factor/
-- per mask over its own slots, the empty mask included: the program with
-- every enumerated slot outside @C@ pruned, plus that mask. The first class's
-- factors also observe the self-contained slots (every later class prunes
-- them), so each slot is observed by exactly one factor. That is
-- @Σ 2^|C|@ variants where the joint scheme compiles @2^k - 1@.
--
-- The dispatcher has the joint one's frame (parameter lambdas, query-type
-- guard, the all-concrete body for a root @ANY@ or a query with nothing
-- masked). When some enumerated slot is masked, it binds each class's factor,
-- chosen by a decision tree over that class's flags, and returns their
-- product ('prodP': probabilities multiply, dims and branch counts add, the
-- product is impossible when a factor is). A mask the lattice declines for a
-- class is a runtime refusal naming the class and the masks it answers.
--
-- Each entry of @classes@ holds a class's slots (tree order), the slots its
-- factors prune besides their mask, and one 'MaskVariant' per mask over the
-- class, the empty mask included.
--
-- A factor is called with the query whose pruned slots are set to @ANY@
-- ('maskPathsIR'), not the query itself: a factor is the program pruned at
-- those slots, i.e. a joint variant of that mask, and a variant is only ever
-- handed a query that is @ANY@ where it was pruned. Dense enumeration ignores
-- the query at a hole either way, but budget 0's plan engine compared the
-- other classes' concrete answers against the holes and answered impossible.
withFactoredDispatcher :: Semiring -> [IRADTDecl] -> [Slot] -> [([Slot], [Slot], [MaskVariant])]
                       -> IRFunGroup -> [IRFunGroup]
withFactoredDispatcher sr decls slots classes g =
  g { probFun  = fmap (dispatch "prob" "probability" mvProb) (probFun g)
    , integFun = fmap (dispatch "integ" "integrate" mvInteg) (integFun g)
    , groupDoc = groupDoc g ++ dispatchNote
    }
  : variantGroups
  where
    fname = groupName g
    numbered = [ (i, (cs, vs)) | (i, (cs, _, vs)) <- zip [1 :: Int ..] classes ]
    prunedOf i = maybe [] (\(_, ps, _) -> ps) (lookup i (zip [1 :: Int ..] classes))

    variantGroups =
      [ IRFunGroup { groupName = factorGroupName fname i cs (mvMask v)
                   , genFun = Nothing
                   , probFun = realise i cs "probability" (mvMask v) (probFun g) (mvProb v)
                   , integFun = realise i cs "integrate" (mvMask v) (integFun g) (mvInteg v)
                   , writeLogitsFun = Nothing
                   , normalFun = Nothing
                   , groupDoc = "Per-class factor of " ++ fname ++ ": correlation class " ++ show i
                                ++ " (slots " ++ slotNumbers cs ++ ") at mask " ++ prettyMask cs (mvMask v)
                                ++ ", compiled from the program with every other enumerated slot"
                                ++ (if i == 1 then "" else " and every self-contained slot")
                                ++ " unobserved, and the masked ones too"
                   , refusedVariants = []
                   , sampleDomain = Nothing
                   , maskVariantOf = Just fname }
      | (i, (cs, vs)) <- numbered
      , v <- vs
      , isJust (realise i cs "" (mvMask v) (probFun g) (mvProb v))
        || isJust (realise i cs "" (mvMask v) (integFun g) (mvInteg v)) ]

    realise i cs modeWord m base vmode = case (base, vmode) of
      (Just (baseBody, _), Just compiled) -> Just $ case compiled of
        Right (d, doc) -> (assumeObserved decls (observedPaths cs m) d, doc)
        Left why  -> ( spineOf baseBody (IRError (refusal i cs modeWord m ("NeST refused to compile it: " ++ why)))
                     , "Refused per-class factor" )
      _ -> Nothing

    dispatchNote =
      "\nPer-class mask dispatcher over " ++ show (length slots) ++ " enumerated slots in "
      ++ show (length classes) ++ " correlation classes; factors: "
      ++ intercalate ", " (map groupName variantGroups)

    dispatch :: String -> String -> (MaskVariant -> Maybe (Either String IRFunDecl)) -> IRFunDecl -> IRFunDecl
    dispatch suffix modeWord field (body, doc) = (underLambdas [] body, doc)
      where
        underLambdas ps (IRLambda n b) = IRLambda n (underLambdas (ps ++ [n]) b)
        underLambdas ps (IRIf c@(IRConformsTo _ _) b err) = IRIf c (wrap ps b) err
        underLambdas ps b = wrap ps b

        wrap [] inner = inner
        wrap ps@(q : _) inner =
          let sample = IRVar q
              flag s = maskedAtIR decls sample s
              anyMasked = IRIf (IRUnaryOp OpIsAny sample) falseIR (orAll (map flag slots))
              factorVar i = "l_mask_factor_" ++ show i
              -- Each class's tree runs under a binder holding the query
              -- with the other classes' slots masked. A redex rather than a
              -- let: the branch-count strip reads a let-bound application
              -- as a callee's result and would collapse a tuple query.
              factorOf i cs =
                let sv = "l_mask_sample_" ++ show i
                in IRApply (IRLambda sv (decide (sv : drop 1 ps) i cs (map flag cs) []))
                           (maskPathsIR decls (prunedOf i) sample)
              bound = [ (factorVar i, factorOf i cs) | (i, (cs, _)) <- numbered ]
              product' = zeroImpossibleDim WithBranchCount False "l_mask_product"
                           (packResult (foldl1 (prodP sr) [ unpackResult v | (v, _) <- bound ]))
          in IRIf anyMasked (foldr (\(v, e) acc -> IRLetIn v e acc) product' bound) inner

        decide ps i cs (f : fs) acc = IRIf f (decide ps i cs fs (acc ++ [True])) (decide ps i cs fs (acc ++ [False]))
        decide ps i cs [] acc = leaf ps i cs (Set.fromList [ s | (s, True) <- zip cs acc ])

        leaf ps i cs m
          | any (\v -> mvMask v == m && isJust (field v)) (variantsOf i) =
              foldl IRApply (IRVar (factorGroupName fname i cs m ++ "_" ++ suffix)) (map IRVar ps)
          | otherwise = IRError (refusal i cs modeWord m
              ("the masked program is intractable for this mode (typically, a latent the "
               ++ "remaining slots share could only be integrated out by a convolution)"))

    variantsOf i = maybe [] snd (lookup i numbered)
    modeOf modeWord = if modeWord == "integrate" then mvInteg else mvProb

    refusal i cs modeWord m reason =
      "cannot compute marginal of '" ++ fname ++ "' with " ++ maskedNames m
      ++ " unobserved: there is no " ++ modeWord ++ " function for its correlation class "
      ++ show i ++ " (slots " ++ slotNumbers cs ++ ") at mask " ++ prettyMask cs m ++ "; " ++ reason
      ++ ". The masks over that class that '" ++ fname ++ "' answers are: "
      ++ intercalate ", " [ prettyMask cs (mvMask v) | v <- variantsOf i, isJust (modeOf modeWord v) ]
      ++ "."

    slotNumbers cs = intercalate ", " [ show n | (n, s) <- zip [1 :: Int ..] slots, s `elem` cs ]
    maskedNames m = case [ show n | (n, s) <- zip [1 :: Int ..] slots, s `Set.member` m ] of
      []    -> "no slot of that class"
      [one] -> "slot " ++ one
      many  -> "slots " ++ intercalate ", " many

    spineOf (IRLambda n b) e = IRLambda n (spineOf b e)
    spineOf _ e = e

    -- A factor is called once every enumerated flag tested false outside the
    -- query's mask, so the root and every node on the path to one of its
    -- class's slots it observes are known not to be ANY.
    observedPaths cs m = Set.fromList ([] : [ take n s | s <- cs, not (s `Set.member` m)
                                                       , n <- [1 .. length s] ])

    falseIR = IRConst (VBool False)
    trueIR = IRConst (VBool True)
    orAll [] = falseIR
    orAll [e] = e
    orAll (e : es) = IRIf e trueIR (orAll es)

-- | Is the query value's slot at this accessor path @ANY@ — either itself, or
-- because a node above it is?
--
-- Tested outer node first, so no accessor is ever applied to a @VAny@. A
-- constructor whose tag the query value does not carry (@Right v@ against a
-- @left (..)@ tree, @[]@ against a cons) answers 'False': the slot is not
-- masked, and if no other slot is either, the all-concrete body gets the query
-- and answers its impossibility as it always has. If another slot /is/ masked,
-- the variant gets it, and the variant is an ordinary compiled program that
-- answers a tag mismatch the same way.
maskedAtIR :: [IRADTDecl] -> IRExpr -> Slot -> IRExpr
maskedAtIR _ v [] = IRUnaryOp OpIsAny v
maskedAtIR decls v (Accessor c i : rest) =
  IRIf (IRUnaryOp OpIsAny v)
       (IRConst (VBool True))
       (guarded (maskedAtIR decls (projectIR decls c i v) rest))
  where
    guarded k = case tagTestIR c v of
      Nothing -> k
      Just t  -> IRIf t k (IRConst (VBool False))

-- | The test that a (non-@ANY@) value was built by this constructor, if one is
-- needed: a pair always is one.
tagTestIR :: String -> IRExpr -> Maybe IRExpr
tagTestIR ctor x = case ctor of
  "TCons" -> Nothing
  "Cons"  -> Just (IRUnaryOp OpNot (IROp OpEq x (IRConst (VList EmptyList))))
  "left"  -> Just (IRDestruct AcIsLeft x)
  "right" -> Just (IRDestruct AcIsRight x)
  _       -> Just (IRApply (IRVar ("is" ++ ctor)) x)

-- | The query value with the slots at these accessor paths replaced by @ANY@.
--
-- Rebuilt constructor by constructor along the paths, reading every other
-- field back off the value. A node that is @ANY@ already, or built by a
-- constructor no path goes through (@[]@ against a cons path, @Right@
-- against a @left@ one), is returned as it is: there is no slot there to mask.
maskPathsIR :: [IRADTDecl] -> [Slot] -> IRExpr -> IRExpr
maskPathsIR decls paths v
  | null paths = v
  | [] `elem` paths = IRConst VAny
  | otherwise = IRIf (IRUnaryOp OpIsAny v) v (foldr alt v ctors)
  where
    ctors = foldr (\c acc -> if c `elem` acc then acc else c : acc) [] [ c | (Accessor c _ : _) <- paths ]
    alt c orElse = case tagTestIR c v of
      Nothing -> rebuild c
      Just t  -> IRIf t (rebuild c) orElse
    rebuild c =
      let field i = maskPathsIR decls [ rest | (Accessor c' i' : rest) <- paths, c' == c, i' == i ]
                                (projectIR decls c i v)
      in case c of
        "TCons" -> IRConstruct TgTuple [field 0, field 1]
        "Cons"  -> IRConstruct TgCons [field 0, field 1]
        "left"  -> IRConstruct TgLeft [field 0]
        "right" -> IRConstruct TgRight [field 0]
        _       -> foldl IRApply (IRVar c) (map field [0 .. arity c - 1])
    arity c = case [ length fs | d <- decls, (cName, fs) <- irConstructors d, cName == c ] of
      (n : _) -> n
      [] -> error ("maskPathsIR: unknown constructor " ++ c
                   ++ " (invariant: slots come from this program's own observation tree)")

-- | Fold the @isAny@ tests a variant body makes on query nodes the dispatcher
-- has already shown are not @ANY@ (task
-- @short-gaussian-trajectory-module-larger-than-long@).
--
-- A variant is compiled from an ordinary (pruned) program, so it guards every
-- slot it still observes against a wildcard, and each guard's @ANY@ arm is
-- another copy of the inference for that slot unobserved. The dispatcher only
-- calls the variant once those tests came out false, so the arms are dead: on a
-- 4-step Gaussian trajectory the -O2 module was 293 KB, against 53 KB for the
-- 5-step one, which is over budget and has no variants; with the fold it is
-- 123 KB.
--
-- @known@ holds accessor paths from the query parameter (the body's first
-- lambda). A test folds when its operand denotes one of them: read directly
-- (@fst (snd sample)@), through a @let@ or a beta-redex that binds such a path
-- (how the compiler names a slot's value), or projected back out of a tuple
-- built from such paths. A binder that shadows the query parameter stops the
-- rewrite below it.
assumeObserved :: [IRADTDecl] -> Set.Set Slot -> IRExpr -> IRExpr
assumeObserved decls known body = case body of
  IRLambda q b -> IRLambda q (go q Map.empty b)
  _ -> body
  where
    knownPaths q = [ foldl (\x (Accessor c i) -> projectIR decls c i x) (IRVar q) p
                   | p <- Set.toList known ]

    go q env x = case x of
      IRUnaryOp OpIsAny e
        | Just (SymPath pe) <- symOf q env e, pe `elem` knownPaths q -> IRConst (VBool False)
      IRLetIn n v b
        | n == q -> IRLetIn n (go q env v) b
        | otherwise -> IRLetIn n (go q env v) (go q (bindSym q env n v) b)
      IRApply (IRLambda n b) a
        | n == q -> IRApply (IRLambda n b) (go q env a)
        | otherwise -> IRApply (IRLambda n (go q (bindSym q env n a) b)) (go q env a)
      IRLambda n b
        | n == q -> x
        | otherwise -> IRLambda n (go q (Map.delete n env) b)
      _ -> irDescend (go q env) x

    bindSym q env n v = maybe (Map.delete n env) (\sv -> Map.insert n sv env) (symOf q env v)

    -- What an expression denotes, as far as query paths go.
    symOf q env e = case e of
      IRVar v | v == q -> Just (SymPath e)
              | otherwise -> Map.lookup v env
      IRConstruct t es -> Just (SymCon t (map (symOf q env) es))
      IRDestruct a x -> symOf q env x >>= \sx -> case (sx, a) of
        (SymPath p, _) | a `elem` [AcFst, AcSnd, AcHead, AcTail, AcFromLeft, AcFromRight]
                         -> Just (SymPath (IRDestruct a p))
        (SymCon TgTuple [l, _], AcFst) -> l
        (SymCon TgTuple [_, r], AcSnd) -> r
        (SymCon TgCons [h, _], AcHead) -> h
        (SymCon TgCons [_, t], AcTail) -> t
        (SymCon TgLeft [v], AcFromLeft) -> v
        (SymCon TgRight [v], AcFromRight) -> v
        _ -> Nothing
      IRApply (IRLambda n b) a | n /= q -> symOf q (bindSym q env n a) b
      IRLetIn n v b | n /= q -> symOf q (bindSym q env n v) b
      IRApply f@(IRVar fld) x | fld `Set.member` fieldNames -> symOf q env x >>= \sx -> case sx of
        SymPath p -> Just (SymPath (IRApply f p))
        _ -> Nothing
      _ -> Nothing
    fieldNames = Set.fromList [ fst f | d <- decls, (_, fs) <- irConstructors d, f <- fs ]

-- | A value 'assumeObserved' can follow: a path from the query parameter, or a
-- structure built from such values ('Nothing' for a part it cannot follow).
data Sym = SymPath IRExpr | SymCon ConTag [Maybe Sym]

-- | The IR that reads field @idx@ of a value built by constructor @ctor@.
projectIR :: [IRADTDecl] -> String -> Int -> IRExpr -> IRExpr
projectIR decls ctor idx x = case (ctor, idx) of
    ("TCons", 0) -> IRDestruct AcFst x
    ("TCons", _) -> IRDestruct AcSnd x
    ("Cons", 0)  -> IRDestruct AcHead x
    ("Cons", _)  -> IRDestruct AcTail x
    ("left", _)  -> IRDestruct AcFromLeft x
    ("right", _) -> IRDestruct AcFromRight x
    _            -> IRApply (IRVar adtField) x
  where
    adtField =
      case catMaybes [ if idx < length fields then Just (fst (fields !! idx)) else Nothing
                     | d <- decls, (cName, fields) <- irConstructors d, cName == ctor ] of
        (name : _) -> name
        [] -> error ("projectIR: constructor " ++ ctor ++ " has no field " ++ show idx
                       ++ " (invariant: slots come from this program's own observation tree)")

-- | The doc note and warning text for a function over the slot budget.
overBudgetNote :: String -> Int -> Int -> String
overBudgetNote fname k budget =
  "'" ++ fname ++ "' has " ++ show k ++ " correlated observation slots, more than --marginalSlots "
  ++ show budget ++ " allows: no per-mask inference variants were compiled for it, so an ANY in "
  ++ "one of those slots is answered by the runtime marginal guard alone (which may refuse). "
  ++ "Raise --marginalSlots to " ++ show k ++ " to compile all " ++ show ((2 :: Int) ^ k) ++ " masks."

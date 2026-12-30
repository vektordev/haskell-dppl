module SPLL.IRCompiler (
  envToIRUnoptimized,
  generateBackedSites,
  requireNoGenerateBacked,
  stripBranchCount,
  toIRNormal,
  sharesEnumeratedLatent,
  latentDependencies,
  injFLatentVerdicts,
  materializationVerdicts,
  isCandidateBinaryEnumInjF,
  -- white-box: the plan factorization's independence guard (see its haddock)
  planFactorExternals,
  -- white-box: the dense-enumeration budget gate's count (see its haddock)
  enumeratedCount,
  -- the cdf() diagnostic for a Symbol-valued node (see 'compareValueExpr')
  symbolCdfMessage
)where
import SPLL.ReservedNames (queryParamName, accProbParamName, topKCutoffName, topKCutoffParamName, accProbInitName, componentNormalGroupPrefix, componentNormalName)
import SPLL.IntermediateRepresentation
import SPLL.CompilerConfig
import SPLL.Lang.Lang
import SPLL.Lang.Types
import SPLL.IROptimizer
import PrettyPrint (pPrintValue)
import SPLL.Analysis (latentDependencies, sharesEnumeratedLatent, isCandidateBinaryEnumInjF, injFLatentVerdicts, materializationVerdicts, materializationScopes, getValuesFromExpr, enumerableDomain)
import SPLL.Typing.PType
import SPLL.Typing.RType (RType(TADT))
import Data.Maybe
import Data.List (isPrefixOf, isSuffixOf, stripPrefix, nub, intercalate)
import SPLL.AutoNeural hiding (planReadOf, planProjectedReadOf)
import SPLL.Typing.ForwardChaining
import SPLL.Typing.Determinism (functionSummaries)
import SPLL.Typing.ModalityInfer (reinferCtx, LawTable)
import Control.Applicative ((<|>))
import qualified SPLL.Typing.ModalityInfer as ModalityInfer
import SPLL.Typing.AlgebraicDataTypes
import SPLL.IRTypeBridge (irConformanceType)
import SPLL.Semiring
import SPLL.IR.PResult (ResultLayout(..), stripBranchCount, zeroImpossibleDim)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.Graph (SCC(..), stronglyConnComp)
import SPLL.IRCompiler.Monad
import SPLL.IRCompiler.Materialize
import SPLL.IRCompiler.Gaussian
import SPLL.IRCompiler.Worlds
import SPLL.IRCompiler.Plan
import SPLL.IRCompiler.Enumerate
import SPLL.IRCompiler.Inference (knot)

-- The FCData certificate is built once in 'Prelude.compile' and threaded in,
-- rather than rebuilt here (modality-split-forwardchaining).
--
-- Wraps the actual compilation ('envToIRUnoptimized'') with the central
-- generate-backed-inference guard (task central-generate-backed-prob-body-guard):
-- every probability/integrate/normal/writeLogits body this stage produces is
-- required to be free of randomness before it can reach the optimizer or any
-- backend. This is the single point where 'genFun'/'probFun'/'integFun'/
-- 'normalFun'/'writeLogitsFun' are assembled, so the check sees every site
-- regardless of which combinator produced it and needs no per-site edits.
envToIRUnoptimized :: CompilerConfig -> FCData -> LawTable -> Program -> Either CompilerError IREnv
envToIRUnoptimized conf fcDat laws p = requireNoGenerateBacked conf (propagateRefusals (envToIRUnoptimized' conf fcDat laws p))

-- | Refuse every compiled variant that calls a refused one, to a fixed point
-- (task static-refusals-become-absent-variants). A refused variant is absent,
-- so a caller that still referenced it -- @main_prob@ calling @f_prob@ -- would
-- emit a call to a function that is never written. The caller is refused too,
-- naming the callee and the callee's own reason; the shape mirrors
-- 'requireNoGenerateBacked''s treatment of a @--noGenerate@-suppressed
-- generator, except that the unit refused is the one variant, not the compile.
--
-- Only /refused/ variants propagate. A variant absent because its pType is
-- intractable is never referenced by a compiled caller (the caller would be
-- intractable too), and a --noX flag's absences are the generate-backed
-- guard's business.
propagateRefusals :: IREnv -> IREnv
propagateRefusals (IREnv groups0 adts' consts) = IREnv (go groups0) adts' consts
  where
    go gs =
      let refused = Map.fromList [ (variantRefName g lbl, (lbl, groupName g, r))
                                 | g <- gs, (lbl, r) <- refusedVariants g ]
          gs' = map (dropDangling refused) gs
      in if sum (map (length . refusedVariants) gs') == sum (map (length . refusedVariants) gs)
           then gs else go gs'
    dropDangling refused g = foldl (dropOne refused) g variantLabels
    dropOne refused g lbl = case variantOf lbl g of
      Just (vBody, _)
        | (callee, (calleeLbl, calleeGroup, r)) : _ <-
            [ (n, hit) | n <- nub (irVarNames vBody), Just hit <- [Map.lookup n refused] ] ->
            let why = "this " ++ variantWord lbl ++ " function calls " ++ callee ++ ", the "
                      ++ variantWord calleeLbl ++ " function of '" ++ calleeGroup
                      ++ "', which NeST refused to compile:\n" ++ showRefusal r
            in (clearVariant lbl g) { refusedVariants = refusedVariants g ++ [(lbl, VariantRefusal why "")] }
      _ -> g
    variantLabels = ["gen", "prob", "integ", "normal", "writeLogits"]
    variantOf lbl g = case lbl of
      "gen" -> genFun g
      "prob" -> probFun g
      "integ" -> integFun g
      "normal" -> normalFun g
      _ -> writeLogitsFun g
    clearVariant lbl g = case lbl of
      "gen" -> g { genFun = Nothing }
      "prob" -> g { probFun = Nothing }
      "integ" -> g { integFun = Nothing }
      "normal" -> g { normalFun = Nothing }
      _ -> g { writeLogitsFun = Nothing }
    variantWord lbl = case lbl of
      "gen" -> "generate"
      "prob" -> "probability"
      "integ" -> "integrate"
      other -> other
    -- The name the IR references a group's variant by (cf. the backends'
    -- lookup tables and 'IRInterpreter.reduceIREnv').
    variantRefName g lbl = case lbl of
      "normal" -> fromMaybe (groupName g ++ "_normal") (componentNormalName (groupName g))
      "gen" -> groupName g ++ "_gen"
      "prob" -> groupName g ++ "_prob"
      "integ" -> groupName g ++ "_integ"
      _ -> groupName g ++ "_writeLogits"
    -- Accumulator-passing, for the reason 'firstAnyExceptIR' gives.
    irVarNames e0 = walk e0 []
      where
        walk e rest = case e of
          IRVar n -> n : rest
          _ -> foldr walk rest (getIRSubExprs e)

-- | Refuse at compile time rather than hand back an 'IREnv' containing a
-- generate-backed probability/integrate/normal/writeLogits body -- see
-- 'generateBackedSites' for what that means and why a syntactic test would be
-- wrong. This converts every present and future generate-backed inference
-- path (a compiled body that resamples instead of computing an exact
-- probability, so it returns a different number on every call with the same
-- query) from a silent wrong answer into a named refusal.
--
-- Task @nogenerate-dangling-cross-function-generate-call@: under
-- @--noGenerate@, every 'IRFunGroup''s 'genFun' is 'Nothing' regardless of
-- whether that function's own generate body would have been pure, so a
-- reference to another (or the same) function's now-absent @<name>_gen@ is
-- conservatively flagged the same as genuine randomness by
-- 'generateBackedSites' -- correctly refused, but with a message
-- ("draws randomness") that is misleading when the callee is actually
-- deterministic and the only real defect is that the user asked for it not
-- to be emitted. When every randomness source the refusal names is exactly
-- such a suppressed-by-the-flag reference, name the flag as the cause
-- instead of the generic message: the reviewed resolution is that
-- @--noGenerate@ promising "no generate code at all" and a query that
-- structurally depends on another function's generator are incompatible,
-- and NeST says so rather than emitting a call to a method it agreed not to
-- write.
--
-- The refusal is a 'Left' rather than an 'error': it is a verdict on the user's
-- program, and 'Prelude.compile' already reports program-level verdicts through
-- 'CompilerError'. Throwing made an established, correct refusal
-- indistinguishable from a compiler crash -- which is exactly what
-- 'prop_Fuzz_TypedCompileNeverCrashes' is there to tell apart
-- (task compiler-throws-instead-of-returning-left). Whether the guard should
-- fire at all on a given draw is a separate question, owned by
-- 'fuzz-structured-type-bugs'; this only changes how an already-decided refusal
-- travels.
requireNoGenerateBacked :: CompilerConfig -> IREnv -> Either CompilerError IREnv
requireNoGenerateBacked conf env@(IREnv groups _ _) = case generateBackedSites env of
  [] -> Right env
  bad
    | noGenerate conf, not (null suppressedFns) -> Left $ unlines $
      [ "envToIRUnoptimized: --noGenerate suppressed the generate function(s) of "
        ++ intercalate ", " (Set.toList suppressedFns) ++ ", but the following compiled"
      , "probability/integrate/normal/writeLogits body/bodies still need to call into"
      , "them (each with the call site name(s) it reaches):" ]
      ++ [ "  " ++ nm ++ ": " ++ intercalate ", " ws | (nm, ws) <- bad ]
      ++ [ "NeST will not silently emit a call to a generate function you asked it not"
         , "to compile, nor drop the call and emit code that fails at run time instead."
         , "--noGenerate and this query are incompatible: drop --noGenerate, or restructure"
         , "the program so this query does not depend on another function's generator."
         , "(task nogenerate-dangling-cross-function-generate-call)" ]
    | otherwise -> Left $ unlines $
      [ "envToIRUnoptimized: a compiled probability/integrate/normal/writeLogits body draws"
      , "randomness instead of computing an exact probability, so it would return a"
      , "different number on every call with the same query value. NeST does exact"
      , "inference, so this is refused at compile time rather than emitted. Offending"
      , "function(s), each with the randomness source(s) it reaches:" ]
      ++ [ "  " ++ nm ++ ": " ++ intercalate ", " ws | (nm, ws) <- bad ]
      ++ [ "(task central-generate-backed-prob-body-guard)" ]
    where
      groupsByName = Map.fromList [(groupName g, g) | g <- groups]
      -- A randomness-source string is exactly "from <dist>" (a real
      -- 'IRSample') or "by calling <name>" ('randomDrawSites'). Only the
      -- latter can ever be a suppressed generator; a bare 'IRSample' is
      -- randomness --noGenerate had nothing to do with.
      dropGenSuffix n
        | "_gen" `isSuffixOf` n = Just (take (length n - length "_gen") n)
        | otherwise = Nothing
      suppressedCallee w = do
        n <- stripPrefix "by calling " w
        base <- dropGenSuffix n
        g <- Map.lookup base groupsByName
        if isNothing (genFun g) then Just base else Nothing
      -- Attribute the whole refusal to --noGenerate only when *every*
      -- randomness source of *every* offending function is such a
      -- suppressed reference -- a genuine 'IRSample' anywhere falls back to
      -- the generic message rather than mislabeling real randomness as a
      -- flag artifact.
      suppressedFns
        | all (all (isJust . suppressedCallee) . snd) bad =
            Set.fromList [ base | (_, ws) <- bad, w <- ws, Just base <- [suppressedCallee w] ]
        | otherwise = Set.empty

-- | Every "<group>.<prob|integ|normal|writeLogits>" site in the whole 'IREnv' whose
-- compiled body is generate-backed -- i.e. not provably free of randomness --
-- paired with the randomness source(s) 'randomDrawSites' finds in it.
--
-- The oracle has to be transitive purity, not a syntactic "mentions a @_gen@
-- 'IRVar'" test: a pure higher-order helper can carry a @_gen@ reference in
-- its plumbing without the *caller* drawing randomness. `testCases/hoTopLevel.ppl`
-- (@f g = g 1.0@, @main = f (\\x -> Uniform + x)@) compiles @main.forward@ to
-- @f_gen(\<the density continuation\>)@: @f_gen@'s own body is pure (it never
-- itself samples), so a syntactic test naming every @_gen@ mention would flag
-- this false positive where a purity oracle does not.
--
-- 'deterministicGens' already computes exactly that oracle, as a whole-program
-- fixed point over 'genFun' bodies via 'isPureGiven' -- purely from the
-- compiled IR, needing no separate determinism pass over the source
-- ('CompilerMetadata.detGenNames', built from 'Typing.Determinism', is too
-- coarse for this central check: see 'requireDeterministicUnderEnum', whose
-- narrower local guard it correctly serves). A generator this pass never saw
-- a body for (e.g. under @--noGenerate@) is never a candidate, so any
-- reference to it is conservatively random; self- and mutual recursion is
-- handled because the fixed point is global, not a per-site descent.
-- 'randomDrawSites', reused unmodified from the local enumeration guard, then
-- names the actual sources against that same oracle.
generateBackedSites :: IREnv -> [(String, [String])]
generateBackedSites (IREnv groups _ _) =
  [ (nm, ws) | (nm, ws) <- concatMap chk groups, not (null ws) ]
  where
    det = deterministicGens groups
    -- A writeLogits body's dead-arm fill is deliberate noise, not a generate-backed slot
    -- (task writelogits-dead-arm-nan): it is stripped before the check, so every live slot
    -- must still be exact.
    chk g =
      [ (groupName g ++ "." ++ lbl, nub (randomDrawSites det b))
      | (lbl, Just (b, _)) <- [ ("prob", probFun g), ("integ", integFun g)
                              , ("normal", normalFun g)
                              , ("writeLogits", (\(b, ps) -> (stripDeadSlotFills b, ps)) <$> writeLogitsFun g) ]
      ]

envToIRUnoptimized' :: CompilerConfig -> FCData -> LawTable -> Program -> IREnv
envToIRUnoptimized' conf@CompilerConfig{noIntegrate=noInteg, noProbability=noProb, noGenerate=noGen} fcDat laws p@Program{adts=progADTs} = IREnv (
  map (makeAutoNeural progADTs conf (writeLogitsDecls p)) (neurals p) ++
  concatMap (\(name, binding) ->
    let progTypeEnv = getGlobalTypeEnv p
        bindingParamNames = extractParamNames binding
        pt = pType $ getTypeInfo binding
        ptUnderLambdas = pType $ getTypeInfo $ stripLambdas binding
        -- Every logit-representable top-level function gets its own writeLogitsFun, keyed to its
        -- own <name>_prob / <name>_normal functions, with no neural declaration required
        -- (task encode-per-function-endpoints; `main` is just the name == "main" case).
        -- Lazily references baseFunGroup/tupleNormalFuns to read whether this function's
        -- prob/normal functions were generated; non-representable functions keep
        -- writeLogitsFun = Nothing (purely additive, no new error surface).
        writeLogitsF =
              makeTopLevelWriteLogitsFun progADTs conf (writeLogitsDecls p)
                name
                (rType (getTypeInfo (stripLambdas binding)))
                (getValuesFromExpr (stripLambdas binding))
                bindingParamNames
                (isJust (probFun baseFunGroup))
                (baseFunGroup : tupleNormalFuns)
                nonGaussianNormals
        -- The type the query value must structurally match: the function's result
        -- type with any outer parameter lambdas stripped. Backs the query-type guard.
        returnRType = rType (getTypeInfo (stripLambdas binding))
        -- Wrap a value-returning inference body so a wrong-typed query value fails
        -- with a clear diagnostic (see IRConformsTo) instead of a silent bogus
        -- number or a deep "not a boolean" panic. `sample` is already bound by the
        -- enclosing IRLambda. Gated on checkQueryType (default on, independent of -O).
        -- Pushed under any outer parameter lambdas (via guardUnderLambdas) so those
        -- stay at the function head where codegen collects them into the signature.
        --
        -- Every probability and integrate body of a program function passes
        -- here, so this is also where its impossible results get their dim 0
        -- ('zeroImpossibleDim').
        guardQuery kind = guardUnderLambdas . zeroImpossibleDim WithBranchCount (isTArrowType returnRType) "l_result"
          where
            guardUnderLambdas (IRLambda n b) = IRLambda n (guardUnderLambdas b)
            guardUnderLambdas bodyExpr
              | checkQueryType conf =
                  IRIf (IRConformsTo (irConformanceType returnRType) (IRVar queryParamName))
                       bodyExpr
                       (IRError (kind ++ "(" ++ name ++ "): query value does not conform to return type " ++ show returnRType))
              | otherwise = bodyExpr
        -- Appended to the guarded function's doc (emitted as a comment by codegen)
        -- so the generated code points at the flag that produced the check.
        guardNote = if checkQueryType conf
                    then "\nQuery-type guard active: rejects a query value not matching return type " ++ show returnRType ++ " (disable with --noTypeCheck)."
                    else ""
        appendDoc note (e, d) = (e, d ++ note)
        -- Design heterogeneous-batch-inference M3: the finite enumeration of
        -- query values, when this function has one. Analysis's DiscreteValues
        -- tag is preferred, being the only source that knows a *numeric* finite
        -- domain (`coin`'s [0,1,2], `discreteFloats`' [2.0,3.0,4.0]); the return
        -- type is the fallback for the structurally finite types Analysis has no
        -- reason to tag (Bool, enum ADTs, tuples/Eithers thereof). A domain that
        -- is not wholly finite ('multiValueIsFinite') is no domain at all -- see
        -- there for why a partial enumeration would be worse than none.
        --
        -- This is the domain of the function's own *result*, i.e. of a query
        -- against it; the domains it enumerates internally are tensor reductions,
        -- a separate axis this deliberately does not touch.
        sampleDom = listToMaybe $ filter multiValueIsFinite $
          maybeToList (enumerableDomain (tags (getTypeInfo (stripLambdas binding))))
          ++ [mv | Right mv <- [autoDeriveMultiValue progADTs returnRType]]
        -- Each variant is attempted ('Just') or not ('Nothing': intractable by
        -- its pType, or suppressed by a --noX flag); an attempt answers 'Left'
        -- when the compiler refuses the shape (see 'refuse'). A refused variant
        -- is absent exactly like an intractable one, and its reason is kept in
        -- 'refusedVariants' (task static-refusals-become-absent-variants).
        integE =
          if not noInteg && admittedPT pt then
            Just (appendDoc guardNote . toIntegDecl name . IRLambda queryParamName . cutoffLambda . guardQuery "cdf"
                    <$> runCompile (meta progTypeEnv) integBody)
          else Nothing
        -- A cumulative distribution over an ADT-valued result is refused by
        -- the result type alone (the 'adtCdfMessage' reason), so the variant
        -- is absent before any engine builds it: planting the error at each
        -- comparison site compiled the whole enumeration just to throw. An
        -- ADT inside a tuple or Either result is not caught here; there
        -- cdf() with that slot ANY is meaningful, and the planted IRError
        -- stays.
        integBody = case returnRType of
          TADT adtName -> refuse "" (adtCdfMessage adtName)
          _ -> toIRInferenceSave (meta progTypeEnv) True binding (IRVar queryParamName)
        probE =
            if not noProb && admittedPT pt then
              let metaBase = meta progTypeEnv
                  compileBody m = runCompile m (toIRInferenceSave m False binding (IRVar queryParamName))
              in Just (appendDoc guardNote . toProbDecl name <$> case topKThreshold conf of
                   Just _ -> IRLambda queryParamName . IRLambda accProbParamName . cutoffLambda . guardQuery "p" <$> compileBody (metaBase { accProb = IRVar accProbParamName })
                   Nothing -> IRLambda queryParamName . guardQuery "p" <$> compileBody metaBase)
            else Nothing
        genE =
            if not noGen then
              Just (toGenDecl name . cutoffBinding . openValue <$> runCompilerMonad (toIRGenerate (meta progTypeEnv) binding))
            else
              Nothing
        normalE =
            -- The modality read under the parameter lambdas, not on the binding
            -- itself: a curried function's outer Lambda is Deterministic (its
            -- result is a closure), so `pt` only reports PNormal for a
            -- zero-or-one-argument function. compileNormalExpr strips the
            -- lambdas anyway, and a two-argument helper is exactly as much a
            -- Normal shortcut as a one-argument one
            -- (task normal-shortcut-crashes-through-function-call).
            if (ptUnderLambdas == PNormal || ptUnderLambdas == PLogNormal) && isNormalExtractable binding then
              Just (toNormalDecl name . cutoffBinding <$> compileNormalExpr (meta progTypeEnv) binding)
            else
              Nothing
        baseFunGroup = IRFunGroup {groupName=name, writeLogitsFun=writeLogitsF, sampleDomain=fmap multiValueToIR sampleDom, maskVariantOf=Nothing,
          integFun = presentVariant integE,
          probFun = presentVariant probE,
          genFun = presentVariant genE,
          normalFun = presentVariant normalE,
          refusedVariants = refusedVariant "gen" genE ++ refusedVariant "prob" probE
                            ++ refusedVariant "integ" integE ++ refusedVariant "normal" normalE
                            ++ intractableRefusal "prob" noProb ++ intractableRefusal "integ" noInteg
                            ++ [ ("writeLogits", VariantRefusal
                                    "writeLogits: the output has a log-normal Float slot, which the Gaussian (mu, sigma) layout cannot hold (it would label the underlying Normal's parameters as the output's own)" "")
                               | isNothing writeLogitsF, not (null nonGaussianNormals) ],
          groupDoc="Function group " ++ name}
        -- A variant absent because its pType is intractable is otherwise absent
        -- without a reason. When the intractability starts at a comparison
        -- with no closed form for its operands, say so (task
        -- uniform-below-random-threshold-no-forward: @draw x = Uniform in
        -- (x < 0.5, Uniform < x)@ compiled with exit 0 and no word on why
        -- the probability function was missing), and likewise at a binding no
        -- inference engine applies to (task engine-applicability-as-data).
        -- Any other intractable root names the node its 'Bottom' starts at
        -- ('bottomOrigin', task bottom-verdict-records-no-refusal-reason).
        intractableRefusal lbl suppressed
          | suppressed || admittedPT pt = []
          | otherwise = [ (lbl, VariantRefusal why cn)
                        | Just (why, cn) <- [comparisonWithoutClosedForm binding <|> bindingWithoutEngine laws binding <|> bottomOrigin binding] ]
        -- Generate per-component normal functions for tuple outputs
        tupleNormalGroups = generateTupleComponentNormalFunctions (meta progTypeEnv) name binding
        tupleNormalFuns = map fst tupleNormalGroups
        -- Normal functions whose (mu, sigma) are those of an underlying Normal (a log-normal's
        -- (mu_log, sigma)), not of the output itself: writeLogits' Gaussian slots must not read
        -- them (task writelogits-labels-lognormal-as-gaussian).
        nonGaussianNormals =
          [ name ++ "_normal" | ptUnderLambdas == PLogNormal ]
          ++ [ fromMaybe (groupName g) (componentNormalName (groupName g)) | (g, False) <- tupleNormalGroups ]
        -- One extra 'IRFunGroup' per 'extraSemirings' entry (task
        -- semiring-parametric-marginals, design materialized-marginals-semiring
        -- Tier 1): "<name>_<suffix>" (e.g. "main_map"), with ONLY 'probFun'
        -- populated, compiled by the exact same 'toIRInferenceSave' call as
        -- 'baseFunGroup's own 'probFun' -- the sole difference is 'metaBase'
        -- carrying the requested 'semiringFamily' instead of 'SRSumProduct', so
        -- 'semiringOf' (and every one of 'prodP'/'mixP'/'enumSumP'/the leaf
        -- combinators built on it) picks the alternate 'Semiring' with no
        -- change to the recursive compilation code itself. A distinct group,
        -- not a field on 'baseFunGroup', because every downstream generic pass
        -- (tensor lowering, select pass, the optimizer, the generate-backed
        -- guard, branch-count stripping, and every backend's codegen) already
        -- maps over 'IREnv's group list uniformly, so this needs no changes
        -- there at all -- and it is what lets several semirings land in the
        -- same output file as ordinary named entry points, per the task's
        -- acceptance criteria, rather than a whole-artifact mode switch.
        --
        -- Scope cuts, both documented on 'extraSemirings' itself: no
        -- 'integFun'/'genFun'/'normalFun'/'writeLogitsFun' (CDF and generation have
        -- no settled meaning under max-product), and no topK interaction (the
        -- 'acc_prob' extra parameter/'TOP_K_CUTOFF' plumbing 'baseFunGroup's
        -- own 'probFun' has under 'topKThreshold' is not replicated here).
        extraFunGroups =
          [ IRFunGroup { groupName = name ++ "_" ++ semiringSuffix fam, writeLogitsFun = Nothing, sampleDomain = Nothing, maskVariantOf = Nothing
                        , integFun = Nothing
                        , probFun = presentVariant extraProbE
                        , refusedVariants = refusedVariant "prob" extraProbE
                        , genFun = Nothing
                        , normalFun = Nothing
                        , groupDoc = "Function group " ++ name ++ " under the " ++ show fam ++ " semiring" }
          | fam <- extraSemirings conf
          , let extraProbE =
                  if not noProb && admittedPT pt then
                    let metaExtra = (meta progTypeEnv) { semiringFamily = fam }
                        compileBody m = runCompile m (toIRInferenceSave m False binding (IRVar queryParamName))
                    in Just (appendDoc guardNote . toProbDecl name . IRLambda queryParamName . guardQuery "p" <$> compileBody metaExtra)
                  else Nothing ]
    in [baseFunGroup] ++ tupleNormalFuns ++ extraFunGroups) (functions p))
  (map irADTDecl progADTs)
  -- The cutoff must live in the same space as the accumulated probability it's
  -- compared against: under logSpace that's log(thresh), not the raw linear
  -- threshold. The comparison operators themselves (OpLessThan/OpGreaterThan)
  -- stay unchanged either way -- log is a monotone increasing transform, so
  -- ordering against the cutoff is preserved without touching the comparisons.
  -- TOP_K_CUTOFF is only the default for the runtime 'topKCutoffParamName'
  -- parameter; nothing in the compiled functions reads it, so a caller may pass
  -- any other cutoff (in the same space) without recompiling.
  -- ACC_PROB_INIT mirrors TOP_K_CUTOFF's marker-const idiom: the value a
  -- caller must seed the extra acc_prob parameter with at the query root
  -- (linear 1.0, or log-space 0.0). Both are read back by 'SPLL.Prelude.runProbNamedC'.
  (case topKThreshold conf of
    Just thresh -> [(topKCutoffName, VFloat (if logSpace conf then log thresh else thresh)),
                     (accProbInitName, VFloat (if logSpace conf then 0.0 else 1.0))]
    Nothing     -> [])

  where
    -- Under topK every probability and integrate function takes the cutoff as
    -- a runtime parameter, so one compile answers any threshold (task
    -- runtime-parametric-topk-threshold); the TOP_K_CUTOFF const above is only
    -- the default a caller passes.
    cutoffLambda = if isJust (topKThreshold conf) then IRLambda topKCutoffParamName else id
    -- A generate or normal body has no cutoff parameter, yet it can call a
    -- probability function: a 'collapse' operand's mixture weighs its arms by
    -- its condition's probability, and the condition may be a call. That call
    -- is compiled 'unpruned' (accumulated probability infinite), so no arm is
    -- cut whatever the cutoff; the body binds the parameter's name to the
    -- default so the call's argument is in scope.
    cutoffBinding = if isJust (topKThreshold conf) then underParams else id
    underParams (IRLambda n b) = IRLambda n (underParams b)
    underParams b
      | readsCutoff b = IRLetIn topKCutoffParamName (IRVar topKCutoffName) b
      | otherwise = b
    readsCutoff (IRVar n) = n == topKCutoffParamName
    readsCutoff e = any readsCutoff (getIRSubExprs e)
    -- The four rungs a probability and an integrate function are compiled for.
    admittedPT pt' = pt' == Deterministic || pt' == Integrate || pt' == PNormal || pt' == PLogNormal
    presentVariant :: Maybe (Either VariantRefusal IRFunDecl) -> Maybe IRFunDecl
    presentVariant e = e >>= either (const Nothing) Just
    refusedVariant :: String -> Maybe (Either VariantRefusal IRFunDecl) -> [(String, VariantRefusal)]
    refusedVariant lbl e = [ (lbl, r) | Just (Left r) <- [e] ]
    toGenDecl name expr = (expr, "Generates a random sample of the " ++ name ++ " function")
    toProbDecl name expr =
      (expr, "Calculates the probability of the sample parameter being returned from the " ++ name ++ "function")
    toIntegDecl name expr = (expr, "Calculates the probability of the sample parameter being less than or equal to the " ++ name ++ " function")
    toNormalDecl name expr = (expr, "Returns (mu, sigma) normal distribution parameters for the " ++ name ++ " function")
    -- accProb starts at the semiring's multiplicative identity: linear 1.0, or
    -- log-space 0.0 (log 1). Hardcoding VFloat 1.0 here silently discarded all
    -- probability mass under logSpace, since every branch's accumulated weight
    -- was then a linear 1.0 multiplied against log (negative) per-branch terms
    -- (task topk-logspace-unsound).
    meta te = CompilerMetadata conf fcDat te progADTs p (srOne (mkSemiring SRSumProduct (logSpace conf))) verdicts sharedSets Set.empty detGens cyclicGens SRSumProduct reinferC Set.empty Set.empty [] [] [] [] laws Map.empty True False False False [] False knot
    reinferC = reinferCtx fcDat p
    -- One walk of the whole program, shared by every 'meta' built below.
    verdicts = materializationVerdicts p
    sharedSets = materializationScopes p
    -- Likewise one call-graph fixpoint, shared: which generate functions are
    -- deterministic when applied to deterministic arguments.
    detGens = Set.fromList [n ++ "_gen" | (n, True) <- Map.toList (functionSummaries p)]
    -- The call graph over-approximates exactly as 'ModalityInfer.summaries'
    -- does (referenced names taken flat), which can only enlarge a cycle and
    -- so only ever refuses more.
    cyclicGens =
      let decls = functions p
          declNames = Set.fromList (map fst decls)
          callees b = Set.toList (Set.intersection declNames (containedVars varsOfExpr b))
      in Set.fromList [ n ++ "_gen"
                      | CyclicSCC grp <- stronglyConnComp [ (n, n, callees b) | (n, b) <- decls ]
                      , n <- grp ]
    extractParamNames (Expr _ (Lambda name lambdaBody)) = name : extractParamNames lambdaBody
    extractParamNames _ = []
    stripLambdas (Expr _ (Lambda _ lambdaBody)) = stripLambdas lambdaBody
    stripLambdas e = e


-- | Run one variant's compilation. A 'Left' is a static refusal (see
-- 'refuse'): the variant is then absent, with that reason recorded on its group.
runCompile :: CompilerMetadata -> CompilerMonad PResult -> Either VariantRefusal IRExpr
runCompile meta codeGen = generateLetInBlock meta <$> (runCompilerMonad $ do
  res <- codeGen
  case unP (rProb res) of
    IRLambda _ _ -> return res
    _ -> setVariables [("l_r", packResult res)] >>
                return (unpackResult "l_r")
  --
  )

-- | Compile a PNormal/PLogNormal expression to a function returning (mu, sigma) as
-- an @IRConstruct TgTuple@ pair.  Lambda wrappers are preserved so the result has
-- the same arity as the original binding; parameter types are added to the type
-- environment so that inner Var references resolve correctly.
compileNormalExpr :: CompilerMetadata -> Expr -> Either VariantRefusal IRExpr
compileNormalExpr = compileNormalWith toIRNormal

-- | 'compileNormalExpr' with the (mu, sigma) extraction of the stripped body given.
compileNormalWith :: (CompilerMetadata -> Expr -> CompilerMonad (IRExpr, IRExpr))
                  -> CompilerMetadata -> Expr -> Either VariantRefusal IRExpr
compileNormalWith extract meta (Expr _ (Lambda name subExpr)) =
  let newMeta = meta { typeEnv = (name, (rType (getTypeInfo subExpr), False)) : typeEnv meta }
  in IRLambda name <$> compileNormalWith extract newMeta subExpr
compileNormalWith extract meta expr = do
  o <- runCompilerMonad (extract meta expr)
  return (closeExpr o (\(mu, sigma) -> IRConstruct TgTuple [mu, sigma]))

-- | Per-component normal functions for the Continuous positions of a structured
-- output: tuple components, Either payloads and ADT fields, at any nesting depth.
-- A position is named by the same path scheme 'SPLL.AutoNeural.requiredNormalFns'
-- uses (@_fst@/@_snd@, @_left@/@_right@, @_<Ctor>_<field>@), so @main = Pos Normal
-- Normal@ yields @main_normal_Pos_0@ and @main_normal_Pos_1@.
--
-- A position below a constructor holds the payload's law *given* that constructor
-- (task writelogits-continuous-leaf-under-sum-type). That is the leaf's own law only
-- when the leaf is the one expression that can produce the position: the walk goes
-- through the outer parameter lambdas, tuple and constructor applications and @if@
-- arms, and stops at anything else. A position is generated only when exactly one
-- stopped-at expression lies on or above it -- two are a mixture (refused until
-- encode-07's @collapse@), and an opaque one above it (a call, a variable, a @let@)
-- may produce it unseen. Since the walk never enters a @let@, the leaf shares no
-- random variable with the conditions that select it, so the arm's conditioning
-- does not change its law (a gated variable's truncated law is the case this rules
-- out). The leaf must still be one Normal by its own modality
-- ('generateComponentNormalFunction'). A dead arm needs nothing here: writeLogits
-- guards it ('SPLL.AutoNeural.deadSlotFill').
--
-- A network read's own slots (task writelogits-dropped-for-read-passthrough-continuous-leaf).
-- A read with a plan is Gaussian in every Continuous slot, each conditional on its
-- constructor, so a stopped-at leaf that *is* a read, or a constructor-guarded
-- projection of one -- field accessors and @fst@/@snd@ over a read, or over a
-- variable a @draw@ bound to one -- holds the read's slots below the projected
-- position, and gets a normal function per slot reading its (mu, sigma)
-- ('readNNSlotNormal'). So the walk enters a @draw@ (an applied lambda) whose
-- argument is such a read projection, and then must not let the read's
-- variable condition the leaf: an @if@ whose condition reads it is opaque (a
-- stopped-at expression), unless the condition reads it only through
-- constructor tests (@isObj (ob1 sc)@), which condition no Continuous slot
-- beyond the constructor its law is already given. The Maybe of a total accessor
-- (@case px o of { Just x -> .. }@) is followed the same way: its payload is the
-- slot, and @isRight@ of it the constructor's test. A leaf that transforms a
-- read (@px (ob1 sc) - 1.0@) is not a projection and stays refused, as does a
-- position two arms produce.
-- Functions are registered via the _component_ prefix mechanism in reduceIREnv.
generateTupleComponentNormalFunctions :: CompilerMetadata -> String -> Expr -> [(IRFunGroup, Bool)]
generateTupleComponentNormalFunctions meta baseName expr =
  catMaybes
    [ generateComponentNormalFunction meta (baseName ++ "_normal" ++ concat path) (wrap leaf) (getTypeInfo leaf)
    | (env, _, path, leaf) <- occurrences, not (null path), soleProducer path
    , isNothing (readProjection env leaf)
    , Set.null (freeVarsExpr leaf `Set.intersection` Set.fromList (map fst env)) ]
  -- A network read's fields are Gaussian by the read-logits plan itself (each field
  -- conditional on its constructor), so every Continuous slot of its plan below the
  -- projected position is one.
  ++ [ (componentNormalGroup fullName
         (compileNormalWith (\m e -> readNNSlotNormal m k e) meta (wrap readE)), True)
     | (env, _, path, leaf) <- occurrences, soleProducer path
     , Just r@ReadSlice { sliceRead = readE, slicePlan = plan, slicePath = acc } <- [readProjection env leaf]
     , headAnswers path r
     , (slotSteps, k) <- continuousSlotPaths plan
     , Just below <- [stripPrefix acc slotSteps]
     , not (null path && null below)
     , let fullName = baseName ++ "_normal" ++ concat path ++ concat below ]
  where
    (wrap, outBody) = stripOuter expr id
    stripOuter (Expr ti (Lambda name lambdaBody)) w = stripOuter lambdaBody (\e -> w (Expr ti (Lambda name e)))
    stripOuter e w = (w, e)
    outerParams = lambdaParams expr
    lambdaParams (Expr _ (Lambda name lambdaBody)) = Set.insert name (lambdaParams lambdaBody)
    lambdaParams _ = Set.empty
    ctorNames = [ c | decl <- adtDecls meta, (c, _) <- constructors decl ]
    ctorTests = [ "is" ++ c | c <- ctorNames ]
    fieldPaths = [ (field, "_" ++ c ++ "_" ++ show j) | (field, (c, j)) <- fieldReads (adtDecls meta) ]
    -- The accessors that answer a Maybe.
    totalFieldPaths = [ (field, "_" ++ c ++ "_" ++ show j)
                      | decl <- adtDecls meta, length (constructors decl) > 1
                      , (c, fields) <- constructors decl, (j, (field, _)) <- zip [0 :: Int ..] fields ]
    -- Each leaf with its scope, its position and the conditions it is under.
    occurrences = walk [] [] [] outBody
    -- env: draw-bound variables whose value is a read projection, resolved.
    walk env conds path e@(Expr _ f) = case f of
      InjF (Named "TCons") [a, b] -> walk env conds (path ++ ["_fst"]) a ++ walk env conds (path ++ ["_snd"]) b
      InjF (Named "left") [a]     -> walk env conds (path ++ ["_left"]) a
      InjF (Named "right") [a]    -> walk env conds (path ++ ["_right"]) a
      InjF (Named c) args | c `elem` ctorNames ->
        concat [ walk env conds (path ++ ["_" ++ c ++ "_" ++ show j]) a | (j, a) <- zip [0 :: Int ..] args ]
      IfThenElse c a b | conditionOk env c -> concatMap (walk env ((env, c) : conds) path) [a, b]
      Apply (Expr _ (Lambda x drawBody)) arg
        | Just (m, r) <- projection env arg ->
            walk ((x, (m, r { sliceDraw = Just (fromMaybe x (sliceDraw r)) })) : env) conds path drawBody
        -- A draw nothing reads: the tail of a list literal a @case@ takes the head of.
        | x `Set.notMember` freeVarsExpr drawBody -> walk env conds path drawBody
      _ -> [(env, conds, path, e)]
    soleProducer path = length [ () | (_, _, q, _) <- occurrences, q `isPrefixOf` path ] == 1
    -- @head@ over a slice of a drawn read (task plan-engine-refuses-head-of-list-literal).
    -- The prob function recovers the draw from another output position then, and where
    -- that one reads other slices of it only, it does not answer the marginals a
    -- writeLogits asks. A condition is read by the positions under it.
    headAnswers path r = case (sliceDraw r, sliceHead r) of
      (Just draw, Just taken) ->
        let positions = nub [ q | (_, _, q, _) <- occurrences, not (q `isPrefixOf` path), not (path `isPrefixOf` q) ]
            slicesAt q = [ s | (env, conds, q', leaf) <- occurrences, q' == q, (env', x) <- (env, leaf) : conds, s <- slicesOf draw env' x ]
            overlaps s = s `isPrefixOf` taken || taken `isPrefixOf` s
        in null positions || all overlaps (slicesAt path) && and [ null ss || any overlaps ss | q <- positions, let ss = slicesAt q ]
      _ -> True
    -- The slices of a draw that an expression reads.
    slicesOf draw env e = case projection env e of
      Just (_, r) -> [ slicePath r | sliceDraw r == Just draw ]
      Nothing -> concatMap (slicesOf draw env) (getSubExprs e)
    -- The network read a projection chain ends in, its plan, and the chain's path
    -- in the plan's slot naming scheme.
    readProjection env e = case projection env e of
      Just (False, r) -> Just r
      _ -> Nothing
    -- The same, with whether the expression is a Maybe whose payload the projection
    -- is: a total accessor, or the @head@ of a literal list.
    projection env e@(Expr _ f) = case f of
      ReadNN _ _
        | Just (_, plan, _) <- planReadOf meta e
        , freeVarsExpr e `Set.isSubsetOf` outerParams -> Just (False, ReadSlice e plan [] Nothing Nothing)
      Var x -> lookup x env
      InjF (Named "fst") [a] -> (,) False . extend "_fst" <$> readProjection env a
      InjF (Named "snd") [a] -> (,) False . extend "_snd" <$> readProjection env a
      InjF (Named "head") [Expr _ (InjF (Named "Cons") [a, _])] ->
        (\r -> (True, r { sliceHead = Just (slicePath r) })) <$> readProjection env a
      InjF (Named "fromRightPartial") [a] | Just (True, r) <- projection env a -> Just (False, r)
      InjF (Named n) [a]
        | Just step <- lookup n fieldPaths -> (,) False . extend step <$> readProjection env a
        | Just step <- lookup n totalFieldPaths -> (,) True . extend step <$> readProjection env a
      _ -> Nothing
      where extend step r = r { slicePath = slicePath r ++ [step] }
    -- A condition may read a draw-bound read only through constructor tests.
    conditionOk env c = Set.null (freeVarsExpr (stripTests env c) `Set.intersection` Set.fromList (map fst env))
    stripTests env (Expr ti f) = case f of
      InjF (Named t) [a] | t `elem` ctorTests, isJust (readProjection env a) -> Expr ti (Constant (VBool True))
      -- Whether the field is there is the constructor's test.
      InjF (Named t) [a] | t `elem` ["isLeft", "isRight"], Just (True, _) <- projection env a -> Expr ti (Constant (VBool True))
      _ -> Expr ti (fmap (stripTests env) f)

-- | A part of a network read that an output holds.
data ReadSlice = ReadSlice
  { sliceRead :: Expr
  , slicePlan :: PartitionPlan
  , slicePath :: [String]        -- ^ from the read to the part, in the plan's slot naming scheme
  , sliceDraw :: Maybe String    -- ^ the variable a @draw@ bound the read to
  , sliceHead :: Maybe [String]  -- ^ the path to the list element, if a @head@ took it out of a list literal
  }

-- | Generate a single per-component normal function if the expression is extractable and PNormal/PLogNormal.
-- Stored in normalFun field and registered via _component_ prefix in reduceIREnv (bare name, no suffix).
-- The flag is whether the component is Gaussian: a PLogNormal one returns the parameters of the
-- underlying Normal (mu_log, sigma), which a writeLogits Gaussian slot must not be filled from
-- (task writelogits-labels-lognormal-as-gaussian).
generateComponentNormalFunction :: CompilerMetadata -> String -> Expr -> TypeInfo -> Maybe (IRFunGroup, Bool)
generateComponentNormalFunction meta fullName expr ti
  | (pType ti == PNormal || pType ti == PLogNormal) && isNormalExtractable expr =
      Just (componentNormalGroup fullName (compileNormalExpr meta expr), pType ti == PNormal)
  | otherwise = Nothing

-- | The group holding one output component's normal function.
componentNormalGroup :: String -> Either VariantRefusal IRExpr -> IRFunGroup
componentNormalGroup fullName compiled =
  IRFunGroup (componentNormalGroupPrefix ++ fullName)
    Nothing
    Nothing
    Nothing
    Nothing
    (either (const Nothing) (\c -> Just (c, "Per-component normal extraction for output component: " ++ fullName)) compiled)
    ""
    [ ("normal", r) | Left r <- [compiled] ]
    -- No prob function, so no query domain to enumerate (M3).
    Nothing
    Nothing

-- Return type (name, rType, hasInferenceFunctions)
getGlobalTypeEnv :: Program -> TypeEnv
getGlobalTypeEnv p = funcEnv ++ implicitFuncEnv ++ neuralEnv
  where funcEnv = map (\(name, expr) -> (name, (rType (getTypeInfo expr), True))) (functions p)
        implicitFuncEnv = map (\(name, rt) -> (name, (rt, False))) (implicitFunctionsRTypeProg p)
        neuralEnv = map (\(name, rt, _) -> (name, (rt, False))) (neurals p)


-- | The first comparison (@<@\/@>@) in an expression that modality inference
-- left intractable although both its operands are tractable -- the node where
-- 'SPLL.Typing.ModalityInfer.compareGround' found no closed form for the pair
-- -- with a diagnostic and its chain name.
comparisonWithoutClosedForm :: Expr -> Maybe (String, ChainName)
comparisonWithoutClosedForm e@(Expr ti f) = case f of
  InjF (Named op) [a, b]
    | op `elem` ["lt", "gt"], pType ti == Bottom, tractable a, tractable b ->
        Just (why op, chainName ti)
  _ -> listToMaybe (mapMaybe comparisonWithoutClosedForm (getSubExprs e))
  where
    tractable x = pType (getTypeInfo x) `elem` [Deterministic, Integrate, PNormal, PLogNormal]
    why op = "the comparison `" ++ (if op == "lt" then "<" else ">") ++ "`"
          ++ maybe "" ((" at " ++) . spanPretty) (srcPos ti)
          ++ " has no closed form for its two random operands. NeST measures a comparison"
          ++ " when one side is deterministic or recovered from the observation as a point,"
          ++ " both sides are Gaussian, both sides are"
          ++ " enumerable, or one side is enumerable and the two read no random variable"
          ++ " in common"

-- | The first random binding in an expression that no inference engine
-- applies to -- its applied lambda's certificate ('lawTable') lists none, so
-- the modality engine bound it sample-only (task engine-applicability-as-data)
-- -- with a diagnostic and its chain name.
bindingWithoutEngine :: LawTable -> Expr -> Maybe (String, ChainName)
bindingWithoutEngine laws e@(Expr _ f) = case f of
  Apply (Expr lti (Lambda x _)) _
    | Just (ModalityInfer.Law _ (ModalityInfer.JBinding [])) <- Map.lookup (chainName lti) laws ->
        Just (why ("the binding of '" ++ x ++ "'") lti, chainName lti)
  -- A named callee's binding, recorded on its call (task
  -- named-callee-binding-not-floored). The argument first: it is evaluated
  -- before the call binds it.
  Apply g a
    | Nothing <- bindingWithoutEngine laws a
    , Just (ModalityInfer.Law _ (ModalityInfer.JBinding [])) <- Map.lookup (ModalityInfer.callBindingKey (chainName ti)) laws ->
        Just (why ("the parameter bound by the call" ++ callee g) ti, chainName ti)
  _ -> listToMaybe (mapMaybe (bindingWithoutEngine laws) (getSubExprs e))
  where
    ti = getTypeInfo e
    callee g = case fst (flattenApplySpine g) of
      Expr _ (Var n) -> " of '" ++ n ++ "'"
      _ -> ""
    why what lti = "no inference engine applies to " ++ what
      ++ maybe "" ((" at " ++) . spanPretty) (srcPos lti)
      ++ ": its value is random and the body reads it, but it is not enumerable,"
      ++ " not a neural plan read, not point-invertible from the observation, has no"
      ++ " affine Gaussian form flowing into one consumer or jointly into at most "
      ++ show ModalityInfer.jointAffineMaxSlots ++ " tuple fields, and the observation has no"
      ++ " set-valued inverse onto it. The binding is sample-only, and so is the function"

-- | Where a 'Bottom' verdict starts, for a function whose root modality
-- inference typed 'Bottom' and neither 'comparisonWithoutClosedForm' nor
-- 'bindingWithoutEngine' explains (task bottom-verdict-records-no-refusal-reason:
-- @Normal + Uniform@ compiled generate-only with no word on why). Descends
-- through 'Bottom' nodes into their first 'Bottom' operand; the node none of
-- whose operands is 'Bottom' is where the rule itself returned 'Bottom', and
-- the diagnostic names it, its source position and its operands' laws. A
-- curried call is one node, its spine head and its arguments the operands, so
-- @f x y@ is named "the call of 'f'" rather than by its inner partial
-- application. A call of a function that is itself sample-only says so: that
-- function's own group carries the reason.
bottomOrigin :: Expr -> Maybe (String, ChainName)
bottomOrigin e@(Expr ti _)
  | not (isBottom e) = Nothing
  | (Expr hti (Var f), args) <- callSpine e, pType hti == Bottom =
      Just (phrase ((if null args then "" else "the call of ") ++ "'" ++ f ++ "'")
              ++ " is sample-only because '" ++ f ++ "' is: its own probability variant is refused", chainName ti)
  | (Expr _ (Var f), args@(_:_)) <- callSpine e =
      case filter isBottom args of
        (a:_) -> bottomOrigin a
        [] -> Just (rule ("the call of '" ++ f ++ "'") "arguments" args, chainName ti)
  | otherwise = case node e of
      -- The arguments first: in a let redex @(\x -> body) arg@ a 'Bottom'
      -- argument is the origin, and the body only reads it.
      Apply {} | (hd, args) <- callSpine e, (b:_) <- filter isBottom (args ++ [hd]) ->
        bottomOrigin b
      Apply {} | (hd, args) <- callSpine e -> Just (rule "the application" "operands" (hd : args), chainName ti)
      _ -> case filter isBottom (getSubExprs e) of
        (c:_) -> bottomOrigin c
        [] -> Just (rule (nodeName e) "operands" (getSubExprs e), chainName ti)
  where
    isBottom x = pType (getTypeInfo x) == Bottom
    -- The head and arguments of a curried application; a non-application is
    -- its own head.
    callSpine x = case node x of
      Apply g a -> let (h, as) = callSpine g in (h, as ++ [a])
      _ -> (x, [])
    phrase what = what ++ maybe "" ((" at " ++) . spanPretty) (srcPos ti)
    rule what kind ops =
      phrase what ++ " has no inference rule for its " ++ kind
      ++ (if null ops then "" else " " ++ listPhrase (map operand ops))
      ++ ": NeST computes no density or CDF for this combination, so it is"
      ++ " sample-only, and so is the function"
    listPhrase xs = case reverse xs of
      (l:r@(_:_)) -> intercalate ", " (reverse r) ++ " and " ++ l
      _ -> concat xs
    operand x = operandName x ++ " (" ++ lawName (pType (getTypeInfo x)) ++ ")"
    operandName x = case node x of
      Var n -> n
      Constant v -> "the literal " ++ pPrintValue v
      InjF (Named n) _ -> "a " ++ opName n ++ " expression"
      Apply {} | (Expr _ (Var f), _) <- callSpine x -> "a call of '" ++ f ++ "'"
      _ -> nodeName x
    nodeName x = case node x of
      InjF (Named n) _ -> opName n
      IfThenElse {} -> "the if-then-else"
      Lambda n _ -> "the lambda '\\" ++ n ++ "'"
      ReadNN n _ -> "the neural read of '" ++ n ++ "'"
      Var n -> "'" ++ n ++ "'"
      _ -> printFlat x
    opName n = maybe ("`" ++ n ++ "`") (\s -> "`" ++ s ++ "`") (lookup n surfaceOps)
    surfaceOps = [("plus", "+"), ("mult", "*"), ("lt", "<"), ("gt", ">"), ("neg", "-")]
    lawName p = case p of
      Deterministic -> "deterministic"
      PNormal -> "Gaussian"
      PLogNormal -> "log-normal"
      Integrate -> "random"
      PArr {} -> "a function"
      _ -> show p

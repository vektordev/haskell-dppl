{-# LANGUAGE PatternSynonyms #-}
-- | Soundness tests for the milestone-4 modality inference engine
-- ('SPLL.Typing.ModalityInfer'), task @modality-inference-engine@.
--
-- The diff harness ('ModalityDiff') shows the engine never loses a program's
-- typeability and where it diverges from @PInfer2@; it does not by itself prove
-- the more-permissive verdicts are /sound/. These tests pin the intended,
-- hand-verified modality on the design's motivating programs (§6 of
-- @modality-typesystem-port@ / @modality-port-lattice-core@) and on the cases
-- where the engine is deliberately /more conservative/ than @PInfer2@ (let-bound
-- random variables, continuous mixtures), so a regression in either direction is
-- caught.
module TestModalityInfer (modalityInferTests) where

import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, assertEqual, assertBool, assertFailure)

import Control.Exception (evaluate)
import Data.List (intercalate, isInfixOf, isPrefixOf)
import System.Timeout (timeout)

import SPLL.Lang.Types (Program(..), Expr(..), ExprF(..), TypeInfo(..), ChainName)
import SPLL.Lang.Lang (getTypeInfo, getSubExprs)
import SPLL.Typing.PType (PType(..))
import SPLL.Parser (tryParseProgram)
import SPLL.Analysis (annotateEnumsProg)
import SPLL.Typing.ForwardChaining (annotateProg, progToFCData, FCData)
import SPLL.Typing.Infer (addTypeInfo, addModalityLaws)
import SPLL.Typing.RInfer (addRTypeInfo)
import SPLL.Prelude (normalizeAndInfer)
import Data.Maybe (fromMaybe)
import SPLL.Typing.Determinism (knownAnchors)
import SPLL.Typing.ModalityInfer (perNodeOuterGrounds, Law(..), LawTable, IMod(..), renderJustification, bindingLawEnv, reinferCtx)
import qualified Data.Map.Strict as Map
import SPLL.Typing.Modality (GroundMod(gCap), CapabilitySet(..))
import SPLL.Prelude (compile)
import SPLL.CompilerConfig (defaultCompilerConfig)
import SPLL.IntermediateRepresentation (IREnv(..), IRFunGroup(..))
import Data.Maybe (isJust, isNothing)
import CorpusSweep
import TestSupport (partialReads)
import SPLL.IRTypeCheck (pattern CheckedEnv)

-- | Run the modality pipeline on a source string and return the typed program.
-- Goes through 'addTypeInfo' (RInfer → FC certificate → ModalityInfer) so the
-- engine sees the same witnessed-binding verdicts as the production pipeline
-- (witnessed-inference milestone 2).
typeProg :: String -> Program
typeProg = typeProgWith id

-- | The type of @main@ with its @head@s the partial list read.
mainPTypePartial :: String -> PType
mainPTypePartial src = maybe (error "no main") (pType . getTypeInfo) (lookup "main" (functions (typeProgWith partialReads src)))

typeProgWith :: (Program -> Program) -> String -> Program
typeProgWith change src =
  case tryParseProgram "<test>" src of
    Left e  -> error ("parse error: " ++ show e)
    Right p ->
      let pre = annotateProg (annotateEnumsProg (change p))
      in case addTypeInfo pre of
           Left e2 -> error ("typing error: " ++ show e2)
           Right (p2, _) -> p2

-- | The 'PType' on the root node of the named top-level function.
rootPTypeOf :: String -> String -> PType
rootPTypeOf fname src =
  case lookup fname (functions (typeProg src)) of
    Just body -> pType (getTypeInfo body)
    Nothing   -> error ("no function " ++ fname)

mainPType :: String -> PType
mainPType = rootPTypeOf "main"

-- | The 'PType' at a child path beneath the named function's body
-- (same scheme as the diff harness: a list of child indices).
pTypeAt :: String -> [Int] -> String -> PType
pTypeAt fname path src =
  case lookup fname (functions (typeProg src)) of
    Just body -> pType (getTypeInfo (descend path body))
    Nothing   -> error ("no function " ++ fname)
  where descend []     e = e
        descend (i:is) e = descend is (getSubExprs e !! i)

modalityInferTests :: Corpus -> IO TestTree
modalityInferTests corpus = modalityInferGroup <$> corpusPartialSetTests corpus

-- | The group, given its one corpus sweep.
modalityInferGroup :: TestTree -> TestTree
modalityInferGroup corpusPartialSet = testGroup "ModalityInfer"
  [ testGroup "motivating programs (family composes through structured Mod)"
      [ testCase "MProd: tuple round-trip stays PNormal" $
          -- fst/snd recover the per-component family; the affine sum of two
          -- Normals is Normal (design program 1). Projected out of tuples in
          -- place: a @draw@-bound pair read through both fields has no
          -- inference engine, so it is sample-only (the next case).
          assertEqual "" PNormal $
            mainPType "main = fst (Normal + 1.0, 2.0) + snd (1.0, 2.0 * Normal)"
      , testCase "MProd through a draw: no engine applies, so the pair is sample-only" $
          -- Neither point-invertible (two occurrences), nor affine (a tuple
          -- has no form), nor set-witnessable (a sum of two occurrences):
          -- the let rule binds it sample-only (task engine-applicability-as-data).
          assertEqual "" Bottom $
            mainPType "main = draw pair = (Normal + 1.0, 2.0 * Normal) \
                      \in fst pair + snd pair"
      , testCase "MArr/phi: family survives application (β-reduction)" $
          -- g(f(Normal)) with f,g affine: the closure transfer keeps the family
          -- through application, which a flat layer cannot (design program 2).
          assertEqual "" PNormal $
            mainPType "main = draw f = \\x -> x + 1.0 \
                      \in draw g = \\y -> 2.0 * y in g (f Normal)"
      , testCase "MSum mixture is a deliberate non-goal: stays Integrate" $
          -- a marginalised random-tag mixture of two Gaussians is not Gaussian
          -- (design program 4): the family must be dropped.
          assertEqual "" Integrate $
            mainPType "main = if Uniform < 0.5 then Normal + 1.0 else 2.0 * Normal"
      , testCase "deterministic-tag selection of a Normal keeps the family" $
          -- the honest survivor of program 4: when the condition is known, the
          -- branch selection preserves the family.
          assertEqual "" PNormal $
            mainPType "main = if 0.1 < 0.5 then Normal else Normal + 1.0"
      ]
  , testGroup "soundness: more conservative than PInfer2 (no over-claim)"
      [ testCase "let-bound random variable is Integrate, not Deterministic" $
          -- PInfer2 wrongly types a let-bound random occurrence Deterministic
          -- (binder defaults to det); the modality engine binds it to the
          -- argument's real law.
          assertEqual "" Integrate $
            mainPType "main = draw x = Uniform in x + 1.0"
      , testCase "continuous if-mixture is not Deterministic (meet, not join)" $
          -- the prototype's join optimism would type this Deterministic; the
          -- meet of the branches is the sound answer.
          assertEqual "" Integrate $
            mainPType "main = if Uniform < 0.5 then Normal else 1.0"
      , testCase "a continuous result is never claimed Deterministic" $
          assertBool "expected a non-Deterministic continuous result" $
            mainPType "main = Uniform + Normal" /= Deterministic
      ]
  -- Conditioning (task @continuous-recursive-gate-witness-failure@): the arms
  -- of an @if@ see every random variable its condition reads at that
  -- variable's law /given the condition/ ('conditionEnv'/'conditionI'). Inside
  -- @let s = Normal in if s < 0.0 then x else y@, the @s@ that @x@ sees is the
  -- Normal's negative part -- a truncated law with a density and a CDF but no
  -- family, and no longer observation-determined on that arm. Binding it at
  -- the standalone (witnessed, PNormal) law let the family closure type
  -- @s + Normal@ in an arm as PNormal and admit a program no engine compiles
  -- (the set-witness refusal "draws fresh randomness", reached from `generate`
  -- too because the refusal is eager).
  , testGroup "conditioning: an if's arms see the gated variable's truncated law"
      [ testCase "the arm occurrence of the gated variable has no family" $
          -- path: Apply [0] -> Lambda [0] -> IfThenElse [1] = the then-arm @s@.
          assertEqual "" Integrate $
            pTypeAt "main" [0, 0, 1] "main = draw s = Normal in if s < 0.0 then s else 0.0"
      , testCase "the condition's own occurrence keeps the standalone law" $
          -- path: ... IfThenElse [0] = the condition, [0] = its left operand @s@.
          assertEqual "" PNormal $
            pTypeAt "main" [0, 0, 0, 0] "main = draw s = Normal in if s < 0.0 then s else 0.0"
      , testCase "returning the gated variable keeps its capability (Integrate)" $
          assertEqual "" Integrate $
            mainPType "main = draw s = Normal in if s < 0.0 then 0.0 else s"
      , testCase "an affine image of the gated variable keeps its capability" $
          assertEqual "" Integrate $
            mainPType "main = draw s = Normal in if s < 0.0 then s + 1.0 else 0.0"
      , testCase "a gated variable combined with a fresh draw is Bottom" $
          -- The truncated law is no Normal, so it has no affine form;
          -- the floor sees two infinite-support latents and drops the density.
          assertEqual "" Bottom $
            mainPType "main = draw s = Normal in if s < 0.0 then s + Normal else 0.0"
      , testCase "the gate is keyed on the condition, not the spelling: f s" $
          assertEqual "" Bottom $
            mainPType "isNeg x = x < 0.0\n\
                      \main = draw s = Normal in if isNeg s then s + Normal else 0.0"
      , testCase "a deterministic condition conditions nothing" $
          -- The control: same arms, a Dirac condition -- the family survives.
          assertEqual "" PNormal $
            mainPType "main = draw s = Normal in if 0.1 < 0.5 then s + 1.0 else s"
      , testCase "a variable the condition does not read is untouched" $ do
          -- @c@ is conditioned in the arms, @s@ is not: @s + 1.0@ stays a witnessed
          -- PNormal image on each arm; only the random-condition mixture drops it.
          -- @s@ is witnessed by the tuple's first field: with the mixture as the
          -- only reader, no engine would apply to its binding, and the let rule
          -- would bind it sample-only before conditioning is reached.
          let src = "main = draw s = Normal in (s, draw c = Uniform in \
                    \if c < 0.5 then s + 1.0 else s)"
          assertEqual "the mixture" Integrate (pTypeAt "main" [0, 0, 1, 0, 0] src)
          assertEqual "an arm" PNormal (pTypeAt "main" [0, 0, 1, 0, 0, 1] src)
      , testCase "three manually unrolled gated steps are Bottom" $
          assertEqual "" Bottom $
            mainPType "main = draw s1 = 3.0 + Normal in if s1 < 0.0 then 0.0 else \
                      \draw s2 = s1 + Normal in if s2 < 0.0 then 0.0 else \
                      \draw s3 = s2 + Normal in if s3 < 0.0 then 0.0 else s3"
      , testCase "a self-recursive gated walk is Bottom at the declaration and the call" $ do
          assertEqual "walk" Bottom $ rootPTypeOf "walk" recursiveWalkSrc
          assertEqual "main" Bottom $ mainPType recursiveWalkSrc
      , testCase "a curried two-parameter function node carries its final body's pType" $ do
          -- 'projectNode', not 'projectI', on the Lambda rule: the outer lambda of
          -- @sim s k@ used to read Deterministic (the inner lambda's Dirac closure),
          -- which is what IRCompiler's variant gate consults -- so it compiled a
          -- probability function for a Bottom body and crashed inside it.
          assertEqual "sim" Bottom $ rootPTypeOf "sim" curriedWalkSrc
          assertEqual "main" Bottom $ mainPType curriedWalkSrc
      , testCase "a curried two-parameter function with a tractable body reads that body's pType" $
          assertEqual "" Integrate $
            rootPTypeOf "shift" "shift a b = Uniform + a + b\nmain = shift 1.0 2.0"
      ]
  , testGroup "ground rules vs PInfer2 parity"
      [ testCase "Normal is PNormal" $
          assertEqual "" PNormal (mainPType "main = Normal")
      , testCase "Uniform is Integrate" $
          assertEqual "" Integrate (mainPType "main = Uniform")
      , testCase "a constant is Deterministic" $
          assertEqual "" Deterministic (mainPType "main = 1.0")
      , testCase "affine shift of a Normal stays PNormal" $
          assertEqual "" PNormal (mainPType "main = Normal + 1.0")
      , testCase "scale of a Normal stays PNormal" $
          assertEqual "" PNormal (mainPType "main = 2.0 * Normal")
      , testCase "exp of a Normal is LogNormal" $
          assertEqual "" PLogNormal (mainPType "main = exp(Normal)")
      -- An injf identity is its operand, family and all (task
      -- rewrite-integration-injf-identity-drops-lognormal-ptype): plus and
      -- neg have no log-normal closure, so each read alone floored to
      -- Integrate.
      , testCase "a LogNormal plus a literal zero stays LogNormal" $ do
          assertEqual "" PLogNormal (mainPType "main = exp(Normal) + 0.0")
          assertEqual "" PLogNormal (mainPType "main = 0.0 + exp(Normal)")
          assertEqual "" PLogNormal (mainPType "main = draw z = 0.0 in exp(Normal) + z")
      , testCase "a doubly negated LogNormal stays LogNormal, zeros between" $ do
          assertEqual "" PLogNormal (mainPType "main = - (- (exp(Normal)))")
          assertEqual "" PLogNormal (mainPType "main = 0.0 + (- (0.0 + (- (exp(Normal)))))")
      , testCase "a LogNormal plus a nonzero constant, or negated once, is not LogNormal" $ do
          assertEqual "" Integrate (mainPType "main = exp(Normal) + 1.0")
          assertEqual "" Integrate (mainPType "main = - (exp(Normal))")
      -- dev's spellings of the same cases (ef292b3, the twin fix of the same task)
      , testCase "an arithmetic identity over a LogNormal stays LogNormal" $
          -- Task rewrite-integration-injf-identity-drops-lognormal-ptype: the
          -- generic floor dropped the family at plus/neg, so the rewrite
          -- sweep's e + 0.0 and 0.0 - (0.0 - e) turned PLogNormal into Integrate.
          mapM_ (\src -> assertEqual src PLogNormal (mainPType src))
            [ "main = exp(Normal) + 0.0", "main = 0.0 + exp(Normal)"
            , "main = 0.0 + (- (0.0 + (- exp(Normal))))", "main = - (- exp(Normal))" ]
      , testCase "a nonzero shift or a single negation of a LogNormal is not LogNormal" $
          mapM_ (\src -> assertEqual src Integrate (mainPType src))
            [ "main = exp(Normal) + 1.0", "main = - exp(Normal)" ]
      , testCase "sum of two continuous laws has no closed density (Bottom)" $
          -- Only sampling survives two infinite-support operands
          -- ('marginalize'), matching PInfer2's resolvePlusCons.
          assertEqual "" Bottom (mainPType "main = Uniform + Normal")
      , testCase "an if-mixture with one continuous branch is not finite (Bottom)" $
          -- Regression, task @modality-mixture-fin-joins-not-meets@: 'meetI'
          -- used to combine branch grounds with plain 'meetGround', whose 'Fin'
          -- axis computes the /lattice/ meet (bottom = 'Finite') rather than
          -- "finite iff both branches are". A mixture of a point mass (1.0,
          -- Finite) and a continuous 'Uniform' (Infinite) was thus wrongly
          -- typed 'Finite', which fed 'marginalize''s 'keepD' guard on the
          -- surrounding @+ Normal@ and manufactured a closed density that
          -- doesn't exist -- IRCompiler had no equation for it and hit its
          -- "found no way to convert to IR" catch-all. This mixture must type
          -- exactly like its un-mixed sibling above: 'Bottom' (sampling-only),
          -- not a crash.
          assertEqual "" Bottom
            (mainPType "main = (if Uniform < 0.5 then 1.0 else Uniform) + Normal")
      , testCase "a list holding a continuous element is not finite (Bottom)" $
          -- Regression, task @toirinference-fallthrough-throws@: the same
          -- meet-vs-join 'Fin' error as the case above, one rule over. 'outerI'
          -- summarised a composite value's parts ('IProd'/'ISum'/'IRec') with
          -- 'meetGround', whose 'Fin' answers 'Finite' as soon as /either/ part
          -- is -- but a composite's support is the product of its parts', finite
          -- only if all are. @[Uniform]@ is a 'Cons' of a continuous head and a
          -- (finite) constant tail, so it typed finite-support, @head@ passed
          -- that through the generic floor, and @Normal + head [Uniform]@ --
          -- which is just @Normal + Uniform@ -- got a closed density from
          -- 'keepD' that IRCompiler has no equation for ("found no way to
          -- convert to IR"). It must type like @Uniform + Normal@: 'Bottom'.
          assertEqual "" Bottom (mainPTypePartial "main = Normal + head([Uniform])")
      , testCase "the fuzz repro: a projection out of a list of tuples is Bottom" $
          -- The shrunk typed-fuzz draw the task was filed from (pinned until
          -- now as known-issues/toIRInferenceFallthroughNormalPlusProjection).
          -- The value *is* the constant, but the engine sees @fst (head ...)@
          -- only through the list's outer summary, which carries the
          -- @[Uniform]@ sibling -- recovering it is design
          -- @modality-tuple-projection@'s territory, not this fix's. Declining
          -- (generate-only) is the honest answer until then.
          assertEqual "" Bottom
            (mainPTypePartial "main = Normal + fst (head [(-4.159874869840349, [Uniform])])")
      , testCase "a list of finite parts stays finite (Integrate)" $
          -- The control for the two cases above: joining the parts' 'Fin'
          -- must keep a composite finite when every part is, so a finite
          -- mixture reached through @head@ still convolves with a Normal.
          assertEqual "" Integrate
            (mainPTypePartial "main = head([if Uniform < 0.5 then 1.0 else 2.0, 3.0]) + Normal")
      , testCase "a finite mixture plus a Normal keeps its closed density (Integrate)" $
          -- Task @marginalize-keepd-overclaims-density-for-generic-plus-mult@.
          -- The counterpart to the case above, and the reason that one is about
          -- 'Fin' rather than about 'keepD': here BOTH branches of the `if` are
          -- genuinely finite, so the mixture really is a finite set of point
          -- masses and 'marginalize''s 'keepD' guard is mathematically right --
          -- a finite mixture convolved with a Normal has a closed-form density
          -- (a k-term Gaussian mixture). This used to type 'Integrate' and then
          -- crash in IRCompiler, which had no equation to build it; the fix was
          -- to add that equation (the mixed enumerate-and-shift convolution),
          -- NOT to retract the typing claim. Pinned here so a future narrowing
          -- of 'keepD' cannot silently downgrade this to 'Bottom' and quietly
          -- lose a density the compiler can actually produce -- the numbers it
          -- produces are pinned by test/cases/distributions/mixtureFinitePlusNormal.
          assertEqual "" Integrate
            (mainPType "main = exp(if Uniform < 0.5 then 1.0 else 2.0) + Normal")
      , testCase "a finite mixture times a LogNormal keeps its closed density (Integrate)" $
          -- Same shape one operator over, and the case whose change of
          -- variables is non-trivial: `mult`'s inverse carries a 1/e Jacobian
          -- (test/cases/distributions/mixtureFiniteTimesLogNormal pins the values, and
          -- test/cases/distributions/mixtureFiniteNegTimesNormal the negative-scale CDF flip).
          assertEqual "" Integrate
            (mainPType "main = (if Uniform < 0.5 then 1.0 else 2.0) * exp(Normal)")
      , testCase "comparison against a Bottom operand is Bottom, not Integrate" $
          -- Regression (found by TestFuzz's typed generator, 2026-07-20):
          -- 'compareGround's "both integral-ready" branch used to accept the
          -- right operand's degenerate {S,I} ground (the IntegralOnly state
          -- 'marginalize' then gave @Uniform + Normal@) via a
          -- reflexive 'leqCap IntegralOnly IntegralOnly' check that is
          -- trivially true, wrongly promoting the comparison to 'Integrate'
          -- (a claimed-but-nonexistent closed-form CDF) instead of 'Bottom'.
          -- IRCompiler then crashed with "found no way to convert to IR" on
          -- this exact shape trying to honor the bogus 'Integrate' claim.
          assertEqual "" Bottom
            (mainPType "main = 2.0 * Normal > Uniform + Normal")
      , testCase "a comparison of two CDF-owning operands is Bottom, not Integrate" $
          -- Regression, task
          -- @ircompiler-integrate-comparison-no-conversion-crash@ (found by
          -- TestFuzz's typed generator, minimized 2026-09-02): both operands
          -- here are honest 'DensInt' -- 'Uniform' and an 'exp' of one -- so
          -- 'compareGround's old "both integral-ready" branch admitted the pair
          -- and typed the comparison 'Integrate'. But owning a CDF each says
          -- nothing about the law of the *difference*, which is what a
          -- comparison needs; IRCompiler has no equation for this pair and
          -- crashed with "found no way to convert to IR" honoring the claim.
          -- Sampling-only ('Bottom') is the sound answer: the program keeps its
          -- generate function and a probability query is declined by name.
          assertEqual "" Bottom
            (mainPType "main = Uniform > exp(Uniform)")
      , testCase "a comparison of two Uniforms is Bottom" $
          assertEqual "" Bottom (mainPType "main = Uniform > Uniform")
      , testCase "a Normal-vs-non-Normal comparison is Bottom" $
          -- The Gaussian-difference closed form needs *both* sides Gaussian;
          -- one Gaussian side buys nothing on its own.
          assertEqual "" Bottom (mainPType "main = Normal > Uniform")
      , testCase "a comparison of two LogNormals is Bottom" $
          -- Equal families is not the test -- 'FamNormal' is. The difference of
          -- two log-normals has no closed form and IRCompiler has no equation
          -- for the pair.
          assertEqual "" Bottom (mainPType "main = exp(Normal) > exp(Normal)")
      , testCase "the Gaussian-difference comparison stays Integrate" $
          -- The one genuinely closed-form two-random-operand comparison
          -- ('normalDiffComparison'). Guards the narrowing above against
          -- over-refusing.
          assertEqual "" Integrate (mainPType "main = Normal > Normal")
      , testCase "a comparison against a deterministic bound stays Integrate" $
          -- The fixed-bound equation: the random side's own CDF at the bound.
          assertEqual "" Integrate (mainPType "main = Uniform > 0.5")
      , testCase "a comparison against a deterministic bound is symmetric" $
          assertEqual "" Integrate (mainPType "main = 0.5 < Normal")
      , testCase "a comparison of two constants is Deterministic" $
          assertEqual "" Deterministic (mainPType "main = 1.0 > 2.0")
      , testCase "a comparison of two enumerable operands stays Integrate" $
          -- The forward-only |L|x|R| grid. Both operands are TFloat but carry a
          -- 'DiscreteValues' domain, which is what the grid loops -- so this is
          -- the case 'compareGround' reads the operand tags for rather than
          -- keying off 'gFin'. Also doubles as task
          -- @modality-mixture-fin-joins-not-meets@'s acceptance criterion 2: a
          -- mixture of two *genuinely* finite branches on each side must stay
          -- 'Integrate', guarding the fix above (join, not meet, on 'Fin')
          -- against over-refusing.
          assertEqual "" Integrate $
            mainPType
              "main = (if Uniform < 0.5 then 1.0 else 2.0) > (if Uniform < 0.3 then 1.5 else 0.5)"
      , testCase "a function node carries its body pType (IRCompiler contract)" $
          -- Milestone 5: a function-typed node projects to its /body/ pType, not
          -- the lossy outer-closure 'Deterministic'. @IRCompiler@ selects
          -- prob/integrate codegen off this annotation (a top-level function's
          -- root node is its binding), so @main x = x + Uniform@ must read
          -- 'Integrate'. The internal modality is still the closure (application
          -- β-reduces); only the flat annotation changed. See
          -- @modality-cutover-delete-pinfer2@.
          assertEqual "" Integrate (mainPType "main x = x + Uniform")
      ]
  , testGroup "finiteness (decision C) keeps enumerable combinations tractable"
      [ testCase "sum of two enumerable neural Ints is Integrate, not Bottom" $
          -- main is a 2-arg function; the ++ body sits two lambdas deep, so we
          -- read it at path [0,0] rather than the (now body-typed) root node.
          assertEqual "" Integrate $
            pTypeAt "main" [0,0]
              "neural readMNist :: (Symbol -> Int) of [0,1,2,3,4,5,6,7,8,9]\n\
              \main a b = readMNist(a) ++ readMNist(b)"
        -- Task finiteness-single-producer: 'Fin = Finite' means an enumerable
        -- domain (a DiscreteValues tag) and nothing else. Both operands of
        -- this @&&@ are Bools, structurally finite, but neither carries a tag
        -- (an @isLeft@ of a random Either), so no IRCompiler equation can
        -- enumerate them. Finite-by-type let 'marginalize''s keepD promise a
        -- density here, and the probability variant was then refused with
        -- "found no way to convert to IR". (The repro was their @&&@, which
        -- now takes its @if@ spelling's rule, below; @==@ still has none.)
      , testCase "a combination of untagged finite-typed Bools has no closed density (Bottom)" $
          assertEqual "" Bottom $ mainPType
            "main = isLeft (if Uniform < 0.5 then left Normal else right 1.0) == isLeft (if Uniform < 0.3 then left Normal else right 2.0)"
        -- A connective of the same two is @if a then b else False@, which IRCompiler
        -- compiles that way (task connective-over-record-with-continuous-field-refused).
      , testCase "a connective of untagged random Bools takes the if rule (Integrate)" $
          assertEqual "" Integrate $ mainPType
            "main = isLeft (if Uniform < 0.5 then left Normal else right 1.0) && isLeft (if Uniform < 0.3 then left Normal else right 2.0)"
        -- ... while a random condition needs no finiteness fact at all: the
        -- if equation weights each arm by p(cond) and its complement and never
        -- enumerates the condition ('mixtureGround'). The same untagged Bool
        -- as a condition keeps the mixture tractable.
      , testCase "an untagged random Bool condition keeps the if tractable (Integrate)" $
          assertEqual "" Integrate $ mainPType
            "main = if isLeft (if Uniform < 0.5 then left Normal else right 1.0) then 1.0 else Normal"
      , testCase "a samplable-only condition leaves the if sample-only (Bottom)" $
          assertEqual "" Bottom $ mainPType
            "main = if Uniform + Normal < Uniform then 1.0 else 2.0"
      ]

  -- Milestone 6 (task @modality-mrec-msum-validation@): the structured-modality
  -- cases — the sum eliminator ('ISum') and the recursive-ADT summary ('IRec') —
  -- have no @PInfer2@ baseline, so the diff harness could not cover them. These
  -- groups pin hand-verified modalities on them. Every expectation here is the
  -- *sound* answer; where the engine is also *imprecise* (a continuous law floored
  -- to 'Integrate' instead of a recovered 'PNormal') the case carries a comment
  -- saying so and points at the resolution. Verified against the engine, not
  -- guessed.
  , testGroup "MSum validation: the sum eliminator (case/if over Either)"
      [ testCase "let-bound Either destructure idiom is Integrate" $
          -- The forward-chaining-either-let regression program. The tag is a
          -- random Bernoulli (Uniform < 0.5), so the eliminator marginalises a
          -- continuous mixture of @Normal@ and @0.0@ → 'Integrate'. This milestone
          -- only confirms the MSum eliminator's modality; the bug's own fix
          -- compiles the idiom in @IRCompiler@ and is not owned here.
          assertEqual "" Integrate $
            mainPType "main = draw e = if Uniform < 0.5 then left Normal else right 0.0 \
                      \in if isLeft e then fromLeft e else fromRight e"
      , testCase "both branches continuous: Integrate" $
          assertEqual "" Integrate $
            mainPType "main = if Uniform < 0.5 then left Normal else right Uniform"
      , testCase "Either container drops the scalar family: fromLeft of a Normal is Integrate" $
          -- @left (Normal+1.0)@ builds an 'Either', not a bare 'TFloat', so
          -- 'gateScalarFamily' drops 'FamNormal' (mirrors @PInfer2.degradeNormal@
          -- for containers). The eliminator therefore yields 'Integrate', never
          -- 'PNormal' — the value's outer law is not a scalar Gaussian.
          assertEqual "" Integrate $
            mainPType "main = fromLeft (left (Normal + 1.0))"
      , testCase "deterministic-tag Either selection still drops family (Integrate)" $
          -- Contrast with the scalar det-tag selection two groups up
          -- (@if 0.1 < 0.5 then Normal else Normal + 1.0@ → 'PNormal'): there the
          -- branches are bare Gaussians and the family survives the meet. Here the
          -- same deterministic tag selects between two *Either* values, and the
          -- container gate has already stripped each branch's family, so the meet
          -- is family-free → 'Integrate'. Pins the scalar-vs-container boundary.
          assertEqual "" Integrate $
            mainPType "main = if 0.1 < 0.5 then left Normal else right Normal"
      ]
  , testGroup "MRec validation: the recursive-ADT summary"
      [ testCase "deterministic recursive-ADT access stays Deterministic" $
          -- A 'Cont'/'Empty' list of constants, destructured by @hd . tl@. The
          -- 'IRec' structural summary carries the deterministic content through
          -- without over-degrading — the honest 'Deterministic'.
          assertEqual "" Deterministic $
            mainPTypePartial "data Lst = Cont hd::Float, tl::Lst | Empty\n\
                      \main = hd (tl (Cont 0.3 (Cont 0.2 Empty)))"
      , testCase "recursive list of Normals is Integrate (family drops through MRec)" $
          -- @gaussList@: a coin-terminated recursive list each of whose elements is
          -- a 'Normal'. Sound but imprecise: the greatest-fixpoint summary meets
          -- the @[]@ base case ('Deterministic', FamNone) with the @Normal : rest@
          -- case, and the meet drops the family to 'FamNone' → 'Integrate' rather
          -- than a per-element 'PNormal'. This is the deferred MRec family-precision
          -- wrinkle (design §9 / §10): the principled fix is the totality axis
          -- [[modality-totality-axis]], because an unbounded-depth recursion is a
          -- depth-mixture, not a single Gaussian. (The design's @addNoise n@ example
          -- is not even well-typed here — integer @n - 1@ fails RInfer — so this is
          -- the realisable stand-in for the MRec family case.)
          assertEqual "" Integrate $
            mainPType "main = if Uniform > 0.5 then [] else Normal : main"
      , testCase "single-element recursive ADT carrying a Normal is Integrate" $
          -- Even with no actual recursion taken, the recursive *type* forces the
          -- 'IRec' summary, whose fixpoint meets in the @Empty@ base case and drops
          -- the family. Same wrinkle as @gaussList@, isolated to one element.
          assertEqual "" Integrate $
            mainPType "data Lst = Cont hd::Float, tl::Lst | Empty\n\
                      \main = hd (Cont (Normal + 1.0) Empty)"
      ]
  , testGroup "MProd boundary: tuple accessors recover family, user-ADT accessors do not"
      [ testCase "tuple fst recovers the per-component Gaussian (PNormal)" $
          -- The 'IProd' built by a tuple literal keeps each component's family, and
          -- @fst@/@snd@ have dedicated 'projFst'/'projSnd' projections, so the
          -- component's 'PNormal' survives.
          assertEqual "" PNormal $
            mainPType "main = fst (Normal + 1.0, Uniform)"
      , testCase "user-ADT field accessor does NOT recover the field family (Integrate)" $
          -- A user-ADT accessor (@x@ on @data P = P x::Float, y::Float@) is a plain
          -- 'InjF' with no 'projFst'/'projSnd' special-case, so it marginalises the
          -- whole 'IProd' (family already dropped by 'outerI') → 'Integrate'. Pins
          -- the boundary: only the built-in tuple accessors recover a field family
          -- today; user-ADT accessors are the imprecise (but sound) case.
          assertEqual "" Integrate $
            mainPType "data P = P x::Float, y::Float\n\
                      \main = x (P (Normal + 1.0) Uniform)"
      ]

  -- Witnessed inference, milestone 2 (design @modality-witnessed-inference@):
  -- the engine consults FC's observation-seeded witnessed-binding verdict
  -- ('isWitnessedLambda') for every random let binding. A witnessed binding is
  -- Exact FOR MARGINALIZATION in the body (recovering it from the observation is
  -- free) while its standalone law — family, density, counted once at its own
  -- slot — is untouched. These cases were the milestone-1 characterization group
  -- (pinned 'Bottom' as a known limitation); they flipped to the recovered
  -- capability when the type-level rule landed.
  --
  -- Milestone 3 (the conditional-probability fold @p_D(x*)·|J|·p(body|x=x*)@)
  -- landed via the ExpressiveNeurals merge: the IRCompiler's body-factor
  -- folding in the Apply arm is exactly that fold, and the body is re-typed
  -- deterministic-given-the-recovered-variable for dispatch (reinferRecovered).
  -- Milestone 4's end-to-end pinning lives in @test/cases/@:
  -- letWitnessedSharedLatent(Mult), letTwoUniformIndirect. The same-latent
  -- shape @(x, x+x)@ compiles (to p_x·indicator, dim 1, at parity with
  -- ExpressiveNeurals) but is NOT corpus-pinned: its degenerate support makes
  -- the joint-density convention ambiguous — warn-correlated-slots territory.
  , testGroup "witnessed inference (M2): FC-witnessed bindings lift the marginalize floor"
      [ testCase "witness (additive): shared-latent tuple recovers Integrate" $
          -- x recovered from fst, then u2 = y - x from snd (Jacobian 1): the
          -- joint p(x)·p(y-x) is a full density, dim 2.
          assertEqual "" Integrate $
            mainPType "main = draw x = Uniform in draw y = x + Uniform in (x, y)"
      , testCase "witness (multiplicative): shared-latent tuple recovers Integrate" $
          -- Same shape with @mult@: u2 = y / x (Jacobian 1/|x|) — the recovery
          -- is not specific to @plus@.
          assertEqual "" Integrate $
            mainPType "main = draw x = Uniform in draw y = x * Uniform in (x, y)"
      , testCase "direct witness without the intermediate let" $
          -- The same recovery with the combination inline in the observed slot.
          assertEqual "" Integrate $
            mainPType "main = draw x = Uniform in (x, x + Uniform)"
      , testCase "family preservation: draw x = Normal in x stays PNormal" $
          -- The once-counting rule binds x witnessed WITHOUT erasing its
          -- standalone law — the naive Exact binding would regress this to
          -- Deterministic (or, via meet with the rhs, to Integrate).
          assertEqual "" PNormal $
            mainPType "main = draw x = Normal in x"
      , testCase "family survives a witnessed affine combination" $
          -- x + 1.0 is a deterministic image of the witnessed x: still
          -- witnessed downstream, and tryNormalClosure keeps the family.
          assertEqual "" PNormal $
            mainPType "main = draw x = Normal in x + 1.0"
      ]

  -- Permanent soundness guards. Unlike the characterization group above, these MUST
  -- stay 'Bottom' FOREVER — including after [[modality-witnessed-inference]] lands.
  -- They are genuine convolutions / multi-residual-latent combinations that need
  -- the in-house quadrature the language disclaims (design decision B): no single
  -- sibling is observed that would witness the residual randomness away. They mark
  -- the boundary the witnessed-inference fix must NOT cross. (@Uniform + Normal@ as
  -- a bare sum is already pinned in the "ground rules vs PInfer2 parity" group.)
  , testGroup "continuous convolutions stay Bottom (permanent soundness guards)"
      [ testCase "y-only: x unobserved, so x + Uniform is a real convolution" $
          -- The discriminator vs the additive witness: FC's @isInvertibleLambda@ for
          -- the @x@-binding is False here (x is not observed) but True in the witness.
          assertEqual "" Bottom $
            mainPType "main = draw x = Uniform in draw y = x + Uniform in y"
      , testCase "let-bound sum of two continuous laws" $
          assertEqual "" Bottom (mainPType "main = draw z = Uniform + Normal in z")
      , testCase "product of two unobserved continuous laws" $
          assertEqual "" Bottom (mainPType "main = Uniform * Uniform")
      , testCase "product of two continuous laws: outer ground is SampleOnly, \
                 \generate-only compile" $ do
          -- Task @marginalize-keepi-overclaims-integral-for-generic-mult@:
          -- 'marginalize''s keepI granted 'CanIntegrate' to two Infinite-support
          -- operands with no finiteness condition, so this node's raw ground was
          -- 'IntegralOnly' -- a CDF claim nothing backs. 'projectGround' hid it
          -- (both floor to Bottom), but a raw ground flows into enclosing
          -- 'marginalize'/'joinGround' calls before any projection, so the raw
          -- ground itself is pinned here.
          let src = "main = Uniform * Uniform"
              prog = either (error . show) id (tryParseProgram "<test>" src)
              (chained, grounds) = srcOuterGrounds "<test>" prog
              rootCn = maybe (error "no main") (chainName . getTypeInfo)
                         (lookup "main" (functions chained))
          assertEqual "main's outer ground" (Just SampleOnly) (gCap <$> lookup rootCn grounds)
          assertEqual "no partial set anywhere" []
            [ (cn, gCap g) | (cn, g) <- grounds, gCap g `elem` [DensityOnly, IntegralOnly] ]
          case compile defaultCompilerConfig prog of
            Left e -> assertFailure ("compile failed: " ++ show e)
            Right (CheckedEnv (IREnv gs _ _)) -> case [ g | g <- gs, groupName g == "main" ] of
              [g] -> do
                assertBool "generate is compiled" (isJust (genFun g))
                assertBool "no probability function" (isNothing (probFun g))
                assertBool "no integrate function" (isNothing (integFun g))
              _ -> assertFailure "expected exactly one 'main' group"
      , testCase "a convolution component floors the whole tuple" $
          assertEqual "" Bottom (mainPType "main = (Uniform + Normal, Uniform)")
      , testCase "two residual latents in one observed slot cannot both be witnessed" $
          -- Adjacent to the recoverable witness but MUST stay Bottom: observing the
          -- second slot gives one equation for two fresh draws (u2, u3). The
          -- @marginalize@ floor self-enforces this even once @x@ is witnessed — the
          -- key guard that the witnessed-inference fix promotes ONLY single-residual
          -- recoveries, never a genuine multi-latent convolution.
          assertEqual "" Bottom $
            mainPType "main = draw x = Uniform in (x, x + Uniform + Uniform)"
      ]

  -- Task @modality-param-ptype-exponential@: the annotation on a lambda-bound
  -- parameter occurrence is the ONLY pType that consults the top-level summary
  -- environment, so it is the first thing to demand the declaration fixpoint.
  -- While that fixpoint was iterated globally, its convergence test compared
  -- two 'IArr' transfers pointwise over the ground input lattice, recursing
  -- through the whole curried arrow spine -- |reprInputs|^n re-inferences of
  -- the body for an n-ary function, ~6x per added parameter (58s at n=8 for a
  -- program with no recursion at all). Staging the fixpoint over the call
  -- graph's SCCs means a non-recursive declaration is inferred once with no
  -- convergence test. Nothing in the compiler forces these annotations today,
  -- so only a direct test catches a re-regression.
  , testGroup "parameter pType is not exponential in the parameter count"
      [ testCase "10-parameter neural chain: every parameter pType forced" $ do
          let n     = 10
              prog  = typeProg (curriedNeuralChain n)
              pts   = [ pType (getTypeInfo e)
                      | e@(Expr _ (Var v)) <- allNodes prog, take 1 v == "s" ]
          -- Ten seconds is ~3 orders of magnitude above the fixed cost and two
          -- below the pre-fix n=10 blow-up, so it discriminates without being
          -- flaky on a loaded machine.
          r <- timeout (10 * 1000000) (evaluate (length (show pts)))
          case r of
            Nothing -> assertFailure
              ("forcing the " ++ show n ++ " parameter pTypes did not finish in 10s \
               \-- the declaration fixpoint is tabulating the curried transfer again")
            Just _  -> do
              assertEqual "one occurrence per parameter" n (length pts)
              -- A parameter is Deterministic inside the body it is bound in:
              -- the value is fixed by whatever the caller enumerates it into.
              assertEqual "" (replicate n Deterministic) pts
      ]

  -- Task @modality-dead-exports-and-partial-set-check@ (review decision:
  -- restore the invariant, not delete the dead exports). The design
  -- (@modality-typesystem-port@ §6/§7) claims the partial capability sets
  -- {S,D}/{S,I} ('DensityOnly'/'IntegralOnly') never occur across the corpus --
  -- 'projectGround' floors them to 'Bottom' unconditionally, so the claim is a
  -- fail-safe rather than a soundness requirement, but nothing has monitored it
  -- since the milestone-4 diff harness that fed 'perNodeOuterGrounds' was
  -- deleted at the milestone-5 cutover. This gives 'perNodeOuterGrounds'/'toMod'
  -- a real consumer again and re-establishes the early-warning net: a future
  -- program that reaches a partial ground here fails this test instead of
  -- silently losing precision to the floor (surfacing only as an unexplained
  -- 'Bottom' where 'Integrate' was expected).
  --
  -- Two programs once broke the claim, 'test/cases/let-bindings/
  -- deadBindingIntractable.ppl' and 'deadParamIntractable.ppl' (a dead
  -- @Uniform * Uniform@ binding), along with the operand of
  -- 'test/cases/distributions/collapseProduct.ppl' (a product of two
  -- continuous draws). Each was 'marginalize''s @keepI@ granting an integral to
  -- two Infinite-support operands; with that guard fixed (task
  -- @marginalize-keepi-overclaims-integral-for-generic-mult@) they type
  -- 'SampleOnly' and the sweep holds with no exceptions.
  , corpusPartialSet

  -- Task @modality-arrow-apply-crashes@: the arrow-space probe table of
  -- investigation @modality-function-space-test-coverage@, pinned at the type
  -- level. The engine's verdict was already correct on every row -- what was
  -- broken was downstream, in 'SPLL.IRCompiler' -- so these assertions are the
  -- half of the regression net that guards the *verdict* while the
  -- @test/cases/higher-order/arrowApply*@ corpus pairs guard the compiled answer. Row 7
  -- (@\x -> x + x@) was once a refusal; affine marginalisation now answers it
  -- (corpus @higher-order/arrowApplySelfSum@).
  --
  -- The rows after the eight are the 2026-10-08 rerun's probes (same
  -- investigation): function values reaching an application through a named
  -- higher-order function, a function-returning function, and a let-bound or
  -- draw-gated random choice. Every verdict is sound; where the compiled
  -- answer is not yet there, the comment names the open ticket and its
  -- known-issues pin.
  , testGroup "arrow space: a function value reaching an application"
      [ testCase "row 1: a named function applied to a Normal is PNormal" $
          assertEqual "" PNormal $
            mainPType "f x = x + 1.0\nmain = f Normal"
      , testCase "row 2: a curried call with the Normal first is PNormal" $
          assertEqual "" PNormal $
            mainPType "add x y = x + y\nmain = (add Normal) 1.0"
      , testCase "row 3: a lambda literal passed as an argument is PNormal" $
          assertEqual "" PNormal $
            mainPType "main = (\\f -> f Normal) (\\x -> x + 1.0)"
      , testCase "row 4: a lambda projected out of a tuple is PNormal" $
          assertEqual "" PNormal $
            mainPType "main = draw p = (\\x -> x + 1.0, 2.0) in (fst p) Normal"
      , testCase "row 5: a lambda taken from a list is PNormal" $
          assertEqual "" PNormal $
            mainPTypePartial "main = (head [\\x -> x + 1.0]) Normal"
      , testCase "row 6: a deterministically selected lambda is PNormal" $
          assertEqual "" PNormal $
            mainPType "main = (if 0.1 < 0.5 then (\\x -> x + 1.0) else (\\x -> x * 2.0)) Normal"
      , testCase "row 7: the affine-in-itself argument is still PNormal" $
          -- The family layer is right that 2X of a Gaussian is Gaussian, and
          -- IRCompiler's affine marginalisation now realises it (corpus
          -- higher-order/arrowApplySelfSum).
          assertEqual "" PNormal $
            mainPType "main = (\\x -> x + x) Normal"
      , testCase "row 8: a randomly selected function value is Integrate" $
          -- The correct ceiling: the mixture of two deterministic results is
          -- measurable but carries no family.
          assertEqual "" Integrate $
            mainPType "main = (if Uniform < 0.5 then (\\x -> x + 1.0) else (\\x -> x * 2.0)) 3.0"
      , testCase "a named higher-order function applying its argument is PNormal" $
          -- and IRCompiler answers it (corpus higher-order/namedHofForwardsRandomArg,
          -- task binding-resolver-one-application-rule)
          assertEqual "" PNormal $
            mainPType "app f x = f x\nmain = app (\\x -> x + 1.0) Normal"
      , testCase "twice applied to a Normal is PNormal" $
          assertEqual "" PNormal $
            mainPType "twice f x = f (f x)\nmain = twice (\\y -> y + 1.0) Normal"
      , testCase "compose applied to a Normal is PNormal" $
          assertEqual "" PNormal $
            mainPType "compose f g z = f (g z)\nmain = compose (\\a -> a * 2.0) (\\b -> b + 1.0) Normal"
      , testCase "a random function passed to a named higher-order function is Integrate" $
          -- Compiled and answered: corpus higher-order/namedHofRandomFunctionArg
          -- (task named-hof-random-function-argument-miscompiled)
          assertEqual "" Integrate $
            mainPType "app f x = f x\nmain = app (if Uniform < 0.5 then (\\x -> x + 1.0) else (\\x -> x * 2.0)) 3.0"
      , testCase "a random function passed as the only argument is Integrate" $
          assertEqual "" Integrate $
            mainPType "app f = f 3.0\nmain = app (if Uniform < 0.5 then (\\x -> x + 1.0) else (\\x -> x * 2.0))"
      , testCase "a returned closure applied to a Normal is PNormal" $
          assertEqual "" PNormal $
            mainPType "shift a = \\x -> x + a\nmain = (shift 2.0) Normal"
      , testCase "a returned closure capturing a Normal is PNormal" $
          assertEqual "" PNormal $
            mainPType "shift a = \\x -> x + a\nmain = (shift Normal) 1.0"
      , testCase "a randomly selected function applied to a Normal is Integrate" $
          -- a two-Gaussian mixture: measurable, no family
          assertEqual "" Integrate $
            mainPType "main = (if Uniform < 0.5 then (\\x -> x + 1.0) else (\\x -> x * 2.0)) Normal"
      , testCase "a draw-gated function choice applied to a Normal is Integrate" $
          -- answers the mixture density since task enumerated-sum-over-density-body
          assertEqual "" Integrate $
            mainPType "main = draw b = Uniform < 0.5 in (if b then (\\x -> x + 1.0) else (\\x -> x * 2.0)) Normal"
      , testCase "a draw-bound random function applied to a Normal is Integrate" $
          -- the probability is refused by name: known-issues/drawBoundRandomFunctionRandomArg
          assertEqual "" Integrate $
            mainPType "main = draw f = (if Uniform < 0.5 then (\\x -> x + 1.0) else (\\x -> x * 2.0)) in f Normal"
      , testCase "a let-chained PNormal variable keeps the family" $
          -- The no-function-value reach of the same IRCompiler fallthrough
          -- (bug A, 2026-09-13): the verdict is right, the shortcut was not.
          assertEqual "" PNormal $
            mainPType "main = draw x = Normal in draw y = x + 1.0 in y"
      ]
  -- Task tensor-type-shaped-neural-inputs: a neural read keeps its
  -- Gaussian/enumerable verdict only when its input is a point -- Deterministic
  -- or witnessed on the path -- and is sample-only otherwise (verdict (a) of
  -- diffusion-models-wishlist, 2026-10-01). Before, the input's modality was
  -- discarded and `mu Normal` was typed PNormal: a silently wrong density.
  , testGroup "a neural read's verdict depends on its input being a point"
      [ testCase "a random, unwitnessed input makes the read Bottom" $
          assertEqual "" Bottom $
            mainPType "neural mu :: (Float -> Float)\nmain = mu Normal"
      , testCase "a draw the observation never recovers is not a point" $
          assertEqual "" Bottom $
            mainPType "neural mu :: (Float -> Float)\nmain = draw x = Normal in mu x"
      , testCase "a discrete read of a random input is Bottom too" $
          assertEqual "" Bottom $
            mainPType "neural c :: (Float -> Int) of [0, 1]\nmain = c Uniform"
      , testCase "a deterministic parameter keeps the Gaussian head" $
          assertEqual "" PNormal $
            mainPType "neural mu :: (Float -> Float)\nmain x = mu x"
      , testCase "a deterministic computed input keeps the Gaussian head" $
          assertEqual "" PNormal $
            mainPType "neural mu :: (Float -> Float)\nmain x = mu (x * 2.0 + 1.0)"
      , testCase "a tensor parameter keeps the Gaussian head" $
          assertEqual "" PNormal $
            mainPType "neural mu :: (Tensor[784] Float -> Float)\nmain img = mu img"
      , testCase "a witnessed input keeps the Gaussian head" $
          assertEqual "" PNormal $
            pTypeAt "main" [0, 0, 1] "neural mu :: (Float -> Float)\nmain = draw x = Normal in (x, mu x)"
      , testCase "a deterministic image of a witnessed input keeps the Gaussian head" $
          assertEqual "" PNormal $
            pTypeAt "main" [0, 0, 1] "neural mu :: (Float -> Float)\nmain = draw x = Normal in (x, mu (x * 2.0))"
      , testCase "a tuple of a witnessed and a deterministic input is a point" $
          -- the diffusion step's (x_t, t): its outer meet is not Exact, so the
          -- product is decided field by field
          assertEqual "" PNormal $
            pTypeAt "main" [0, 0, 1] "neural mu :: ((Float, Float) -> Float)\nmain = draw x = Normal in (x, mu (x, 1.0))"
      , testCase "a tuple with a random, unwitnessed field is not" $
          assertEqual "" Bottom $
            mainPType "neural mu :: ((Float, Float) -> Float)\nmain = mu (Normal, 1.0)"
      ]
  -- Law certificates (task law-certificate-preliminaries, design
  -- law-carrying-modality §A-§B): the justification each node's law carries.
  -- Nothing dispatches on these yet; they pin what later milestones consume.
  , testGroup "law certificates: the justification of a node's law"
      [ testCase "a constant is a Dirac with its value" $
          assertEqual "" "dirac 1.5" (justAt [] "main = 1.5")
      , testCase "a primitive is a leaf" $
          assertEqual "" "leaf Normal" (justAt [] "main = Normal")
      , testCase "a tuple of them is structured over their laws" $
          assertEqual "" "TCons(dirac 1.5, leaf Normal)" (justAt [] "main = (1.5, Normal)")
      , testCase "a draw-bound variable reads its binder's law" $
          -- the Var node of x, inside the tuple inside the draw's body
          assertEqual "" "leaf Uniform" (justAt [0, 0, 0] "main = draw x = Uniform in (x, 1.0)")
      , testCase "a draw-bound zero is a Dirac with its value" $
          assertEqual "" "dirac 0.0" (justAt [0, 0, 0] "main = draw z = 0.0 in z * Normal")
      , testCase "a literal zero factor makes the product a Dirac at zero" $
          assertEqual "" "dirac 0.0" (justAt [] "main = 0.0 * Normal")
      -- The zero rule reads the operands' laws (task
      -- dispatch-on-law-certificates, design law-carrying-modality §E).
      , testCase "a zero factor bound by a draw makes the product a Dirac at zero" $
          assertEqual "" "dirac 0.0" (justAt [0, 0] "main = draw z = 0.0 in z * Normal")
      , testCase "a zero times a draw-bound random factor is a Dirac at zero, and so is the draw" $
          assertEqual "" ("dirac 0.0", "dirac 0.0")
            (justAt [0, 0] "main = draw z = Normal in 0.0 * z", justAt [] "main = draw z = Normal in 0.0 * z")
      , testCase "a binding whose body is a known point asks no engine" $
          -- nothing reads z's value, so the let rule records no certificates
          -- and floors nothing: the lambda's law is not a binding row
          assertBool "" (not ("binding" `isPrefixOf` justAt [0] "main = draw z = Normal in 0.0 * z"))
      , testCase "a draw-bound variable in the compiler's lawEnv: the binder's law, witnessed" $
          -- 'bindingLawEnv' is the extension IRCompiler applies at a binding;
          -- it binds x as inferE does, so the observation (x, 1.0) witnesses it
          let src = "main = draw x = Uniform in (x, 1.0)"
              (p, fc, laws) = lawsOf src
              body = fromMaybe (error "no main") (lookup "main" (functions p))
              (headCN, arg) = case body of
                Expr _ (Apply h a) -> (chainName (getTypeInfo h), a)
                _ -> error "main is not a draw"
              argLaw = fromMaybe (error "no law for the argument") (Map.lookup (chainName (getTypeInfo arg)) laws)
              env = bindingLawEnv (reinferCtx fc p) headCN "x" arg argLaw Map.empty
          in case Map.lookup "x" env of
               Just (Law (IWit _) j) -> assertEqual "" "leaf Uniform" (renderJustification j)
               Just (Law _ j) -> assertFailure ("x bound unwitnessed, as " ++ renderJustification j)
               Nothing -> assertFailure "x not bound"
      , testCase "a random combination is unjustified (until the engine milestones)" $
          assertEqual "" "unjustified" (justAt [] "main = Normal + Uniform")
      ]
  -- The affine Gaussian form as a certificate (task
  -- affine-form-as-law-certificate, law-carrying-modality M4).
  , testGroup "law certificates: the affine Gaussian form"
      [ testCase "a sum of two leaves is affine in two latents" $
          assertEqual "" 2 (latentCount (justAt [] "main = Normal + Normal"))
      , testCase "two reads of one draw-bound Gaussian are one latent (x + x is 2x)" $
          -- path: Apply [0] -> Lambda [0] = the body x + x
          assertEqual "" 1 (latentCount (justAt [0, 0] "main = draw x = Normal in x + x"))
      , testCase "a draw-bound Gaussian is bound at its form, keyed by its argument" $
          assertEqual "" 1 (latentCount (justAt [0, 0, 0] "main = draw x = Normal in x * 2.0"))
      , testCase "a scale by a constant keeps the form; a product of two latents has none" $ do
          assertEqual "" 1 (latentCount (justAt [] "main = Normal * 3.0"))
          assertEqual "" "unjustified" (justAt [] "main = Normal * Normal")
      , testCase "fields sharing a marginal latent: the joint affine engine applies, and the tuple is Integrate" $ do
          -- The affine collapse needs one consumer, and there are two. The
          -- joint affine engine (design affine-gaussian-forms M2) measures both
          -- fields as one bivariate Gaussian, so the latent x draws is 'Joint'
          -- in the body and its sharing does not floor ('JSharedLatent').
          let src = "main = draw x = Normal in (x + Normal, x + Normal)"
          assertEqual "" "binding: joint affine marginalisation" (justAt [0] src)
          assertBool "x's latent not joint" (" joint" `isInfixOf` justAt [0, 0, 0] src)
          assertBool "spurious shared-latent certificate" (not ("sharing latent" `isInfixOf` justAt [] src))
          assertEqual "" Integrate (mainPType src)
      , testCase "two uses of one sum share both its latents: admitted, though the covariance is singular" $
          -- The certificate carries no coefficients, so the lattice cannot see
          -- that [[2,2],[2,2]] is singular; the compiler declines it (task
          -- affine-gaussian-rank-deficient-joint-law, a known over-promise).
          assertEqual "" Integrate (mainPType "main = draw x = Normal in draw y = Normal in (x + y, x + y)")
      , testCase "a latent the observation recovers correlates nothing: (x, x + Normal) stays Integrate" $ do
          let src = "main = draw x = Normal in (x, x + Normal)"
          assertBool "x not recovered" ("recovered" `isInfixOf` justAt [0, 0] src)
          assertBool "spurious shared-latent certificate" (not ("sharing latent" `isInfixOf` justAt [] src))
          assertEqual "" Integrate (mainPType src)
      , testCase "two witnessed bindings whose densities integrate one joint latent: (a, b) is Integrate" $
          assertEqual "" Integrate (mainPType "main = draw x = Normal in draw a = x + Normal in draw b = x + Normal in (a, b)")
      , testCase "a latent shared outside the joint engine's body still floors" $
          -- x is read by the first field and, through z, by the second: no
          -- engine takes x's binding as a whole, and z's joint certificate
          -- marks only the latent z's own argument draws.
          assertEqual "" Bottom (mainPType "main = draw x = Normal in (x + Normal, draw z = x + Normal in (z + Normal, z + Normal))")
      , testCase "a witnessed binding is one recovered latent downstream: a chain observed past an unwitnessed step stays Integrate" $
          -- s2 integrates s1's latent, and s3 reads s2 as a point, so the two
          -- density factors share nothing.
          assertEqual "" Integrate (mainPType "main = draw s1 = Normal in draw s2 = s1 + Normal in draw s3 = s2 + Normal in (s2, s3)")
      , testCase "fields with independent latents are unaffected" $
          assertEqual "" Integrate (mainPType "main = (Normal + Normal, Normal)")
      ]
  ]

-- | How many latents an @affine(...)@ justification names; -1 for any other.
latentCount :: String -> Int
latentCount j
  | "affine(" `isPrefixOf` j = length (filter (== ',') j) + 1
  | otherwise = -1

-- | The modality pass's per-node certificates for a source program, with the
-- program and certificate they were computed on.
lawsOf :: String -> (Program, FCData, LawTable)
lawsOf src =
  case tryParseProgram "<test>" src of
    Left e  -> error ("parse error: " ++ show e)
    Right p -> case addRTypeInfo p of
      Left e1 -> error ("rtype error: " ++ show e1)
      Right rt -> case addModalityLaws (annotateProg (annotateEnumsProg rt)) of
        Left e2 -> error ("typing error: " ++ show e2)
        Right r -> r

-- | The rendered justification of the node at a child path beneath @main@.
justAt :: [Int] -> String -> String
justAt path src =
  case lookup "main" (functions p) of
    Just body -> maybe "(no law)" (renderJustification . lawJust)
                   (Map.lookup (chainName (getTypeInfo (descend path body))) laws)
    Nothing   -> error "no main"
  where (p, _, laws) = lawsOf src
        descend []     e = e
        descend (i:is) e = descend is (getSubExprs e !! i)

-- | Every corpus @.ppl@ program under 'corpusRoot', walked through the same callee normalization ->
-- RType inference ->
-- enum annotation -> chain naming -> FCData sequence 'SPLL.Prelude.compile'
-- uses (deliberately NOT 'typeProg''s order above, which runs enum/chain
-- annotation before RType inference for test convenience --
-- 'perNodeOuterGrounds' needs the FCData built the production way, from the
-- RType'd and chain-named program). Asserts 'perNodeOuterGrounds' never
-- reports a 'DensityOnly'/'IntegralOnly' ground for any node in any corpus
-- program.
corpusPartialSetTests :: Corpus -> IO TestTree
corpusPartialSetTests corpus = corpusSweepAll corpus SweepSpec
  { sweepName = "ModalityInfer.corpus-wide partial-set invariant", sweepTier = Default, sweepSlow = IgnoreSlow
  , sweepSelect = const True
  , sweepNote = "no node of any program reaches a DensityOnly/IntegralOnly outer ground" } $ \es ->
  return $ testGroup "corpus-wide partial-set invariant"
    [ testCase "no corpus .ppl node lands in DensityOnly/IntegralOnly" $ do
        violations <- concat <$> mapM (\e -> filePartialSetViolations (cePpl e) (ceProgram e)) es
        assertBool (partialSetViolationsMessage violations) (null violations)
    ]

-- | The partial-ground violations ('DensityOnly'/'IntegralOnly' outer grounds)
-- found in one corpus program, keyed by the offending chain name.
filePartialSetViolations :: FilePath -> Program -> IO [(FilePath, ChainName, CapabilitySet)]
filePartialSetViolations fp p =
  return [ (fp, cn, cap)
         | (cn, g) <- snd (srcOuterGrounds fp p)
         , let cap = gCap g
         , cap == DensityOnly || cap == IntegralOnly ]

-- | Every node's outer ground ('perNodeOuterGrounds'), computed through the
-- production stage order (see 'corpusPartialSetTests'), beside the
-- chain-named program they are keyed against.
srcOuterGrounds :: FilePath -> Program -> (Program, [(ChainName, GroundMod)])
srcOuterGrounds fp p =
  case normalizeAndInfer p of
    Left e -> error ("normalizeAndInfer failed on " ++ fp ++ ": " ++ e)
    Right rtyped ->
      let preAnnotated   = annotateEnumsProg rtyped
          forwardChained = annotateProg preAnnotated
          fcData         = progToFCData (knownAnchors forwardChained) forwardChained
      in (forwardChained, perNodeOuterGrounds fcData forwardChained)

partialSetViolationsMessage :: [(FilePath, ChainName, CapabilitySet)] -> String
partialSetViolationsMessage vs =
  "a node reached a partial capability set (DensityOnly/IntegralOnly) that \
  \'projectGround' floors to Bottom -- the design's \"never occurs\" claim \
  \(modality-typesystem-port SS6/SS7) no longer holds for:\n"
  ++ intercalate "\n" [ f ++ ": " ++ cn ++ " -> " ++ show cap | (f, cn, cap) <- vs ]

-- | @main s1 .. sn = readMNist(s1) ++ .. ++ readMNist(sn)@ -- the n-ary curried
-- declaration whose parameter annotations the test above forces.
curriedNeuralChain :: Int -> String
curriedNeuralChain n =
  "neural readMNist :: (Symbol -> Int) of [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]\n\
  \main " ++ unwords ps ++ " = "
  ++ intercalate " ++ " [ "readMNist(" ++ p ++ ")" | p <- ps ] ++ "\n"
  where ps = [ "s" ++ show i | i <- [1 .. n] ]

allNodes :: Program -> [Expr]
allNodes prog = concatMap (universeE . snd) (functions prog)
  where universeE e = e : concatMap universeE (getSubExprs e)

-- | A stochastic walk that stops when its own continuous state crosses a
-- bound: the minimal shape of task @continuous-recursive-gate-witness-failure@.
recursiveWalkSrc :: String
recursiveWalkSrc =
  "walk s = draw s2 = s + Normal in if s2 < 0.0 then s2 else walk s2\n\
  \main = walk 3.0"

-- | The same walk with a second (scale) parameter, so the recursive
-- declaration is a curried two-parameter function.
curriedWalkSrc :: String
curriedWalkSrc =
  "sim s k = draw s2 = s + k * Normal in if s2 < 0.0 then s2 else sim s2 k\n\
  \main = sim 3.0 1.0"

{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE ScopedTypeVariables #-}
-- | The observation tree, leaf slots, correlation classes, and the masked
-- program (task @observation-mask-analysis@, design
-- @witnessed-per-query-capability@).
--
-- The groups mirror the task's acceptance criteria one for one: the tree walk,
-- the slot verdicts and correlation classes on the design's W\/O\/N\/I\/C\/B\/S
-- programs, the self-containment of every slot of the neural corpus programs,
-- the per-mask lattice verdicts, and pruning followed by the existing pipeline.
-- The last group is task @per-mask-variants-by-pruning@'s: the variants, the
-- dispatcher, and the corpus-wide properties they must keep.
module TestObservationMask (observationMaskTests, slowVariantCorpusTests, chartWarningCorpusTests) where

import SPLL.Lang.Lang
import SPLL.Lang.Types
import SPLL.ObservationMask
import SPLL.Prelude
import SPLL.Parser (tryParseProgram)
import SPLL.IntermediateRepresentation
import SPLL.IR.PResult (pattern VProbDim)
import SPLL.TrySync (trySync)
import SPLL.CompilerConfig
import SPLL.Typing.PType (PType(..))
import SPLL.Typing.RType (RType(..))
import TestCaseParser (corpusPplPath)
import CorpusSweep
import SPLL.MaskVariants (variantGroupName)
import SPLL.CompileWarnings (planLeafSlot)
import SPLL.AutoNeural (PartitionPlan(..))
import Data.Foldable (toList)
import qualified SPLL.CodeGenPyTorch

import Control.Exception (try, evaluate, SomeException, ErrorCall(..), fromException)
import Control.Monad (forM, forM_, when)
import Control.Monad.Random (evalRand)
import Data.List (find, sort, isInfixOf, isPrefixOf, intercalate, nub, (\\))
import Data.Maybe (catMaybes, isJust, isNothing)
import qualified Data.Set as Set
import System.Random (mkStdGen)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, assertFailure, assertEqual, assertBool)
import SPLL.IRTypeCheck (CheckedIR, pattern CheckedEnv)

-- ---------------------------------------------------------------------------
-- Helpers
-- ---------------------------------------------------------------------------

parseOrFail :: String -> IO Program
parseOrFail src = case tryParseProgram "<test>" src of
  Left err -> assertFailure ("parse failed: " ++ show err)
  Right p  -> return p

-- | The chain-named, RType-inferred program the analysis reads, plus the
-- declaration named.
analysed :: String -> String -> IO ([ADTDecl], [FnDecl], FnDecl)
analysed fname src = do
  prog <- parseOrFail src
  case rtypedProgram prog of
    Left err -> assertFailure ("typing failed: " ++ err)
    Right rtyped -> do
      -- Chain names are what latent identity is keyed by, so the analysis reads
      -- the chain-named program rather than the bare RType-inferred one.
      let env = chainNamedProgram rtyped
      case find ((== fname) . fst) (functions env) of
        Nothing -> assertFailure ("no such function: " ++ fname)
        Just d  -> return (adts env, functions env, d)

-- | Slot paths, rendered, in tree order.
slotNames :: [ADTDecl] -> ObsTree -> [String]
slotNames decls t = map (prettySlot decls) (obsSlots t)

treeOf :: String -> String -> IO ([ADTDecl], ObsTree, [FnDecl])
treeOf fname src = do
  (decls, fenv, decl) <- analysed fname src
  return (decls, observationTree decls decl, fenv)

-- | The slot verdicts, rendered as @(path, isSelfContained)@.
verdictsOf :: String -> String -> IO [(String, Bool)]
verdictsOf fname src = do
  (decls, tree, fenv) <- treeOf fname src
  return [ (prettySlot decls s, v == SelfContained)
         | (s, v) <- slotVerdicts decls fenv tree ]

-- | The correlation classes, rendered and sorted so the test does not depend on
-- class discovery order.
classesOf :: String -> String -> IO [[String]]
classesOf fname src = do
  (decls, tree, fenv) <- treeOf fname src
  return (sort (map (sort . map (prettySlot decls)) (correlationClasses (slotLatents decls fenv tree))))

-- | The mask table of one function, keyed by the design's tuple notation.
tableOf :: String -> String -> IO [(String, PType)]
tableOf fname src = do
  prog <- parseOrFail src
  case marginalReport defaultCompilerConfig prog of
    Left err -> assertFailure ("marginalReport failed: " ++ err)
    Right rs -> case find ((== fname) . fmName) rs of
      Nothing -> assertFailure ("no report for " ++ fname)
      Just r  -> case fmTable r of
        MaskTable rows -> return [ (prettyMask (fmEnumerated r) m, pt) | (m, pt) <- rows ]
        other          -> assertFailure ("expected a mask table, got " ++ show other)

-- | Assert one row of a mask table, by the design's @(_, ANY)@ spelling.
assertRow :: [(String, PType)] -> String -> PType -> IO ()
assertRow rows key expected = case lookup key rows of
  Nothing -> assertFailure ("no mask row " ++ key ++ " in " ++ show (map fst rows))
  Just pt -> assertEqual ("mask " ++ key) expected pt

-- ---------------------------------------------------------------------------
-- The design's programs
-- ---------------------------------------------------------------------------

progW, progO, progN, progI, progC, progB, progS1 :: String
progW  = "main = draw x = Uniform in draw y = x + Uniform in (x, y)"
progO  = "main = draw x = Uniform in draw y = Uniform in (x, (x+y+3.0, x+y+2.0))"
progN  = "main = draw x = Uniform in draw y = Uniform in (x+y, (x, y))"
progI  = "main = draw x = Uniform in draw y = Uniform in (x, y)"
progC  = "main = draw x = Uniform in draw y = x + Uniform in draw z = y + Uniform in (x, (y, z))"
progB  = "main = draw x = Uniform in (x, 1.0 - x)"
-- | The middle element draws its own latents; the outer two share @a@.
progOwnDraws :: String
progOwnDraws = unlines
  [ "main ="
  , "  draw a = Uniform < 0.3 in"
  , "  [(draw b = Uniform < 0.4 in if a then b else False),"
  , "   (draw c = Uniform < 0.5 in draw d = Uniform < 0.6 in if c then d else False),"
  , "   (draw e = Uniform < 0.7 in if a then e else False)]" ]

-- | The first slot's own binding is of the outer draw @a@, which nothing else
-- reads: still enumerated, since its density lives outside the slot.
progOwnBindingOfOuter :: String
progOwnBindingOfOuter = "main = draw a = Uniform < 0.3 in ((draw c = a in c), Uniform < 0.5)"

progS1 = "main = draw x = Uniform in (x, Uniform)"

-- ---------------------------------------------------------------------------
-- 1. The tree walk
-- ---------------------------------------------------------------------------

treeWalkTests :: TestTree
treeWalkTests = testGroup "observation tree walk"
  [ testCase "nested tuples descend to three leaves" $ do
      (decls, t, _) <- treeOf "main" "main = (Uniform, (Uniform, Uniform))"
      assertEqual "slots" ["fst", "snd.fst", "snd.snd"] (slotNames decls t)

  , testCase "an Either under a tuple descends through the tag" $ do
      (decls, t, _) <- treeOf "main" "main = (Uniform, left Uniform)"
      assertEqual "slots" ["fst", "snd.fromLeft"] (slotNames decls t)

  , testCase "a single-occurrence let-bound tuple root is followed" $ do
      (decls, t, _) <- treeOf "main" "main = draw t = (Uniform, Uniform) in t"
      assertEqual "slots" ["fst", "snd"] (slotNames decls t)

  , testCase "a root Var occurring twice is NOT followed" $ do
      -- `t` is read by `u`'s value as well as being the observation root, so the
      -- accessor path from the root no longer identifies the sub-expression and
      -- the descent must stop.
      (decls, t, _) <- treeOf "main"
        "main = draw t = (Uniform, 0.5) in draw u = fst t + 1.0 in t"
      assertEqual "slots" ["<root>"] (slotNames decls t)

  , testCase "an if root yields one leaf" $ do
      (decls, t, _) <- treeOf "main"
        "main = if Uniform < 0.5 then (1.0, 2.0) else (3.0, 4.0)"
      assertEqual "slots" ["<root>"] (slotNames decls t)
  ]

-- ---------------------------------------------------------------------------
-- 2. Slots, classes, self-containment
-- ---------------------------------------------------------------------------

classTests :: TestTree
classTests = testGroup "leaf slots and correlation classes"
  [ testCase "W has one class" $
      classesOf "main" progW >>= assertEqual "classes" [["fst", "snd"]]
  , testCase "O has one class" $
      classesOf "main" progO >>= assertEqual "classes" [["fst", "snd.fst", "snd.snd"]]
  , testCase "N has one class" $
      classesOf "main" progN >>= assertEqual "classes" [["fst", "snd.fst", "snd.snd"]]
  , testCase "C has one class" $
      classesOf "main" progC >>= assertEqual "classes" [["fst", "snd.fst", "snd.snd"]]
  , testCase "B has one class" $
      classesOf "main" progB >>= assertEqual "classes" [["fst", "snd"]]
  , testCase "I has two singleton classes" $
      classesOf "main" progI >>= assertEqual "classes" [["fst"], ["snd"]]

  , testCase "draw x = Uniform in (x, Uniform): two classes, slot 1 enumerated" $ do
      classesOf "main" progS1 >>= assertEqual "classes" [["fst"], ["snd"]]
      verdictsOf "main" progS1
        >>= assertEqual "verdicts" [("fst", False), ("snd", True)]

  , testCase "a slot drawing its own latents is self-contained" $
      -- Its own draw chain is peeled off the observed core, but it is still
      -- inside the slot (task compositional-answers-enumerate-heard-jointly).
      verdictsOf "main" progOwnDraws
        >>= assertEqual "verdicts" [ ("head", False), ("tail.head", True)
                                   , ("tail.tail.head", False), ("tail.tail.tail", True) ]

  , testCase "a slot's own binding of an outer draw still reads it from outside" $
      verdictsOf "main" progOwnBindingOfOuter
        >>= assertEqual "verdicts" [("fst", False), ("snd", True)]

  , testCase "I's slots are both enumerated although independent" $
      -- Independent, so two classes -- but each reads a latent drawn OUTSIDE it,
      -- which is what makes the existing per-field anySafe guard inexact.
      verdictsOf "main" progI
        >>= assertEqual "verdicts" [("fst", False), ("snd", False)]
  ]

-- ---------------------------------------------------------------------------
-- 3. The neural / applied-helper programs have no enumerated slots
-- ---------------------------------------------------------------------------

-- | Every corpus program whose slots must all come out self-contained: the
-- per-function-marginals encoder and the plan-guided enumeration family. Their
-- fields read distinct PartitionPlan leaves (or nothing random at all), so the
-- plan-guided engine keeps its per-leaf wildcard handling and gets no variants.
selfContainedCorpus :: [String]
selfContainedCorpus =
  [ "encode_per_function_marginals"
  , "planEnumContPair"
  , "planEnumInlineADT"
  , "planEnumContAffine"
  , "planEnumInline"
  , "planEnumContPoint"
  ]

corpusSelfContainedTests :: TestTree
corpusSelfContainedTests =
  testGroup "neural corpus programs have no enumerated slots"
    [ testCase name $ do
        path <- corpusPplPath name
        src  <- readFile path
        prog <- parseOrFail src
        case marginalReport defaultCompilerConfig prog of
          Left err -> assertFailure ("marginalReport failed: " ++ err)
          Right rs -> forM_ rs $ \r -> do
            assertEqual (fmName r ++ ": enumerated slots") [] (fmEnumerated r)
            assertEqual (fmName r ++ ": mask table") NoEnumeratedSlots (fmTable r)
    | name <- selfContainedCorpus ]

-- ---------------------------------------------------------------------------
-- 4. The mask table
-- ---------------------------------------------------------------------------

maskTableTests :: TestTree
maskTableTests = testGroup "per-mask capability (the masked program's PType)"
  [ testCase "W: (_,_) and (_,ANY) admitted, (ANY,_) is Bottom" $ do
      rows <- tableOf "main" progW
      assertRow rows "(_, _)"   Integrate
      assertRow rows "(_, ANY)" Integrate
      -- The convolution the design says must never be answered.
      assertRow rows "(ANY, _)" Bottom

  , testCase "N: every mask with at least two concrete slots is admitted" $ do
      rows <- tableOf "main" progN
      forM_ [ r | r@(k, _) <- rows, length (filter (== '_') k) >= 2 ] $ \(k, pt) ->
        assertBool ("mask " ++ k ++ " should be admitted, got " ++ show pt) (pt /= Bottom)

  , testCase "C: (_,(ANY,concrete)) is Bottom, (_,(ANY,ANY)) is admitted" $ do
      rows <- tableOf "main" progC
      assertRow rows "(_, ANY, _)"   Bottom
      assertRow rows "(_, ANY, ANY)" Integrate

  , testCase "the budget declines a function with too many enumerated slots" $ do
      prog <- parseOrFail progC
      let tight = defaultCompilerConfig { marginalSlots = 2 }
      case marginalReport tight prog of
        Left err -> assertFailure err
        Right rs -> case fmTable <$> find ((== "main") . fmName) rs of
          Just (OverBudget k b) -> assertEqual "budget" (3 :: Int, 2 :: Int) (k, b)
          other -> assertFailure ("expected OverBudget, got " ++ show other)

    -- Task if-root-deterministic-condition-any-marginal-refused: each arm of a
    -- root if whose condition reads no latent is a tree of its own, and the
    -- masks range over the union of their enumerated slots.
  , testCase "a deterministic-condition if root masks the union of its arms' slots" $ do
      rows <- tableOf "main" "main = draw x = Normal in if 2.0 < 0.5 then [x] else x : [x]"
      assertEqual "masks" ["(_, _)", "(ANY, _)", "(_, ANY)", "(ANY, ANY)"] (map fst rows)
      assertRow rows "(ANY, _)" Integrate
      assertRow rows "(_, ANY)" Integrate

  , testCase "an if root whose condition is random stays one leaf" $ do
      prog <- parseOrFail "main = draw x = Normal in if Uniform < 0.5 then [x] else x : [x]"
      case marginalReport defaultCompilerConfig prog of
        Left err -> assertFailure err
        Right rs -> case find ((== "main") . fmName) rs of
          Just r -> assertEqual "slots" [[]] (map fst (fmSlots r))
          Nothing -> assertFailure "no report for main"

  , testCase "arms whose enumerated slots nest get no masks" $ do
      -- The then arm's tail is an enumerated leaf, the else arm's tail.head
      -- one: no disjoint flags describe both, so no plan.
      prog <- parseOrFail ("g y = [y]\n"
                           ++ "main = draw x = Normal in if 2.0 < 0.5 then x : g x else x : [x]")
      case marginalReport defaultCompilerConfig prog of
        Left err -> assertFailure err
        Right rs -> case fmTable <$> find ((== "main") . fmName) rs of
          Just NoEnumeratedSlots -> return ()
          other -> assertFailure ("expected no mask table, got " ++ show other)

  , testCase "maskTable lists only functions that have one" $ do
      prog <- parseOrFail progW
      case maskTable defaultCompilerConfig prog of
        Left err -> assertFailure err
        Right t  -> assertEqual "functions" ["main"] (map fst t)
  ]

-- ---------------------------------------------------------------------------
-- 5. Pruning, and the pipeline running on the pruned program
-- ---------------------------------------------------------------------------

-- | Prune one function of a program and compile the result from the post-RInfer
-- seam, which is where a pruned program enters the pipeline.
prunedEnv :: String -> Mask -> String -> IO (Program, CheckedIR)
prunedEnv fname m src = do
  prog <- parseOrFail src
  case rtypedProgram prog of
    Left err -> assertFailure ("typing failed: " ++ err)
    Right rtyped -> do
      let decls  = adts rtyped
          pruned = rtyped
            { functions = [ if n == fname then pruneObservation decls (functions rtyped) m d else d
                          | d@(n, _) <- functions rtyped ] }
      case compileRTyped defaultCompilerConfig pruned of
        Left err  -> assertFailure ("compiling the pruned program failed: " ++ err)
        Right env -> return (pruned, env)

-- | The mask naming the given rendered slot paths of a function.
maskOf :: String -> String -> [String] -> IO Mask
maskOf fname src names = do
  (decls, t, _) <- treeOf fname src
  return (Set.fromList [ s | s <- obsSlots t, prettySlot decls s `elem` names ])

pruneTests :: TestTree
pruneTests = testGroup "pruneObservation and the pipeline below it"
  [ testCase "the empty mask is the identity on the declaration" $ do
      (decls, _, _) <- treeOf "main" progW
      prog <- parseOrFail progW
      case rtypedProgram prog of
        Left err -> assertFailure err
        Right rtyped -> do
          let d = head (functions rtyped)
          assertEqual "unchanged" d (pruneObservation decls (functions rtyped) Set.empty d)

  , testCase "a masked leaf becomes a Constant VAny carrying its rType" $ do
      (decls, _, _) <- treeOf "main" progW
      m <- maskOf "main" progW ["snd"]
      prog <- parseOrFail progW
      case rtypedProgram prog of
        Left err -> assertFailure err
        Right rtyped -> do
          let (_, body) = pruneObservation decls (functions rtyped) m (head (functions rtyped))
              holes = [ rType (getTypeInfo e)
                      | e <- flatten body, Constant VAny <- [node e] ]
          assertEqual "one hole, Float-typed" [TFloat] holes

  , testCase "W pruned to (ANY, y) has no probability function" $ do
      m <- maskOf "main" progW ["fst"]
      (prog, env) <- prunedEnv "main" m progW
      let q = VTuple (VFloat 0.5) (VFloat 1.0)
      case runProbC prog env [] q of
        Left _  -> return ()   -- the design's verdict: no compiled probability function
        Right v -> assertFailure ("expected no probability function, got " ++ show v)

  , testCase "N pruned at slot 2 answers 1.0 at dim 2" $ do
      m <- maskOf "main" progN ["snd.fst"]
      (prog, env) <- prunedEnv "main" m progN
      let q = VTuple (VFloat 0.9) (VTuple (VFloat 0.4) (VFloat 0.5))
      assertProbDim "N (x+y, (_, y))" (runProbC prog env [] q) 1.0 2

  , testCase "B pruned at slot 1 answers 1.0 at dim 1" $ do
      m <- maskOf "main" progB ["fst"]
      (prog, env) <- prunedEnv "main" m progB
      let q = VTuple (VFloat 0.3) (VFloat 0.7)
      assertProbDim "B (_, 1.0 - x)" (runProbC prog env [] q) 1.0 1
  ]

-- | Two correlation classes, {q1, q2, q3} over two Bool draws and {q4, q5}
-- over one Normal, beside a self-contained slot q6.
progFactored :: String
progFactored = unlines
  [ "data Ans = Ans q1::Bool, q2::Bool, q3::Bool, q4::Float, q5::Bool, q6::Bool"
  , "main = draw a = Uniform < 0.3 in draw b = Uniform < 0.6 in draw x = Normal in"
  , "  Ans a b (a && b) x (x > 0.0) (Uniform < 0.4)" ]

ans :: Bool -> Bool -> Bool -> Double -> Bool -> Bool -> IRValue
ans a b c x d e = VADT "Ans" [VBool a, VBool b, VBool c, VFloat x, VBool d, VBool e]

-- | Every bit string of a length, in any order.
bitsOf :: Int -> [String]
bitsOf n = sequence (replicate n "01")

-- | Assert a probability query's (prob, dim) pair.
assertProbDim :: String -> Either CompilerError IRValue -> Double -> Int -> IO ()
assertProbDim what res expP expD = case res of
  Left err -> assertFailure (what ++ ": query failed: " ++ err)
  Right (VProbDim p d) -> do
    assertBool (what ++ ": probability " ++ show p ++ " /= " ++ show expP)
               (abs (p - expP) < 1e-4)
    assertEqual (what ++ ": dim") expD d
  Right v -> assertFailure (what ++ ": not a (prob, dim) pair: " ++ show v)

-- | Every node of an expression, itself included.
flatten :: Expr -> [Expr]
flatten e = e : concatMap flatten (getSubExprs e)


-- ---------------------------------------------------------------------------
-- 6. Variants and the dispatcher (task per-mask-variants-by-pruning)
-- ---------------------------------------------------------------------------

-- | A corpus program that compiles to at least one per-mask variant, with the
-- functions that have one.
data VariantProgram = VariantProgram
  { vpName  :: String
  , vpProg  :: Program
  , vpEnv   :: CheckedIR
  , vpFns   :: [(String, [Slot])]   -- ^ dispatching functions and their enumerated slots
  }

-- | Every ordinary corpus program (no @slow@ header) whose compile has a mask
-- dispatcher. The sweeps below are over exactly these.
corpusWithVariants :: [CorpusEntry] -> IO [VariantProgram]
corpusWithVariants entries =
  return [ VariantProgram (ceName e) prog env fns
         | e <- entries
         , let prog = ceProgram e
         , (Right env@(CheckedEnv (IREnv groups _ _)), Right report) <- [(compile defaultCompilerConfig prog, marginalReport defaultCompilerConfig prog)]
         , let bases = Set.fromList [ b | g <- groups, Just b <- [maskVariantOf g] ]
               fns = [ (fmName r, fmEnumerated r) | r <- report, fmName r `Set.member` bases ]
         , not (null fns) ]

-- | A query value with the slot at this accessor path replaced. 'Nothing' when
-- the value does not have the path's shape (a different Either arm, an empty
-- list, another constructor) -- that slot is then not there to mask.
setSlot :: Slot -> IRValue -> IRValue -> Maybe IRValue
setSlot [] new _ = Just new
setSlot (Accessor c i : rest) new v = case (c, i, v) of
  ("TCons", 0, VTuple a b) -> (\a' -> VTuple a' b) <$> setSlot rest new a
  ("TCons", _, VTuple a b) -> VTuple a <$> setSlot rest new b
  ("left", _, VEither (Left a)) -> VEither . Left <$> setSlot rest new a
  ("right", _, VEither (Right a)) -> VEither . Right <$> setSlot rest new a
  ("Cons", 0, VList (ListCont h t)) -> (\h' -> VList (ListCont h' t)) <$> setSlot rest new h
  ("Cons", _, VList (ListCont h t)) -> setSlot rest new (VList t) >>= \tv -> case tv of
      VList t' -> Just (VList (ListCont h t'))
      _        -> Nothing
  (_, _, VADT ctor fields) | ctor == c, i < length fields ->
      (\f' -> VADT ctor (take i fields ++ [f'] ++ drop (i + 1) fields)) <$> setSlot rest new (fields !! i)
  _ -> Nothing

applyMask :: Mask -> IRValue -> Maybe IRValue
applyMask m v = foldr (\s acc -> acc >>= setSlot s VAny) (Just v) (Set.toList m)

-- | A few forward samples of a zero-parameter function, from fixed seeds.
forwardSamples :: VariantProgram -> String -> IO [IRValue]
forwardSamples vp fname = fmap concat $ forM [1 .. 3 :: Int] $ \seed -> do
  r <- trySync (evaluate (forceValue (evalRand (runGenNamedC (vpProg vp) (vpEnv vp) fname []) (mkStdGen seed))))
  return $ case r of
    Right v | not (isError v) -> [v]
    Right _ -> []
    Left _ -> []
  where
    isError (VError _) = True
    isError _ = False

forceValue :: IRValue -> IRValue
forceValue v = length (show v) `seq` v

-- | Zero-parameter functions only: a forward sample needs no arguments.
nullary :: Program -> String -> Bool
nullary prog fname = case lookup fname (functions prog) of
  Just (Expr _ (Lambda _ _)) -> False
  Just _ -> True
  Nothing -> False

-- | A probability query, evaluated: 'Right' a value, 'Left' a refusal message
-- (an 'IRError' the interpreter raised, or a compile-level 'Left'). Any other
-- exception propagates: that is a crash.
probQuery :: VariantProgram -> String -> IRValue -> IO (Either String IRValue)
probQuery vp fname q = do
  r <- trySync (case runProbNamedC (vpProg vp) (vpEnv vp) fname [] q of
              Left err -> return (Left err)
              Right v  -> Right <$> evaluate (forceValue v))
  case r of
    Right x -> return x
    Left ex -> case fromException ex of
      Just (ErrorCall msg)
        | "Error during interpretation" `isPrefixOf` msg -> return (Left msg)
        | (ticket : _) <- [ t | (n, needle, t) <- knownMaskCrashes, n == vpName vp, needle `isInfixOf` msg ] -> return (Left (knownPrefix ++ ticket ++ ": " ++ msg))
      _ -> ioError (userError ("crash: " ++ show (ex :: SomeException)))

-- | Crashes a masked query reaches that are filed defects of the engines, not
-- of the dispatcher: the program, a part of the message, and the tracking docs
-- task. The totality sweep fails on an entry it no longer meets. A masked program is an
-- ordinary program, so a variant can expose an engine crash its unmasked
-- function never reached. The entry goes in the commit that fixes it.
knownMaskCrashes :: [(String, String, String)]
knownMaskCrashes =
  -- With its last slot open: the object is then read by
  -- `fromMaybe 7.0 (ox (fst e))` only, under an `if`, and the draw is recovered without it.
  [ ("interleavedEitherAndObjectReads", "isO: constructor test on an unobserved value", "structured-draw-field-read-under-an-if-loses-its-density") ]

knownPrefix :: String
knownPrefix = "KNOWN CRASH "

variantTests :: TestTree
variantTests = testGroup "per-mask variants and the dispatcher" variantUnitTests

variantUnitTests :: [TestTree]
variantUnitTests =
  [ testCase "W's Python has the dispatcher and the two admitted variants" $ do
      prog <- corpusPplPath "letWitnessedSharedLatent" >>= readFile >>= parseOrFail
      py <- pythonOf defaultCompilerConfig prog
      -- (_, ANY) and (ANY, ANY) are admitted; (ANY, _) is the convolution.
      assertBool "class Main__m01" ("class Main__m01(" `isInfixOf` py)
      assertBool "class Main__m11" ("class Main__m11(" `isInfixOf` py)
      assertBool "no class for the refused (ANY, _)" (not ("class Main__m10(" `isInfixOf` py))
      assertBool "the dispatcher reads the mask" ("isAny(sample[0])" `isInfixOf` py)
      assertBool "the dispatcher calls a variant" ("main__m01.forward(sample)" `isInfixOf` py)

  , testCase "encode_per_function_marginals' Python is unchanged" $ do
      -- Every slot self-contained: no variant, no dispatcher, byte-identical
      -- to a compile that offers no variants at all.
      prog <- corpusPplPath "encode_per_function_marginals" >>= readFile >>= parseOrFail
      withVariants <- pythonOf defaultCompilerConfig prog
      without <- pythonOf defaultCompilerConfig { marginalSlots = 0 } prog
      assertEqual "emitted Python" without withVariants

  , testCase "the over-budget function gets no variants and one warning" $ do
      prog <- parseOrFail progC
      let tight = defaultCompilerConfig { marginalSlots = 2 }
      case compile tight prog of
        Left err -> assertFailure err
        Right (CheckedEnv (IREnv groups _ _)) ->
          assertEqual "variant groups" [] [ groupName g | g <- groups, isJust (maskVariantOf g) ]
      case map renderCompileWarning (programWarnings tight prog) of
        [w] -> do
          assertBool ("names the function: " ++ w) ("'main'" `isInfixOf` w)
          assertBool ("names the flag: " ++ w) ("--marginalSlots" `isInfixOf` w)
        ws -> assertFailure ("expected one warning, got " ++ show ws)

    -- Task any-slots-keep-fields-shared-in-answer-group (per-class factoring):
    -- over the joint budget, a function whose enumerated slots fall into
    -- several classes that each fit it gets one factor per class mask, and the
    -- dispatcher multiplies them. Raising the budget to k gives the joint
    -- variants, which are the reference.
  , testCase "per-class factors: two classes over the joint budget get Σ 2^|C| factors, no warning" $ do
      prog <- parseOrFail progFactored
      let tight = defaultCompilerConfig { marginalSlots = 3 }
      case compile tight prog of
        Left err -> assertFailure err
        Right (CheckedEnv (IREnv groups _ _)) ->
          assertEqual "factor groups"
            (sort ([ "main__c1m" ++ b | b <- bitsOf 3 ] ++ [ "main__c2m" ++ b | b <- bitsOf 2 ]))
            (sort [ groupName g | g <- groups, isJust (maskVariantOf g) ])
      assertEqual "no over-budget warning" []
        (map renderCompileWarning (programWarnings tight prog))
      case marginalReport tight prog of
        Left err -> assertFailure err
        Right rs -> case fmTable <$> find ((== "main") . fmName) rs of
          Just (FactoredTable cls) -> assertEqual "class sizes" [3, 2] [ length cs | (cs, _) <- cls ]
          other -> assertFailure ("expected a factored table, got " ++ show other)

  , testCase "per-class factors agree with the joint variants at every mask" $ do
      prog <- parseOrFail progFactored
      let factoredConf = defaultCompilerConfig { marginalSlots = 3 }
          jointConf = defaultCompilerConfig { marginalSlots = 5 }
          compiled c = either (\e -> error ("compile: " ++ e)) id (compile c prog)
          envF = compiled factoredConf
          envJ = compiled jointConf
          CheckedEnv (IREnv gsF _ _) = envF
          CheckedEnv (IREnv gsJ _ _) = envJ
      assertBool "the factored compile has per-class factors"
        (any (("main__c1m" `isPrefixOf`) . groupName) gsF)
      assertBool "the joint compile has joint variants"
        (any (("main__m" `isPrefixOf`) . groupName) gsJ)
      let slots = [ [Accessor "Ans" i] | i <- [0 .. 4] ]
          samples =
            [ ans True False False 0.4 True False
            , ans True True True (-0.7) False True
            , ans False True True 0.2 True False    -- q3 contradicts q1: impossible
            , ans False False False (-0.3) True True ] -- q5 contradicts q4: impossible
      checked <- fmap sum $ forM samples $ \x -> fmap sum $ forM (masksOver slots) $ \m ->
        case applyMask m x of
          Nothing -> assertFailure "mask does not fit the sample" >> return (0 :: Int)
          Just q -> do
            let f = runProbC prog envF [] q
                j = runProbC prog envJ [] q
            case (f, j) of
              (Right (VProbDim pf df), Right (VProbDim pj dj)) -> do
                assertEqual ("dim at " ++ show q) dj df
                assertBool ("probability at " ++ show q ++ ": factored " ++ show pf ++ ", joint " ++ show pj)
                           (abs (pf - pj) < 1e-9)
                return 1
              _ -> assertFailure ("at " ++ show q ++ ": factored " ++ show f ++ ", joint " ++ show j) >> return 0
      assertEqual "queries checked" (4 * 32) checked

  , testCase "--pruneAnyChecks collapses the dispatcher to the all-concrete body" $ do
      prog <- parseOrFail progW
      case compile defaultCompilerConfig { pruneAnyChecks = True } prog of
        Left err -> assertFailure err
        Right (CheckedEnv (IREnv groups _ _)) ->
          assertEqual "groups" ["main"] (map groupName groups)

  , testCase "a variant name a user function already holds: no variants, no clash" $ do
      let slotsW = [[Accessor "TCons" 0], [Accessor "TCons" 1]]
          clash = variantGroupName "main" slotsW (Set.fromList [[Accessor "TCons" 1]])
      prog <- parseOrFail (progW ++ "\n" ++ clash ++ " = 1.0")
      case compile defaultCompilerConfig prog of
        Left err -> assertFailure err
        Right (CheckedEnv (IREnv groups _ _)) -> do
          assertEqual ("one group named " ++ clash) 1 (length [ () | g <- groups, groupName g == clash ])
          assertEqual "no variant groups" [] [ groupName g | g <- groups, isJust (maskVariantOf g) ]

  , testCase "writeLogits of a correlated tuple marginalises each slot through the dispatcher" $ do
      -- makeWriteLogitsPlan queries each slot with ANY in the others, which is
      -- exactly a masked query. (b, not b) shares b between its slots. The
      -- let-fold fallback used to refuse the per-slot marginal (b unobserved,
      -- but read by the other slot); it now sums the ANY b over {True, False}
      -- (task any-mark-passed-as-recursive-call-state), and the variant
      -- answers it too. The task's own examples, N and B, are continuous
      -- Uniform tuples, which writeLogits does not represent at all.
      prog <- parseOrFail "main = draw b = Uniform < 0.5 in (b, not b)"
      let written c = do
            r <- try (evaluate (either (Left . id) (Right . forceValue) (runWriteLogits c prog "main" [])))
            return (either (\(e :: SomeException) -> Left (show e)) id r)
      forM_ [("the let-fold fallback", defaultCompilerConfig { marginalSlots = 0 }), ("the dispatcher", defaultCompilerConfig)] $ \(what, c) -> do
        res <- written c
        case res of
          Right (VList l) -> do
            let xs = [ x | VFloat x <- foldr (:) [] l ]
            assertEqual (what ++ ": four Bool logit slots") 4 (length xs)
            forM_ xs $ \x -> assertBool (what ++ ": every slot marginal is 0.5, got " ++ show xs) (abs (x - 0.5) < 1e-12)
          other -> assertFailure ("writeLogits through " ++ what ++ ": " ++ show other)

  ]
  where
    pythonOf conf prog = case compile conf prog of
      Left err -> assertFailure err
      Right env -> return (intercalate "\n" (SPLL.CodeGenPyTorch.generateFunctions True env))

-- | The variant sweeps over the corpus, each a single test over every program
-- 'corpusWithVariants' keeps.
--
-- They live in Slow and read the @slow@-headered programs too ('IgnoreSlow')
-- (docs-repo task demote-tick-redundant-corpus-programs-to-slow). Each asserts
-- a floor on how many programs, queries or slot marginals it checked, so it
-- needs the whole corpus: the default corpus left after the tick-redundant
-- programs were demoted is too small for the floors, and lowering them would
-- let the checks go vacuous. The programs `slow` for their own compile cost
-- stay out ('notSlowForCompileCost'), as before.
slowVariantCorpusTests :: Corpus -> IO TestTree
slowVariantCorpusTests corpus =
  testGroup "ObservationMask (slow)" <$> variantCorpusTests corpus

variantCorpusTests :: Corpus -> IO [TestTree]
variantCorpusTests corpus = sequence
  [ corpusSweepAll corpus SweepSpec
      { sweepName = "Slow.ObservationMask (slow).the all-concrete body is the unmasked compile, byte for byte"
      , sweepTier = Slow, sweepSlow = IgnoreSlow, sweepSelect = notSlowForCompileCost
      , sweepNote = "a dispatcher's all-concrete arm is the compile without variants" } $ \es ->
    return $ testCase "the all-concrete body is the unmasked compile, byte for byte" $ do
      -- Before the optimizer: the dispatcher's else-arm, under the parameter
      -- lambdas and the query-type guard, is the body a compile without
      -- variants produces; every other group, and every other variant of a
      -- dispatching group, is identical outright.
      vps <- corpusWithVariants es
      assertBool "the corpus has programs with variants" (length vps >= 30)
      forM_ vps $ \vp -> do
        let unopt c = either (\e -> error (vpName vp ++ ": " ++ e)) id (compileUnoptimized c (vpProg vp))
            IREnv withGs _ _ = unopt defaultCompilerConfig
            IREnv withoutGs _ _ = unopt defaultCompilerConfig { marginalSlots = 0 }
        assertEqual (vpName vp ++ ": base groups")
          (map groupName withoutGs) [ groupName g | g <- withGs, isNothing (maskVariantOf g) ]
        forM_ (zip withoutGs [ g | g <- withGs, isNothing (maskVariantOf g) ]) $ \(g0, g) -> do
          let same lbl f = assertEqual (vpName vp ++ "." ++ groupName g ++ " " ++ lbl)
                             (fmap (show . fst) (f g0)) (fmap (show . fst) (f g))
          same "gen" genFun
          same "normal" normalFun
          same "writeLogits" writeLogitsFun
          let undispatched f = fmap (show . allConcreteArm . fst) (f g)
          assertEqual (vpName vp ++ "." ++ groupName g ++ " prob") (fmap (show . fst) (probFun g0)) (undispatched probFun)
          assertEqual (vpName vp ++ "." ++ groupName g ++ " integ") (fmap (show . fst) (integFun g0)) (undispatched integFun)

  , corpusSweepAll corpus SweepSpec
      { sweepName = "Slow.ObservationMask (slow).totality per mask: every masked forward sample answers or refuses"
      , sweepTier = Slow, sweepSlow = IgnoreSlow, sweepSelect = notSlowForCompileCost
      , sweepNote = "every masked forward sample answers or refuses, never crashes" } $ \es ->
    return $ testCase "totality per mask: every masked forward sample answers or refuses" $ do
      vps <- corpusWithVariants es
      let listed = nub [ n | (n, _, _) <- knownMaskCrashes ]
      assertEqual "programs of knownMaskCrashes that are not swept" [] (listed \\ map vpName vps)
      checked <- overPrograms vps $ \vp -> do
        answers <- fmap concat $ forM [ f | f@(n, _) <- vpFns vp, nullary (vpProg vp) n ] $ \(fname, slots) -> do
          samples <- forwardSamples vp fname
          fmap catMaybes $ forM [ (x, m) | x <- samples, m <- masksOver slots ] $ \(x, m) -> case applyMask m x of
            Nothing -> return Nothing
            Just q -> do
              r <- trySync (probQuery vp fname q)
              case r of
                Left ex -> assertFailure (vpName vp ++ "." ++ fname ++ " at " ++ show q ++ ": " ++ show ex)
                Right a -> return (Just a)
        let met = or [ knownPrefix `isPrefixOf` e | Left e <- answers ]
        when (vpName vp `elem` listed && not met) $
          assertFailure "known mask crash no longer observed -- fixed? remove its entry"
        return (length answers)
      assertBool ("too few masked queries checked: " ++ show checked) (checked >= 300)

  , corpusSweepAll corpus SweepSpec
      { sweepName = "Slow.ObservationMask (slow).marginalisation consistency: a finite slot summed over its domain is its ANY"
      , sweepTier = Slow, sweepSlow = IgnoreSlow, sweepSelect = notSlowForCompileCost
      , sweepNote = "a finite slot summed over its domain is its ANY query" } $ \es ->
    return $ testCase "marginalisation consistency: a finite slot summed over its domain is its ANY" $ do
      vps <- corpusWithVariants es
      checked <- overPrograms vps $ \vp ->
        fmap sum $ forM [ f | f@(n, _) <- vpFns vp, nullary (vpProg vp) n ] $ \(fname, slots) -> do
          domains <- slotDomains vp fname slots
          samples <- forwardSamples vp fname
          fmap sum $ forM [ (x, s, dom) | x <- take 1 samples, (s, dom) <- domains ] $ \(x, s, dom) ->
            fmap sum $ forM (masksOver (filter (/= s) slots)) $ \m ->
              case applyMask (Set.insert s m) x of
                Nothing -> return (0 :: Int)
                Just qAny -> do
                  anyR <- probQuery vp fname qAny
                  case anyR of
                    Right (VProbDim pAny dAny) -> do
                      terms <- forM dom $ \v -> case applyMask m x >>= setSlot s v of
                        Nothing -> return Nothing
                        Just q -> probQuery vp fname q >>= \r -> return (Just r)
                      let probs = [ p | Just (Right (VProbDim p d)) <- terms, p /= 0, d == dAny ]
                          -- A density beside a mass doesn't count: (ANY, 7.0) of
                          -- (isNil o, fromMaybe 7.0 (px o)) is the atom of Nil, and
                          -- (False, 7.0) a density. A smaller dim would win the ANY, and
                          -- without a mass the density is the ANY's own.
                          stray = [ t | Just t@(Right (VProbDim p d)) <- terms, p /= 0, d /= dAny, d < dAny || null probs ]
                          known = [ e | Just (Left e) <- terms, knownPrefix `isPrefixOf` e ]
                          refused = [ e | Just (Left e) <- terms, not (knownPrefix `isPrefixOf` e) ]
                      -- With every enumerated slot masked the ANY query is
                      -- the total mass, 1 by normalisation with no engine,
                      -- so it is no evidence that the points are tractable:
                      -- (ANY, (ANY, p < q)) over two independent Uniform
                      -- latents answers 1 while P(p < q) has no closed form
                      -- (task comparison-of-two-witnessed-latents-finite-slot-mask-refused).
                      -- Where the points answer, their sum is still checked.
                      let totalMass = Set.insert s m == Set.fromList slots
                      if not (null known) || (totalMass && not (null refused)) then return 0 else do
                        when (not (null refused)) $
                          assertFailure (vpName vp ++ ": the ANY query answers but a point refuses: " ++ head refused)
                        assertEqual (vpName vp ++ ": points at another dim") [] (map show stray)
                        assertBool (vpName vp ++ "." ++ fname ++ " at " ++ show qAny ++ ": "
                                    ++ show (sum probs) ++ " summed vs " ++ show pAny)
                          (abs (sum probs - pAny) <= 1e-9 * max 1 (abs pAny))
                        return 1
                    _ -> return 0
      assertBool ("too few slot marginals checked: " ++ show checked) (checked >= 30)
  ]

-- | The sum of a count over the programs. Every program runs, and the failures are
-- reported together, one program each.
overPrograms :: [VariantProgram] -> (VariantProgram -> IO Int) -> IO Int
overPrograms vps check = do
  rs <- forM vps $ \vp -> trySync (check vp)
  let failed = [ vpName vp ++ ": " ++ show e | (vp, Left e) <- zip vps rs ]
  if null failed then return (sum [ n | Right n <- rs ]) else assertFailure (unlines failed)

-- | The enumerated slots of a function whose leaf has a finite domain, and the
-- domain, read off the leaf's 'RType'.
slotDomains :: VariantProgram -> String -> [Slot] -> IO [(Slot, [IRValue])]
slotDomains vp fname slots = case rtypedProgram (vpProg vp) of
  Left _ -> return []
  Right rtyped -> case find ((== fname) . fst) (functions rtyped) of
    Nothing -> return []
    Just decl -> do
      let decls = adts rtyped
          leaves = obsLeaves (observationTree decls decl)
      return [ (s, map valueToIRV vals)
             | (s, e, _) <- leaves, s `elem` slots
             , Right mv <- [autoDeriveMultiValue decls (rType (getTypeInfo e))]
             , multiValueIsFinite mv
             , let vals = multiValueToValueList mv
             , not (null vals), length vals <= 64 ]
  where valueToIRV = fmap (error "slotDomains: a closure in a finite domain")

-- | The all-concrete arm of a dispatched body: under the parameter lambdas and
-- the query-type guard, the else-arm of the dispatch. An undispatched body is
-- returned as it is.
allConcreteArm :: IRExpr -> IRExpr
allConcreteArm (IRLambda n b) = IRLambda n (allConcreteArm b)
allConcreteArm (IRIf c@(IRConformsTo _ _) b err) = IRIf c (allConcreteArm b) err
allConcreteArm (IRIf (IRIf (IRUnaryOp OpIsAny (IRVar _)) (IRConst (VBool False)) _) _ inner) = inner
allConcreteArm other = other

-- ---------------------------------------------------------------------------
-- The correlated-writeLogits warning (task warn-correlated-slots)
-- ---------------------------------------------------------------------------

-- | The compile-dependent warnings of a program, after compiling it.
compiledWarningsOf :: String -> IO [CompileWarning]
compiledWarningsOf src = do
  prog <- parseOrFail src
  case compile defaultCompilerConfig prog of
    Left err  -> assertFailure err
    Right env -> return (compiledWarnings defaultCompilerConfig prog env)

correlatedWarningTests :: TestTree
correlatedWarningTests = testGroup "correlated writeLogits slots warning"
  [ testCase "one Bool latent in both fields: names both slots and the latent" $ do
      ws <- compiledWarningsOf g4
      assertEqual "warnings" [CorrelatedWriteLogitsSlots "main" [CorrelatedClass ["fst", "snd"] ["w"]]] ws
      let txt = concatMap renderCompileWarning ws
      forM_ ["'main'", "fst, snd", "'w'", "product of those slots' marginals"] $ \frag ->
        assertBool ("rendered warning mentions " ++ frag ++ ": " ++ txt) (frag `isInfixOf` txt)

  , testCase "the warning does not change writeLogits: still the product of marginals" $ do
      prog <- parseOrFail g4
      case runWriteLogits defaultCompilerConfig prog "main" [] of
        Right (VList l) -> assertEqual "logits" [0.5, 0.5, 0.5, 0.5] [ x | VFloat x <- toList l ]
        other -> assertFailure ("writeLogits: " ++ show other)

  , testCase "a transformed second use shares the latent too" $ do
      ws <- compiledWarningsOf "main = draw w = Uniform < 0.5 in (w, not w)"
      assertEqual "warnings" [CorrelatedWriteLogitsSlots "main" [CorrelatedClass ["fst", "snd"] ["w"]]] ws

  , testCase "an alias is the same draw, named where it is drawn" $ do
      ws <- compiledWarningsOf "main = draw x = Uniform < 0.5 in draw y = x in (x, y)"
      assertEqual "warnings" [CorrelatedWriteLogitsSlots "main" [CorrelatedClass ["fst", "snd"] ["x"]]] ws

  , testCase "a destructured draw is named by the user's binders, not the generated one" $ do
      ws <- compiledWarningsOf
        "main = draw (a, b) = (if Uniform < 0.5 then (True, True) else (False, False)) in (a, b)"
      assertEqual "warnings" [CorrelatedWriteLogitsSlots "main" [CorrelatedClass ["fst", "snd"] ["a", "b"]]] ws

  , testCase "a class spans nesting levels and several latents" $ do
      ws <- compiledWarningsOf
        "main = draw w = Uniform < 0.5 in draw v = Uniform < 0.3 in (w, (v, w && v))"
      assertEqual "warnings"
        [CorrelatedWriteLogitsSlots "main" [CorrelatedClass ["fst", "snd.fst", "snd.snd"] ["v", "w"]]] ws

  , testCase "ADT fields are named by their accessors" $ do
      ws <- compiledWarningsOf "data P = Mk a :: Bool, b :: Bool\nmain = draw w = Uniform < 0.5 in Mk w (not w)"
      assertEqual "warnings" [CorrelatedWriteLogitsSlots "main" [CorrelatedClass ["a", "b"] ["w"]]] ws

  , testCase "two syntactic draws are two independent latents: no warning" $ do
      ws <- compiledWarningsOf "main = (Uniform < 0.5, Uniform < 0.5)"
      assertEqual "warnings" [] ws

  , testCase "a drawing function referenced twice draws twice: no warning" $ do
      ws <- compiledWarningsOf "f = Uniform < 0.5\nmain = (f, f)"
      assertEqual "warnings" [] ws

  , testCase "a shared continuous latent gets no writeLogits, so no warning" $ do
      -- If this program ever gets a writeLogits, the warning must start firing
      -- for it: the first assertion is the tripwire for revisiting this test.
      let src = "main = draw x = Normal in (x, x + 1.0)"
      prog <- parseOrFail src
      case compile defaultCompilerConfig prog of
        Left err -> assertFailure err
        Right (CheckedEnv (IREnv groups _ _)) ->
          assertEqual "main's writeLogits" (Just False)
            (isJust . writeLogitsFun <$> find ((== "main") . groupName) groups)
      ws <- compiledWarningsOf src
      assertEqual "warnings" [] ws

  , testCase "the warning reads the compile, not the program alone" $ do
      prog <- parseOrFail g4
      assertEqual "programWarnings" [] (programWarnings defaultCompilerConfig prog)

  , testCase "plan-leaf coarsening stops at a jointly encoded leaf" $ do
      let l0 = Accessor "TCons" 0
          l1 = Accessor "TCons" 1
      assertEqual "tuple of leaves" [l1] (planLeafSlot (TuplePlan Continuous Continuous) [l1, l0])
      assertEqual "nested tuples" [l1, l0]
        (planLeafSlot (TuplePlan Continuous (TuplePlan Continuous Continuous)) [l1, l0])
      assertEqual "a leaf swallows the rest" [] (planLeafSlot Continuous [l0, l1])
      assertEqual "an accessor with no plan child" [] (planLeafSlot (TuplePlan Continuous Continuous) [Accessor "Cons" 0])
  ]
  where
    g4 = "main = draw w = Uniform < 0.5 in (w, w)"

-- ---------------------------------------------------------------------------
-- The chart-dependent-density warning (task warn-chart-dependent-cov-factor)
-- ---------------------------------------------------------------------------

-- | The program-only warnings of a program.
programWarningsOf :: String -> IO [CompileWarning]
programWarningsOf src = programWarnings defaultCompilerConfig <$> parseOrFail src

-- | The one chart warning of @main@ over one group.
chartWarning :: [String] -> Int -> [String] -> [(String, String)] -> [CompileWarning]
chartWarning slots k latents witnesses =
  [ChartDependentDensity "main" [ChartClass slots k latents witnesses]]

chartWarningTests :: TestTree
chartWarningTests = testGroup "chart-dependent density warning"
  [ testGroup "every curve in the task's repro table warns, naming the latent and its witness slot"
      [ testCase src $ do
          ws <- programWarningsOf src
          assertEqual "warnings" (chartWarning ["fst", "snd"] 1 ["x"] [("x", "fst")]) ws
      | src <- [ "main = draw x = Uniform in (x, x*2.0)"
               , "main = draw x = Uniform in (x*2.0, x)"
               , "main = draw x = Normal in (x, x)"
               , "main = draw x = Normal in (x, x*2.0)"
               , "main = draw x = Normal in (x*2.0, x)"
               , "main = draw x = Uniform in (x, x+x)"   -- the corpus's degenerateSameLatentSum
               ] ]

  , testCase "the rendered warning names the function, slots, latent, witness and the convention" $ do
      ws <- programWarningsOf "main = draw x = Uniform in (x, x*2.0)"
      let txt = concatMap renderCompileWarning ws
      forM_ ["Warning: ", "'main'", "fst, snd", "'x'", "recovered through slot fst", "Hausdorff", "Compiled anyway"] $ \frag ->
        assertBool ("rendered warning mentions " ++ frag ++ ": " ++ txt) (frag `isInfixOf` txt)

  , testCase "an occurrence only invertible through another one is not the witness" $ do
      -- x*x has no inverse of its own: x is recovered through the second slot,
      -- and the density reported is the one in that slot's coordinate.
      ws <- programWarningsOf "main = draw x = Normal in (x*x, x)"
      assertEqual "warnings" (chartWarning ["fst", "snd"] 1 ["x"] [("x", "snd")]) ws

  , testCase "an alias recovers the draw through the alias's slot" $ do
      ws <- programWarningsOf "main = draw x = Normal in draw y = x in (y, y*2.0)"
      assertEqual "warnings" (chartWarning ["fst", "snd"] 1 ["x"] [("x", "fst")]) ws

  , testCase "a curve over three nested slots" $ do
      ws <- programWarningsOf "main = draw x = Normal in (x, (x*2.0, x+1.0))"
      assertEqual "warnings" (chartWarning ["fst", "snd.fst", "snd.snd"] 1 ["x"] [("x", "fst")]) ws

  , testCase "a surface: two draws over three slots" $ do
      ws <- programWarningsOf "main = draw x = Normal in draw y = Normal in (x, (y, x + y))"
      case ws of
        [ChartDependentDensity "main" [ChartClass slots 2 ["x", "y"] _]] ->
          assertEqual "slots" ["fst", "snd.fst", "snd.snd"] slots
        _ -> assertFailure ("expected one two-draw group, got " ++ show ws)

  , testCase "only the degenerate group is reported, not an independent slot beside it" $ do
      ws <- programWarningsOf "main = draw x = Normal in (x, (Normal, x*3.0))"
      assertEqual "warnings" (chartWarning ["fst", "snd.snd"] 1 ["x"] [("x", "fst")]) ws

  , testGroup "full-dimensional, isometric or discrete supports do not warn"
      [ testCase src $ do
          ws <- programWarningsOf src
          assertEqual "warnings" [] ws
      | src <- [ "main = draw x = Uniform in (x, 3.0)"                     -- isometric: the residue is constant
               , "main = Normal + Normal"                                  -- one slot
               , "main = draw x = Normal in (x, x + Normal)"               -- a fresh draw per slot
               , "main = draw x = Normal in draw y = Normal in (x, x + y)" -- triangular, full rank
               , "main = draw x = Uniform in (x, if x > 0.5 then 1.0 else 2.0)" -- piecewise isometric
               , "main = draw x = Uniform in (x, x > 0.5)"                 -- a Bool slot has no coordinate
               , "main = draw w = Uniform < 0.5 in (w, w)"                 -- discrete: no density
               , "f = Normal\nmain = (f, f)"                               -- two draws
               ] ]

  , testCase "with no probability function to report a density, no warning" $ do
      prog <- parseOrFail "main = draw x = Normal in (x, x*2.0)"
      assertEqual "warnings" [] (programWarnings defaultCompilerConfig { noProbability = True } prog)

  , testCase "the warning does not change the reported density" $ do
      -- The chart convention stays as it is (the density convention is design
      -- compositional-gramian-hausdorff-measures' to choose): 1.0, not 1/sqrt 5.
      prog <- parseOrFail "main = draw x = Uniform in (x, x*2.0)"
      case runProb defaultCompilerConfig prog [] (VTuple (VFloat 0.3) (VFloat 0.6)) of
        Right (VTuple (VFloat p) _) -> assertBool ("p = " ++ show p) (abs (p - 1.0) < 1e-9)
        other -> assertFailure ("probability: " ++ show other)
  ]

-- | The corpus programs the chart warning fires on, pinned: a new one is either
-- a new lower-dimensional curve (add it) or a false positive (fix the
-- analysis). It names corpus members, so it reads the whole corpus, @slow@
-- programs included; it runs only the front end, so it costs a tenth of a
-- second and stays in the default run.
chartWarningCorpusTests :: Corpus -> IO TestTree
chartWarningCorpusTests corpus = corpusSweepAll corpus SweepSpec
  { sweepName = "chart-dependent density warning fires on exactly the pinned corpus programs"
  , sweepTier = Default, sweepSlow = IgnoreSlow, sweepSelect = const True
  , sweepNote = "program warnings only: the front end and chain naming, no compile" } $ \es ->
  return $ testCase "chart-dependent density warning fires on exactly the pinned corpus programs" $ do
    let warned = sort [ ceName e | e <- es
                      , any isChart (programWarnings defaultCompilerConfig (ceProgram e)) ]
    assertEqual "corpus programs with a chart-dependent density" chartWarnedCorpus warned
  where
    isChart ChartDependentDensity{} = True
    isChart _                       = False

chartWarnedCorpus :: [String]
chartWarnedCorpus =
  [ "aliasReadTwice"              -- (y, y + 1.0), y an alias of x
  , "degenerateSameLatentSum"     -- (x, x+x)
  , "drawIntroSwapWrapper"        -- maskSwappedWrapper with f bound by draw z = f first
  , "letWitnessedEitherFpUlp"     -- left (x+y, (x, y)): two draws, three slots
  , "letWitnessedTupleFpUlp"      -- (x+y, (x, y))
  , "maskComplementSlot"          -- (x, 1.0 - x)
  , "maskSummedSlot"              -- (x+y, (x, y))
  , "maskSwappedWrapper"          -- f = (x, 1.0 - x); main reads f, a drawing function, and is skipped
  , "overDeterminedSharedLatent"  -- (x, (x+y+3.0, x+y+2.0))
  , "tupleDrawFieldBesideItsSquare" -- (snd e, (fst e, sq (snd e)))
  , "tupleDrawFieldReadInItsOwnSum" -- (snd e * 2.0, (fst e, snd e + snd e))
  ]

-- ---------------------------------------------------------------------------

observationMaskTests :: TestTree
observationMaskTests = testGroup "ObservationMask"
    [ treeWalkTests
    , classTests
    , corpusSelfContainedTests
    , maskTableTests
    , pruneTests
    , variantTests
    , correlatedWarningTests
    , chartWarningTests
    ]

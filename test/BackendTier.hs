-- | The default tier runs no backend but the interpreter (design
-- ir-self-contained-test-suite, S6): whether Python, Julia and the batched
-- backend answer what the interpreter answers is the IR suite's question
-- (@nest-ir-test@) and the Slow live agreement sweep's ("LiveAgreement").
--
-- Some groups of the main binary mix interpreter checks with checks that run
-- an emitted module on a backend (a codegen limit, a runtime numeric, a
-- calling convention). 'splitBackendTests' takes the latter out of the
-- default tree into @Slow.Backends@, by path, so a group keeps its interpreter
-- half in the default tier. The paths are exact: one that names no test
-- fails the tree build, so the list cannot outlive a rename. The way to
-- find what runs a backend is to run the default tier with failing
-- @python3@/@julia@ executables and @NEST_TORCH_PYTHON@ first on the PATH:
-- every failure is a test that ran one.
module BackendTier (splitBackendTests, backendTestPaths) where

import Data.List (isPrefixOf)
import Data.Maybe (catMaybes)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Runners (TestTree(..))

-- | Split the trees: what stays in the default tier, and the tests at
-- 'backendTestPaths' (each tree's own name first) as one group for Slow.
splitBackendTests :: [TestTree] -> ([TestTree], TestTree)
splitBackendTests trees
  | not (null unmatched) = error ("BackendTier.backendTestPaths names no test: " ++ show unmatched)
  | otherwise = (catMaybes kept, testGroup "Backends" (catMaybes taken))
  where
    split = map (go backendTestPaths) trees
    kept = map fst split
    taken = map snd split
    unmatched = [ p | p <- backendTestPaths, not (any (matches p) (concatMap leafPaths trees)) ]
    matches p leaf = p `isPrefixOf` leaf

    -- The paths (relative to this node, its own name first) select whole
    -- subtrees; a node no path reaches is kept whole.
    go :: [[String]] -> TestTree -> (Maybe TestTree, Maybe TestTree)
    go paths t = case t of
      TestGroup name ts
        | any (== [name]) paths -> (Nothing, Just t)
        | null below -> (Just t, Nothing)
        | otherwise ->
            let parts = map (go below) ts
                keep = catMaybes (map fst parts)
                take' = catMaybes (map snd parts)
            in ( if null keep then Nothing else Just (TestGroup name keep)
               , if null take' then Nothing else Just (TestGroup name take') )
        where below = [ rest | (n : rest@(_ : _)) <- paths, n == name ]
      SingleTest name _
        | any (== [name]) paths -> (Nothing, Just t)
      _ -> (Just t, Nothing)

    leafPaths :: TestTree -> [[String]]
    leafPaths t = case t of
      TestGroup name ts -> [name] : [ name : p | sub <- ts, p <- leafPaths sub ]
      SingleTest name _ -> [[name]]
      _ -> []

-- | The tests of default groups that run Python, Julia or torch, by path
-- (group names, then the test). Each is a codegen or runtime check written
-- against a compiled program; the IR suite is where they belong, as fixtures
-- with checks of their own, and until they move there they run in Slow.
backendTestPaths :: [[String]]
backendTestPaths =
  [ ["Internals", "tinyConditionArmScaledOnEveryBackend"]
  , ["Internals", "-G -I -P emits a parseable Python module"]
    -- the typed agreement property's harness (prop_Fuzz_BackendsAgree, Slow)
  , set "the observeContinuousEquals pair answers the correct column on every scalar backend"
  , set "normal and writeLogits body queries round-trip through every scalar backend, and a wrong vector disagrees"
  , set "a batch holding the same program twice loads each copy as its own module on every scalar backend"
  , set "generate samples round-trip through every scalar backend and land in the interpreter's support, and an off-support or mistyped sample disagrees"
  , set "the batched arm round-trips structure-of-arrays and bucketed batches, and a wrong answer disagrees"
  , ["PerValue", "the text backends agree with their own point queries"]
  , ["batched ADT-cdf NaN guard", "running it raises a diagnostic naming the poison, instead of returning NaN"]
  , ["topK runtime cutoff", "emitted Python takes the cutoff at call time"]
  , ["topK runtime cutoff", "emitted Julia takes the cutoff at call time"]
  , ["topK writeLogits", "emitted Python calls prob with the topK arguments"]
  , ["topK writeLogits", "emitted Julia calls prob with the topK arguments"]
  , ["wide neural domain (neural-categorical-sampler-nests-v-deep)"]
  , spill "a 300-term sum imports and evaluates"
  , spill "a 300-term sum whose guarded arms bind a let imports and evaluates"
  , spill "a comprehension whose body is too deep becomes a loop, imports and evaluates"
  , spill "24 nested noisy ifs over an enumerated draw import and match the idealized value"
  , spill "BatchedPython"
  , spill "a too-deep comprehension nested in another's body becomes nested loops, imports and evaluates"
  , spill "a chain of 11 two-field answers under an enumerated latent imports and matches the idealized values"
  , spill "91 AND-pair answer slots in one shared group over 14 coins import and match the idealized values"
  , hoist "a returned 150-deep if chain imports and evaluates"
  , hoist "a let-bound 150-deep if chain imports and evaluates"
  , hoist "a comprehension over a 150-deep if chain imports and evaluates"
  , hoist "100 nested ifs compile through the pipeline and match the idealized value"
  , ["python limits (python-nesting-limits-stress-test)"]
  , ["let in a comprehension iterable (backends-agree-python-walrus-in-comprehension-iterable)"]
  , tail' "Python", tail' "BatchedPython", tail' "Julia"
  , dim "Python", dim "BatchedPython", dim "BatchedPython, bucketed and dense reassembly", dim "Julia"
  , ["batched enum bucketing"]
  , ["batched forward evaluator on a per-element argument"]
  , ["SanityCheck", "the emitted Python, run"]
  , ["CLI", "sanity-check as a whole (task sanity-check-command)", "both warnings in one run"]
  , ["BranchCountBackends", "Julia"]
  , ["BranchCountBackends", "Python"]
  ]
  where
    set t = ["Internals", "set-witness Int comparison boundaries (budget 0)", t]
    spill t = ["deep expression spill (python-codegen-exceeds-parser-nesting-limit)", t]
    hoist t = ["deep indentation hoist (python-nested-conditionals-exceed-indentation-limit)", t]
    tail' t = ["normal upper-tail precision (cumulative-normal-upper-tail-cancellation)", t]
    dim t = ["result dim is an Int (presult-dim-as-int)", t]

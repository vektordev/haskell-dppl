{-# LANGUAGE PatternSynonyms #-}
-- | The impact-analysis manifest ('ImpactManifest') and the keys the corpus
-- sweeps compute for it (End2EndTesting). Docs-repo task
-- emitted-code-test-impact-analysis.
module TestImpactManifest (impactManifestTests) where

import Control.Monad (forM_)
import Control.Exception (SomeException, evaluate, throwIO, try)
import Data.IORef
import qualified Data.Map.Strict as Map
import System.Directory (getTemporaryDirectory, removeFile, doesFileExist)
import System.FilePath ((</>))
import System.IO.Temp (withSystemTempDirectory)
import Test.QuickCheck (Property, property, counterexample, quickCheckWithResult, stdArgs, chatty, isSuccess, ioProperty)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, assertBool, assertEqual, (@?=))

import SPLL.Prelude (compile)
import SPLL.CompilerConfig (defaultCompilerConfig)
import ImpactManifest
import CompileStore (okDigest, newCompileRegistryAt, compileDigest, writeCompileCache, compileCacheStats, keptFingerprints)
import End2EndTesting (interpreterKey, pythonKey, juliaKey, loadCorpusPair, networkMocks)
import TestCaseParser (corpusPplPath, isProbTestCase, isCumulTestCase)

impactManifestTests :: TestTree
impactManifestTests = testGroup "ImpactManifest"
  [ testCase "an edited program's keys change and nothing else's do" editedProgramKeys
  , testCase "a pass is skipped on the next run, a changed key executes" passThenSkip
  , testCase "a failing check is not recorded" failureNotRecorded
  , testCase "NEST_FULL_TESTS mode executes a recorded check" fullModeExecutes
  , testCase "a batch executes only its changed members" batchRunsMisses
  , testCase "an action is skipped on a hit, and recorded only when it returns" actionPassThenSkip
  , testCase "an unreadable manifest is an empty one" corruptManifest
  , testCase "the interpreter closure is the interpreter, not the compiler" closureIsNarrow
  , testCase "a batch checked item by item records only the items that passed" itemsRecordedPerItem
  , testCase "the compile-digest cache hits on a return to a recent compiler, and keeps the last three" digestCacheFlipFlop
  , testCase "a slot hits on a return to a recent key, and keeps the last three" manifestFlipFlop
  , testCase "a v1 manifest is read as one key per slot" manifestV1Accepted
  ]

-- | Run a property once, quietly, and report whether it passed.
runProp :: Property -> IO Bool
runProp p = isSuccess <$> quickCheckWithResult stdArgs { chatty = False } p

-- | A property that counts its executions and has the given verdict.
counted :: IORef Int -> Bool -> Property
counted ref verdict = ioProperty $ do
  modifyIORef' ref (+ 1)
  return (counterexample "deliberate failure" (property verdict))

withManifest :: (FilePath -> IO a) -> IO a
withManifest k = withSystemTempDirectory "impact-manifest" (\d -> k (d </> "manifest"))

-- Acceptance (b) of the task: editing one corpus program (in a temp copy)
-- changes exactly that program's keys. Recomputing an unedited program's keys
-- from a fresh parse and compile reproduces them, which is the
-- non-deterministic-emission pitfall: if it failed, every run would be full.
editedProgramKeys :: IO ()
editedProgramKeys = withManifest $ \file -> do
  m <- openManifest file False
  editedPath <- corpusPplPath "discreteFloats"
  otherPath  <- corpusPplPath "addNormals"
  let tstOf path = take (length path - 4) path ++ ".tst"
  before   <- corpusKeys m (editedPath, tstOf editedPath)
  other    <- corpusKeys m (otherPath, tstOf otherPath)
  before'  <- corpusKeys m (editedPath, tstOf editedPath)
  other'   <- corpusKeys m (otherPath, tstOf otherPath)
  assertEqual "recompiling discreteFloats reproduces its keys" before before'
  assertEqual "recompiling addNormals reproduces its keys" other other'
  assertBool "every key is present" (all (/= Nothing) (before ++ other))
  src <- readFile editedPath
  _ <- evaluate (length src)
  tmp <- getTemporaryDirectory
  let copy = tmp </> "impactManifestEdited.ppl"
      edited = replaceOnce "0.5" "0.25" src
  assertBool "the edit applies" (edited /= src)
  writeFile copy edited
  after <- corpusKeys m (copy, tstOf editedPath)
  removeFile copy
  forM_ (zip3 ["interpreter", "python", "julia"] before after) $ \(lbl, b, a) ->
    assertBool ("the edited program's " ++ lbl ++ " key changes") (b /= a)
  where
    replaceOnce old new s = go s
      where go [] = []
            go str@(c:cs) | take (length old) str == old = new ++ drop (length old) str
                          | otherwise = c : go cs

corpusKeys :: Manifest -> (FilePath, FilePath) -> IO [Maybe String]
corpusKeys m pair = do
  (p, (_, _, _, tcs)) <- loadCorpusPair pair
  let c = compile defaultCompilerConfig p
      queries = filter (\x -> isProbTestCase x || isCumulTestCase x) tcs
  i  <- interpreterKey m p tcs (okDigest c)
  py <- pythonKey m (networkMocks p) c queries
  jl <- juliaKey m c queries (networkMocks p)
  return [i, py, jl]

passThenSkip :: IO ()
passThenSkip = withManifest $ \file -> do
  ran <- newIORef 0
  m1 <- openManifest file False
  ok1 <- runProp (cachedProperty m1 "G" "prog" (return (Just (hashKey ["a"]))) (counted ran True))
  ok1 @?= True
  writeManifest m1
  m2 <- openManifest file False
  ok2 <- runProp (cachedProperty m2 "G" "prog" (return (Just (hashKey ["a"]))) (counted ran True))
  ok2 @?= True
  readIORef ran >>= (@?= 1)
  manifestStats m2 >>= (@?= Map.fromList [("G", (0, 1))])
  -- the same slot under a different key (its program changed) executes
  _ <- runProp (cachedProperty m2 "G" "prog" (return (Just (hashKey ["b"]))) (counted ran True))
  readIORef ran >>= (@?= 2)
  -- the same key in another slot is a different check
  _ <- runProp (cachedProperty m2 "H" "prog" (return (Just (hashKey ["a"]))) (counted ran True))
  readIORef ran >>= (@?= 3)
  -- no key (the compile failed): always executes
  _ <- runProp (cachedProperty m2 "G" "prog" (return Nothing) (counted ran True))
  readIORef ran >>= (@?= 4)

failureNotRecorded :: IO ()
failureNotRecorded = withManifest $ \file -> do
  ran <- newIORef 0
  m1 <- openManifest file False
  ok <- runProp (cachedProperty m1 "G" "prog" (return (Just (hashKey ["a"]))) (counted ran False))
  ok @?= False
  writeManifest m1
  m2 <- openManifest file False
  ok' <- runProp (cachedProperty m2 "G" "prog" (return (Just (hashKey ["a"]))) (counted ran False))
  ok' @?= False
  readIORef ran >>= (@?= 2)

fullModeExecutes :: IO ()
fullModeExecutes = withManifest $ \file -> do
  ran <- newIORef 0
  m1 <- openManifest file False
  _ <- runProp (cachedProperty m1 "G" "prog" (return (Just (hashKey ["a"]))) (counted ran True))
  writeManifest m1
  full <- openManifest file True
  _ <- runProp (cachedProperty full "G" "prog" (return (Just (hashKey ["a"]))) (counted ran True))
  readIORef ran >>= (@?= 2)
  writeManifest full
  -- the full run's pass is still a pass for the next normal run
  m3 <- openManifest file False
  _ <- runProp (cachedProperty m3 "G" "prog" (return (Just (hashKey ["a"]))) (counted ran True))
  readIORef ran >>= (@?= 2)

batchRunsMisses :: IO ()
batchRunsMisses = withManifest $ \file -> do
  seen <- newIORef []
  let batch m items = runProp (cachedBatch m "J" [ (n, return (Just (hashKey [n, v])), n) | (n, v) <- items ]
                                 (\xs -> ioProperty (modifyIORef' seen (xs :) >> return (property True))))
  m1 <- openManifest file False
  _ <- batch m1 [("a", "1"), ("b", "1"), ("c", "1")]
  writeManifest m1
  m2 <- openManifest file False
  _ <- batch m2 [("a", "1"), ("b", "2"), ("c", "1")]
  _ <- batch m2 [("a", "1"), ("c", "1")]
  readIORef seen >>= (@?= [["b"], ["a", "b", "c"]])

-- 'cachedItems' (the live agreement sweep's chunks): the run says per item
-- whether it passed, and only those are recorded; an all-hit batch does not
-- call the run.
itemsRecordedPerItem :: IO ()
itemsRecordedPerItem = withManifest $ \file -> do
  seen <- newIORef []
  let items vs = [ (n, return (Just (hashKey [n, v])), n) | (n, v) <- vs ]
      run xs = modifyIORef' seen (xs :) >> return (map (/= "b") xs, length xs)
  m1 <- openManifest file False
  r1 <- cachedItems m1 "I" (items [("a", "1"), ("b", "1"), ("c", "1")]) 0 run
  r1 @?= (0, 3)
  writeManifest m1
  m2 <- openManifest file False
  r2 <- cachedItems m2 "I" (items [("a", "1"), ("b", "1"), ("c", "1")]) 0 run
  r2 @?= (2, 1)
  r3 <- cachedItems m2 "I" (items [("a", "1"), ("c", "1")]) (-1) run
  r3 @?= (2, -1)
  readIORef seen >>= (@?= [["b"], ["a", "b", "c"]])

-- 'cachedAction', the HUnit-shaped twin of 'cachedProperty': an assertion
-- fails by throwing, and a throw is not recorded.
actionPassThenSkip :: IO ()
actionPassThenSkip = withManifest $ \file -> do
  ran <- newIORef (0 :: Int)
  let act ok = do
        modifyIORef' ran (+ 1)
        if ok then return "ran" else throwIO (userError "deliberate failure")
      key = return (Just (hashKey ["a"]))
      failing m = try (cachedAction m "A" "bad" key (act False)) :: IO (Either SomeException (Either String String))
  m1 <- openManifest file False
  r1 <- cachedAction m1 "A" "prog" key (act True)
  r1 @?= Right "ran"
  f1 <- failing m1
  assertBool "the failing action throws" (either (const True) (const False) f1)
  writeManifest m1
  m2 <- openManifest file False
  r2 <- cachedAction m2 "A" "prog" key (act True)
  assertBool "a recorded pass is skipped" (either (const True) (const False) r2)
  _ <- failing m2
  readIORef ran >>= (@?= 3)
  manifestStats m2 >>= (@?= Map.fromList [("A", (1, 1))])

-- | A slot keeps the keys of its last three passes, most recent first: going
-- A -> B -> A (a revert, a branch switch and back) hits on the return, a hit
-- makes its key the most recent, and a key pushed out by three newer ones
-- misses. Each step is a run of its own (opened, checked, written back).
manifestFlipFlop :: IO ()
manifestFlipFlop = withManifest $ \file -> do
  let step k = do
        m <- openManifest file False
        r <- cachedAction m "A" "prog" (return (Just (hashKey [k]))) (return ())
        writeManifest m
        return (either (const True) (const False) r)
      expectHit k = step k >>= assertBool ("key " ++ k ++ " hits")
      expectMiss k = step k >>= assertBool ("key " ++ k ++ " misses") . not
  expectMiss "A"
  expectMiss "B"
  expectHit "A"
  expectHit "B"
  expectMiss "C"
  -- kept now: C, B, A
  expectHit "A"
  -- kept now: A, C, B
  expectMiss "D"
  -- kept now: D, A, C (B was pushed out)
  expectMiss "B"
  -- kept now: B, D, A
  expectHit "A"
  expectHit "D"
  expectMiss "C"
  rows <- drop 1 . lines <$> readFile file
  length rows @?= 3

manifestV1Accepted :: IO ()
manifestV1Accepted = withManifest $ \file -> do
  writeFile file (unlines ["nest-impact-manifest v1", "A/prog\t" ++ hashKey ["a"] ++ "\tabc1234"])
  m <- openManifest file False
  r <- cachedAction m "A" "prog" (return (Just (hashKey ["a"]))) (return ())
  r @?= Left "abc1234"
  writeManifest m
  header <- takeWhile (/= '\n') <$> readFile file
  header @?= "nest-impact-manifest v2"

corruptManifest :: IO ()
corruptManifest = withManifest $ \file -> do
  writeFile file "not a manifest\n"
  ran <- newIORef 0
  m <- openManifest file False
  _ <- runProp (cachedProperty m "G" "prog" (return (Just (hashKey ["a"]))) (counted ran True))
  readIORef ran >>= (@?= 1)
  writeManifest m
  exists <- doesFileExist file
  assertBool "the manifest is rewritten" exists
  m' <- openManifest file False
  _ <- runProp (cachedProperty m' "G" "prog" (return (Just (hashKey ["a"]))) (counted ran True))
  readIORef ran >>= (@?= 1)

-- M1's key: a change to the interpreter's sources invalidates interpreter
-- checks, a change to the compiler does not (its effect reaches the check
-- through the emitted IR, which is in the key already).
closureIsNarrow :: IO ()
closureIsNarrow = do
  let files = interpreterClosure
  assertBool "IRInterpreter is in its closure" ("nest-ir/src/IRInterpreter.hs" `elem` files)
  assertBool "RunCompiled (the run*C entry points) is in it" ("src/SPLL/RunCompiled.hs" `elem` files)
  assertBool "MockNN is in it" ("src/MockNN.hs" `elem` files)
  assertBool "PartitionPlan (the mock's slot layout) is in it" ("src/SPLL/PartitionPlan.hs" `elem` files)
  -- The compile driver and the compiler's semiring machinery are not: their
  -- effect on a check is the emitted IR, which the key holds already.
  forM_ [ "src/SPLL/IRCompiler.hs", "nest-ir/src/SPLL/IROptimizer.hs", "src/SPLL/Parser.hs", "nest-ir/src/SPLL/CodeGenPyTorch.hs"
        , "src/SPLL/Prelude.hs", "src/SPLL/AutoNeural.hs", "src/SPLL/Semiring.hs", "nest-ir/src/SPLL/IR/Semiring.hs"
        , "nest-ir/src/SPLL/IR/PResult.hs", "src/SPLL/CompilerConfig.hs" ] $ \f ->
    assertBool (f ++ " is not in the interpreter closure") (f `notElem` files)

-- | The persistent compile-digest cache (CompileStore) keeps the entries of
-- the last 'keptFingerprints' compilers: going A -> B -> A hits on the
-- return, and a compiler pushed out by three newer ones misses. Compilers are
-- stood in for by fingerprints. Under NEST_FULL_TESTS the cache is not read,
-- so only the misses are checked.
digestCacheFlipFlop :: IO ()
digestCacheFlipFlop = withManifest $ \file -> do
  full <- fullTestsRequested
  path <- corpusPplPath "discreteFloats"
  (p, _) <- loadCorpusPair (path, take (length path - 4) path ++ ".tst")
  let run fp = do
        reg <- newCompileRegistryAt fp file
        d <- compileDigest reg defaultCompilerConfig "discreteFloats" p
        stats <- compileCacheStats reg
        writeCompileCache reg
        return (d, stats)
      expectHit fp = do
        (d, stats) <- run fp
        if full then stats @?= (0, 1) else stats @?= (1, 0)
        return d
      expectMiss fp = do
        (d, stats) <- run fp
        stats @?= (0, 1)
        return d
  keptFingerprints @?= 3
  dA <- expectMiss "A"
  dB <- expectMiss "B"
  dA' <- expectHit "A"
  assertEqual "a hit answers the recorded digest" dA dA'
  assertEqual "the digest names the compile, not the compiler" dA dB
  _ <- expectMiss "C"
  _ <- expectMiss "D"
  -- kept now: D, C, A (B was pushed out)
  _ <- expectHit "A"
  _ <- expectMiss "B"
  -- kept now: B, A, D. A run that only hits makes its compiler the most
  -- recent too: A then outlives D through the next new compiler.
  _ <- expectHit "A"
  _ <- expectMiss "E"
  _ <- expectHit "A"
  _ <- expectMiss "D"
  return ()

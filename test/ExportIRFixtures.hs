{-# LANGUAGE ScopedTypeVariables #-}
-- | The export of the corpus's IR as fixtures for the IR suite (design
-- ir-self-contained-test-suite, S5): for each corpus program, the IR at the
-- handover ('SPLL.Prelude.compileHandover', default configuration), the
-- queries of its @.tst@ rows with the interpreter's answers, and its mock
-- networks as tables of the inputs those queries reached
-- ("SPLL.IR.Serialize"'s 'IRFixture'). @nest-ir-test@ runs every backend on
-- them against those answers, with nothing of the frontend in sight.
--
-- Fixtures are checked in and allowed to go stale (decision 1 of the
-- design): an export adds a fixture for a program that has none and rewrites
-- one that no longer parses (the IR format changed), and leaves every other
-- fixture alone, so a fixture keeps the shape the compiler emitted when it
-- was written. @NEST_EXPORT_IR_FIXTURES_REWRITE=1@ rewrites them all.
--
-- Opt-in, like the combination probe: @scripts/export-ir-fixtures.sh@ runs
-- this group with @NEST_EXPORT_IR_FIXTURES@ set to the fixture directory.
module ExportIRFixtures (exportIRFixtures, preludePrograms, programFixture, FixtureQueries(..)) where

import Control.Exception (SomeException, evaluate, try)
import Control.Monad (forM, unless)
import Data.IORef
import Data.List (isPrefixOf, nub)
import Data.Maybe (mapMaybe, catMaybes)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import System.Directory (createDirectoryIfMissing, doesFileExist)
import System.Environment (lookupEnv)
import System.FilePath ((</>), takeDirectory, splitDirectories)
import System.IO (hPutStrLn, stderr)
import System.IO.Unsafe (unsafePerformIO)
import System.Random (mkStdGen, randoms)
import System.Timeout (timeout)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (assertFailure, testCaseInfo)

import SPLL.TrySync (trySync)
import SPLL.Lang.Types (Program(..))
import SPLL.IR.Value
import SPLL.IntermediateRepresentation
import SPLL.IR.Neural (NeuralPrimitive(..), neuralOracle, lookupNeuralPrimitive, NeuralOracle, oracleSignatures)
import SPLL.IR.Serialize
import SPLL.IRTypeCheck (CheckedIR, checkedEnv, checkIR)
import SPLL.IRUtil (irEnvNodeCount)
import SPLL.IROptimizer (OptimizerConfig(..), defaultOptimizerConfig)
import SPLL.IRBackendPasses (scalarPasses, batchedPasses)
import SPLL.TestKit.Census (allBodies)
import ConstructCombinations (bodyFeatures)
import SPLL.Prelude (compileHandover)
import SPLL.CompilerConfig (CompilerConfig(..), defaultCompilerConfig)
import SPLL.Parser (tryParseProgram)
import IRInterpreter (generateDet, generateReplay)
import MockNN (programMockOracle)
import CorpusSweep (Corpus, CorpusEntry(..), corpusEntries, notSlowForCompileCost)
import TestCaseParser (TestCase(..), TstFile(..), parseTstFile, parseProgram)
import End2EndTesting (shapedCases, writeLogitsArgsFor, shapeNeuralTestCase)

-- | The opt-in group: empty unless @NEST_EXPORT_IR_FIXTURES@ names the
-- fixture directory (@nest-ir/test/fixtures@).
exportIRFixtures :: Corpus -> IO TestTree
exportIRFixtures corpus = do
  out <- lookupEnv "NEST_EXPORT_IR_FIXTURES"
  return $ testGroup "Export" [ testCaseInfo "IRFixtures" (export dir) | Just dir <- [out] ]
  where
    export dir = do
      rewrite <- (== Just "1") <$> lookupEnv "NEST_EXPORT_IR_FIXTURES_REWRITE"
      let pathOf e = dir </> "corpus" </> topicOf (cePpl e) </> (ceName e ++ ".fixture")
      -- What the fixtures already there cover (all of them, on a rewrite,
      -- are written anew, so they cover nothing yet).
      existing <- if rewrite then return [] else
        fmap catMaybes $ forM (corpusEntries corpus) $ \e -> do
          ok <- doesFileExist (pathOf e)
          if not ok then return Nothing else do
            r <- try (readFile (pathOf e) >>= \t -> evaluate (forceList (either (const []) fixtureFeatures (parseFixture t))))
            return $ case r of
              Right fs@(_ : _) -> Just (ceName e, fs)
              Right [] -> Nothing
              Left (_ :: SomeException) -> Nothing
      let covered0 = Set.fromList (concatMap snd existing)
          have = Set.fromList (map fst existing)
          candidates = [ e | e <- corpusEntries corpus, notSlowForCompileCost e, ceName e `Set.notMember` have ]
      measured <- fmap catMaybes $ forM candidates $ \e -> do
        r <- timeout compileMicros (trySync (evaluate (measure e (compileHandover defaultCompilerConfig (ceProgram e)))))
        return $ case r of
          Just (Right (Just (nodes, fs))) -> Just (e, nodes, fs)
          Just (Left (_ :: SomeException)) -> Nothing
          _ -> Nothing
      -- The acceptance programs are exported whatever their size.
      let mandatory = [ m | m@(e, _, _) <- measured, ceName e `elem` acceptancePrograms ]
          chosen = cover covered0 mandatory [ (e, n, fs) | (e, n, fs) <- measured, n <= nodeCap ]
          missing = [ a | a <- acceptancePrograms, a `notElem` map fst existing
                        , a `notElem` [ ceName e | (e, _, _) <- measured ] ]
          uncoverable = Set.size (Set.unions [ Set.fromList fs | (_, _, fs) <- measured ]
                                  `Set.difference` Set.unions (covered0 : [ Set.fromList fs | (e, _, fs) <- measured, ceName e `elem` map ceName chosen ]))
      corpusN <- forM chosen $ \e ->
        exportOne True (pathOf e) (ceName e) defaultCompilerConfig (ceProgram e) (shapedCases e) []
      kiN <- knownIssuesPins >>= mapM (\(name, p, rows) ->
        exportOne rewrite (dir </> "known-issues" </> (name ++ ".fixture")) name defaultCompilerConfig p rows [])
      preN <- forM preludePrograms $ \(name, isBatched, src) -> case tryParseProgram "" src of
        Left err -> return (name ++ ": parse error " ++ show err)
        Right p -> exportOne rewrite (dir </> "prelude" </> (name ++ ".fixture")) name
                     defaultCompilerConfig{batched = isBatched} p [] []
      let report = corpusN ++ kiN ++ preN
          tally = Map.toList (Map.fromListWith (+) [ (takeWhile (/= ' ') (drop 1 (dropWhile (/= ' ') r)), 1 :: Int) | r <- report ])
      mapM_ (hPutStrLn stderr) [ r | r <- report, not (isPlain r) ]
      unless (null missing) $
        assertFailure ("acceptance programs without a fixture (no handover IR): " ++ unwords missing)
      let summary = unlines $
            [ "corpus: " ++ show (length existing) ++ " fixtures kept, " ++ show (length measured) ++ " of "
              ++ show (length candidates) ++ " other programs compiled, " ++ show (length chosen) ++ " chosen to cover "
              ++ show (Set.size (Set.unions [ Set.fromList fs | (_, _, fs) <- measured ] `Set.union` covered0)) ++ " features"
              ++ " (" ++ show uncoverable ++ " only in programs above " ++ show nodeCap ++ " IR nodes)" ]
            ++ [ k ++ ": " ++ show n | (k, n) <- tally ]
      hPutStrLn stderr summary
      return summary
    isPlain r = any (`elem` words r) ["written", "kept"]
    topicOf path = case reverse (splitDirectories (takeDirectory path)) of
      (t : _) -> t
      [] -> "."
    measure e r = case r of
      Left _ -> Nothing
      Right checked -> let fs = forceList (checkedFeatures (Set.fromList [ n | (n, _, _) <- neurals (ceProgram e) ]) checked)
                       in length fs `seq` Just (irEnvNodeCount (checkedEnv checked), fs)
    forceList xs = foldr seq () xs `seq` xs

-- | The corpus programs that always get a fixture: the acceptance programs
-- of task construct-certification-misses-construct-combinations, each found
-- a combination bug in a backend. And @tensorInputRank2Discrete@, the rank-2
-- network input "TestFixtures" checks the harness's literals on, which adds
-- no construct pair and so would not be chosen.
acceptancePrograms :: [String]
acceptancePrograms = ["guardSelectOverTupleResult", "adtCtorTestBehindEqGuardsAccessor", "intProductLetInComprehensionIterable", "tensorInputRank2Discrete"]

-- | A program whose handover IR is larger is not exported: the largest
-- reach millions of nodes (tens of MB of fixture), and the few construct
-- pairs only they have are left to the live sweep.
nodeCap :: Int
nodeCap = 6000

-- | What a fixture is chosen for (the design's fallback when one fixture
-- per program is too large: one fixture per construct-pair signature): the
-- parent/child construct pairs ("ConstructCombinations"' edges) and the
-- known bug shapes of every body, on the IR the scalar and the batched
-- backends get.
checkedFeatures :: Set.Set String -> CheckedIR -> [String]
checkedFeatures nets checked =
  nub (map ("scalar " ++) (rawFeatures (checkedEnv (scalarPasses defaultOptimizerConfig nets checked)))
       ++ map ("batched " ++) (rawFeatures (checkedEnv (batchedPasses defaultOptimizerConfig nets checked))))
  where
    rawFeatures e@(IREnv _ adtDecls _) =
      [ f | f <- bodyFeatures adtDecls (allBodies e), not ("ctx " `isPrefixOf` f) ]

fixtureFeatures :: IRFixture -> [String]
fixtureFeatures fx = either (const []) (checkedFeatures (Set.fromList (map tnName (fxNeurals fx))))
  (checkIR (oracleSignatures (fixtureOracle fx)) (fxEnv fx))

-- | Greedy weighted set cover: the mandatory programs, then repeatedly the
-- program adding the most features not yet covered per IR node, until none
-- adds any.
cover :: Set.Set String -> [(CorpusEntry, Int, [String])] -> [(CorpusEntry, Int, [String])] -> [CorpusEntry]
cover covered0 mand cands = go covered1 (map fst3 mand) rest
  where
    mandatory = map fst3 mand
    rest = [ (e, n, Set.fromList fs) | (e, n, fs) <- cands, ceName e `notElem` map ceName mandatory ]
    covered1 = Set.unions (covered0 : [ Set.fromList fs | (_, _, fs) <- mand ])
    fst3 (e, _, _) = e
    go covered acc cs =
      let scored = [ (fromIntegral (Set.size new) / fromIntegral (n + 500) :: Double, c)
                   | c@(_, n, fs) <- cs, let new = fs `Set.difference` covered, not (Set.null new) ]
      in case scored of
           [] -> reverse acc
           _ -> let (_, best@(e, _, fs)) = maximumOn fst scored
                in go (covered `Set.union` fs) (e : acc) [ c | c@(e', _, _) <- cs, ceName e' /= ceName (fst3 best) ]
    maximumOn f = foldr1 (\x y -> if f x >= f y then x else y)

-- | The known-issues pins whose @backends:@ header named Python before the
-- header was retired (S6): a Python check was the reason to list it, so the
-- IR suite runs it on every backend as a fixture (the pins themselves stay
-- in the compiler's suite, which checks them on the interpreter).
knownIssuesPins :: IO [(String, Program, [TestCase])]
knownIssuesPins = do
  let dir = "test" </> "cases" </> "known-issues"
  fmap catMaybes $ forM pinNames $ \name -> do
    tst <- parseTstFile (dir </> (name ++ ".tst"))
    p <- parseProgram (dir </> (name ++ ".ppl"))
    return (Just (name, p, map (shapeNeuralTestCase p) (tstCases tst)))
  where
    pinNames =
      [ "appendOntoRecursiveRandomListNoProbability"
      , "observeContinuousEqualsChainDim"
      , "perValueVetoComplementCancelsConfidentNetwork"
      , "sqInverseDropsNonpositivePreimages" ]

-- | The programs @nest-ir-test@'s runtime tests ("TestPythonPrelude") run,
-- and whether each is compiled for the batched backend. Their checks are
-- written against the emitted module, so the fixtures carry no queries.
preludePrograms :: [(String, Bool, String)]
preludePrograms =
  [ ("thetaMixtureExpNormal", False, "main th = if Uniform < (theta th @ 0) then exp (Normal * 0.5 + 1.0) else Normal * 2.0")
  , ("thetaMixtureExpNormalBatched", True, "main th = if Uniform < (theta th @ 0) then exp (Normal * 0.5 + 1.0) else Normal * 2.0")
  , ("agreementOfTwoNetworks", False, unlines
      [ "neural camNN   :: (Symbol -> Int) of [0, 1, 2, 3]"
      , "neural depthNN :: (Symbol -> Int) of [0, 1, 2, 3]"
      , "main img depth ="
      , "  draw v = camNN img in"
      , "  draw w = depthNN depth in"
      , "  if v == w then right v else left ()" ])
  , ("affineNormal", False, "main = Normal * 2.0 + 1.0")
  , ("normalTailBatched", True, "main = Normal > 3.7")
  , ("headOfAdtListBatched", True,
      "data Pt = MkPt x::Float, b::Bool\n\
      \main = case (if Uniform > 0.88 then [MkPt 0.05 True, MkPt 6.2 False] else [MkPt 1.0 (Uniform < 0.86)]) of { p : _ -> p; [] -> MkPt 0.0 False }")
  , ("headOfEitherListBatched", True,
      "main = case (if Uniform < 0.5 then [left True, right False] else [left (Uniform < 0.5)]) of { e : _ -> e; [] -> right False }")
  ]

-- | The fixtures whose replayed queries a text backend is known to answer
-- differently from the interpreter (both draw the same stream in another
-- order or number), by the docs-repo ticket of each family. Written into a
-- fixture when it is exported; the sweep fails when one starts to agree.
-- A query index counts in the fixture's 'fxQueries'.
knownFixtureFailures :: [(String, [ExpectedFailure])]
knownFixtureFailures =
  [ ("or", textBackends shortCircuit [4])
  , ("lessThan", textBackends shortCircuit [4])
  , ("uniformConjunctParamEquality", textBackends shortCircuit [5])
  , ("andInsideListOverDraws", textBackends shortCircuit [2])
  , ("uniformConjunctWithRecursiveCall", textBackends shortCircuit [3, 4])
  , ("mapPartialApplicationRandomList", textBackends uncurried [3])
  , ("mapPartialApplicationParameterRandomList", textBackends uncurried [4, 5])
  , ("arrowApplyLetBoundCurriedRandomFunction", textBackends uncurried [7])
  , ("neuralReadAtWitnessedCombination", textBackends consOrder [2])
  , ("writeLogits_continuous_under_sum", textBackends consOrder [4])
  -- Found by the live agreement sweep ("LiveAgreement", task
  -- ir-self-contained-test-suite-s6-live-agreement-sweep) on the corpus
  -- programs the export does not cover. Each was confirmed by replaying the
  -- interpreter on the IR rewritten as the backends evaluate it (the IR
  -- fuzzer's 'shortCircuit' and 'consHeadFirst'), which then agreed; the
  -- Python-only rows by reading the emitted module.
  , ("and", textBackends shortCircuit [4])
  , ("strictLessThanChainShared", textBackends shortCircuit [3, 4])
  , ("pointFreeAliasChainCalledTwice", textBackends shortCircuit [3])
  , ("drawChainExceedsStaticBlocks", textBackends shortCircuit [0])
  , ("showcase_poe_with_prior", textBackends shortCircuit [5])
  , ("connectiveOfUntaggedRandomBools", textBackends shortCircuit [4])
  , ("clevrSceneEnumAttrs", textBackends consOrder [5])
  , ("drawBoundListElementGuardsEmptyTail", textBackends consOrder [2])
  -- (Uniform < 0.4) : coins, a drawn head onto a recursive tail; recognised by
  -- that shape and the differing draw counts, not replayed head-first.
  , ("enumeratedDrawBesideRecursiveCall", textBackends consOrder [5])
  , ("drawSingleReadInPlaceMap", textBackends consOrder [3])
  -- 8.306 = 10 - exp 0.527, the second normal of the stream.
  , ("flippedCdfCertainList", textBackends consOrder [2])
  , ("listOfFieldReads", textBackends consOrder [6])
  , ("map", textBackends consOrder [9])
  , ("mapClosureOverParameterRandomList", textBackends consOrder [4, 5])
  , ("mapMultList", textBackends consOrder [6])
  , ("neuralReadAtRecursiveListWalk", textBackends consOrder [3])
  , ("partialInjFMapPlus", textBackends consOrder [11])
  -- A drawn list of two Normals or records: 0.527 and -0.384, the first normals of the
  -- stream, swapped.
  , ("constructorTestOfListElement", textBackends consOrder [2])
  , ("headAndTailOfArgumentField", textBackends consOrder [2])
  , ("headBesideBranchOnItsField", textBackends consOrder [4])
  , ("headAndTailOfFieldThroughHelper", textBackends consOrder [2])
  , ("headAndTailOfDestructuredDraw", textBackends consOrder [3])
  , ("headAndTailOfMatchedTail", textBackends consOrder [3])
  , ("headAndTailOfTupleField", textBackends consOrder [5])
  , ("isNullAndHeadOfTupleField", textBackends consOrder [5])
  , ("accessorOfHeadOfRandomList", textBackends consOrder [3])
  , ("objectListHeadWriteLogits", textBackends consOrder [6])
  , ("mapPartialApplicationOverDrawnRandomList", textBackends uncurried [3])
  , ("mapPartialApplicationOverSharedDraw", textBackends uncurried [0, 1, 2, 3])
  , ("mapPartialApplicationAliasedParam", textBackends uncurried [3])
  , ("planRecursiveHelperOnDrawnRead", [ExpectedFailure "python" pythonHoist [7]])
  , ("planRecursiveHelperOnInlineRead", [ExpectedFailure "python" pythonHoist [7]])
  -- The fields of a network's object: those whose draw Python spills into statements
  -- come before the ones left in the expression (a lottery of two constructors is one
  -- conditional expression). Julia keeps the order.
  , ("accessorOfWideScene", [ExpectedFailure "python" pythonHoist [4]])
  , ("caseOnAccessorOfWideScene", [ExpectedFailure "python" pythonHoist [4]])
  , ("countConditionalComposedHelperSceneEdit", [ExpectedFailure "python" pythonHoist [2]])
  , ("crossSlotConditionalSceneEditExceedsParserNesting", [ExpectedFailure "python" pythonHoist [1, 2, 3]])
  , ("crossSlotIntFieldSwapPassThroughSlot", [ExpectedFailure "python" pythonHoist [13]])
  , ("crossSlotIntFieldSwapSceneEdit", [ExpectedFailure "python" pythonHoist [10]])
  , ("planEnumContRec", [ExpectedFailure "python" pythonHoist [4]])
  , ("planEnumRecChain", [ExpectedFailure "python" pythonHoist [8]])
  , ("planEnumRecChainMaterialized", [ExpectedFailure "python" pythonHoist [8]])
  , ("planEnumRecDeepOne", [ExpectedFailure "python" pythonHoist [2]])
  , ("planEnumRecDeepScan", [ExpectedFailure "python" pythonHoist [4]])
  , ("planOverBudgetIntMult", [ExpectedFailure "python" pythonHoist [2]])
  ]
  where
    textBackends ticket qs = [ ExpectedFailure b ticket qs | b <- ["python", "julia"] ]
    shortCircuit = "ir-and-or-strict-in-interpreter-short-circuit-in-backends"
    uncurried = "text-backends-uncurry-lambdas-and-application-chains"
    consOrder = "interpreter-cons-evaluates-its-tail-before-its-head"

pythonHoist :: String
pythonHoist = "python-let-hoisting-reorders-draws"

-- | Write one program's fixture (unless one is there and parses, see the
-- module header). Answers one report line, @name: <outcome>@.
exportOne :: Bool -> FilePath -> String -> CompilerConfig -> Program -> [TestCase] -> [ExpectedFailure] -> IO String
exportOne rewrite path name conf p rows expected = do
  exists <- doesFileExist path
  keep <- if not exists || rewrite then return False else do
    txt <- readFile path
    r <- try (evaluate (either (const False) (const True) (parseFixture txt)))
    return (either (\(_ :: SomeException) -> False) id r)
  if keep then return (name ++ ": kept") else do
    built <- programFixture AllQueries name conf p rows expected
    case built of
      Left why -> return (name ++ ": skipped (" ++ why ++ ")")
      Right fx -> do
        let txt = serializeFixture fx
        -- A fixture that does not read back is a format bug, not a fixture.
        case parseFixture txt of
          Left e -> return (name ++ ": skipped (does not round-trip: " ++ take 200 e ++ ")")
          Right _ -> do
            createDirectoryIfMissing True (takeDirectory path)
            writeFile path txt
            return (name ++ ": written")

-- | Which queries a fixture holds: every one ('AllQueries': the rows'
-- p()/cdf() and writeLogits queries and the replayed generate queries), or
-- only the p()/cdf() queries of @main@ ('MainQueries', all the batched
-- backend answers).
data FixtureQueries = AllQueries | MainQueries
  deriving (Eq, Show)

-- | One program's fixture, in memory: the handover IR under the
-- configuration, the queries of its rows with the interpreter's answers, its
-- networks as the tables those queries reached, and the expected failures
-- (the given ones and 'knownFixtureFailures'' entries for the name). 'Left'
-- says why there is none: the compile exceeded its time, crashed or was
-- refused outright.
programFixture :: FixtureQueries -> String -> CompilerConfig -> Program -> [TestCase] -> [ExpectedFailure] -> IO (Either String IRFixture)
programFixture which name conf p rows expected = do
  compiled <- timeout compileMicros (trySync (evaluate (forceE (compileHandover conf p))))
  case compiled of
    Nothing -> return (Left ("compile exceeded " ++ show (compileMicros `div` 1000000) ++ " s"))
    Just (Left (e :: SomeException)) -> return (Left ("compile crashed: " ++ take 200 (show e)))
    Just (Right (Left err)) -> return (Left ("compile refused: " ++ take 200 (show err)))
    Just (Right (Right checked)) -> do
      (oracle, tables) <- recordingOracle p
      let queryRows = if which == AllQueries then rows else filter isMainQuery rows
      qs <- fmap concat (mapM (rowQueries oracle checked p) (zip [0 ..] queryRows))
      gens <- if which == AllQueries
                then fmap catMaybes (mapM (generateQuery oracle checked) (zip [0 ..] (generateParams rows)))
                else return []
      recordPassedReplays oracle (Set.fromList [ n | (n, _, _) <- neurals p ]) checked (qs ++ gens)
      tabs <- tables
      return (Right IRFixture { fxName = name, fxEnv = checkedEnv checked, fxNeurals = tabs
                              , fxQueries = qs ++ gens
                              , fxExpectedFailures = expected ++ mapMaybe (replayedOnly (qs ++ gens)) (concat (lookup name knownFixtureFailures)) })

  where
    -- A changed draw order shows only where the draws are replayed. The index of such a
    -- query shifts by the rows before it that ran out of time, so its entry may list several.
    replayedOnly qs e
      | efTicket e /= pythonHoist = Just e
      | otherwise = case [ j | j <- efQueries e, q <- take 1 (drop j qs), fqKind q `elem` [QGenerate, QWriteLogits] ] of
          [] -> Nothing
          js -> Just e { efQueries = js }
    forceE r = length (either show (show . checkedEnv) r) `seq` r
    isMainQuery tc = case tc of
      ProbTestCase {} -> True
      CumulTestCase {} -> True
      _ -> False

-- | A replayed query is judged against the interpreter on the IR the scalar
-- backends get (after the passes, see "SPLL.TestKit.Fixtures"), not on the
-- handover IR its answer was recorded on: the optimizer may drop or move a
-- draw, and so the replay may reach a network at inputs the handover's
-- replay never asked for. Replaying it here too, at -O2 and -O0, puts those
-- inputs into the tables.
recordPassedReplays :: NeuralOracle -> Set.Set String -> CheckedIR -> [FixtureQuery] -> IO ()
recordPassedReplays oracle nets checked qs
  | Set.null nets = return ()
  | otherwise = sequence_
      [ timeout queryMicros (trySync (evaluate (length (show (generateReplay oracle env (fqDraws q) (map IRConst (fqArgs q)) body)))))
          >>= \(_ :: Maybe (Either SomeException Int)) -> return ()
      | conf <- [defaultOptimizerConfig, defaultOptimizerConfig{optLevel = 0}]
      , let env = scalarPasses conf nets checked
      , q <- qs, fqKind q `elem` [QGenerate, QWriteLogits]
      , body <- bodyOf (checkedEnv env) q ]
  where
    bodyOf env q = [ b | g <- groupsOf env, groupName g == fqGroup q
                       , Just (b, _) <- [if fqKind q == QGenerate then genFun g else writeLogitsFun g] ]

compileMicros :: Int
compileMicros = 120 * 1000 * 1000

queryMicros :: Int
queryMicros = 20 * 1000 * 1000

-- | The mock oracle of a program, recording every input a network is asked
-- for, and the tables it recorded so far.
recordingOracle :: Program -> IO (NeuralOracle, IO [TabulatedNeural])
recordingOracle p = do
  ref <- newIORef Map.empty
  let base = programMockOracle p
      names = [ n | (n, _, _) <- neurals p ]
      wrap n prim = prim { neuralEval = \v -> unsafePerformIO $ do
        let o = neuralEval prim v
        _ <- evaluate (length (show o))
        modifyIORef' ref (Map.insertWith (\_ old -> old) (n, show v) (v, o))
        return o }
      oracle = neuralOracle [ (n, wrap n prim) | n <- names, Just prim <- [lookupNeuralPrimitive n base] ]
      tables = do
        m <- readIORef ref
        return [ TabulatedNeural n (neuralSignature prim) [ io | ((n', _), io) <- Map.toList m, n' == n ]
               | n <- names, Just prim <- [lookupNeuralPrimitive n base] ]
  return (oracle, tables)

-- | One query per row the interpreter answers deterministically: p() and
-- cdf() rows on @main@, writeLogits rows on their target (replayed, since a
-- dead arm's slots draw noise). @argmax_p@ rows are a sampling loop, not a
-- query, and are left out.
rowQueries :: NeuralOracle -> CheckedIR -> Program -> (Int, TestCase) -> IO [FixtureQuery]
rowQueries oracle checked p (i, tc) = case tc of
  ProbTestCase _ sample params _ _ -> det QProbability probFun (sample : params)
  CumulTestCase _ sample params _ -> det QIntegrate integFun (sample : params)
  WriteLogitsLengthTestCase _ target args _ -> replay target (writeLogitsArgsFor p args)
  WriteLogitsSlotTestCase _ target args _ _ -> replay target (writeLogitsArgsFor p args)
  ArgmaxPTestCase {} -> return []
  where
    env = checkedEnv checked
    det kind sel args = case sel (lookupIREnv "main" env) of
      Nothing -> return []
      Just (body, _) -> answer (either VError id (generateDet oracle checked (map IRConst args) body))
                          >>= \ma -> return [ FixtureQuery "main" kind args ([], []) a | Just a <- [ma] ]
    replay target args = case [ g | g <- groupsOf env, groupName g == target ] of
      (g : _) | Just (body, _) <- writeLogitsFun g -> do
        let ds = drawStreams (1000 + i)
        a <- answer (replayAnswer (generateReplay oracle checked ds (map IRConst args) body))
        return [ FixtureQuery target QWriteLogits args ds v | Just v <- [a] ]
      _ -> return []

-- | A generate query per distinct parameter list of the rows (at most two),
-- replayed from fixed draw streams.
generateQuery :: NeuralOracle -> CheckedIR -> (Int, [IRValue]) -> IO (Maybe FixtureQuery)
generateQuery oracle checked (j, params) = case genFun (lookupIREnv "main" (checkedEnv checked)) of
  Nothing -> return Nothing
  Just (body, _) -> do
    let ds = drawStreams j
    a <- answer (replayAnswer (generateReplay oracle checked ds (map IRConst params) body))
    return (fmap (FixtureQuery "main" QGenerate params ds) a)

generateParams :: [TestCase] -> [[IRValue]]
generateParams rows = take 2 (nubShow ([ ps | ProbTestCase _ _ ps _ _ <- rows ] ++ [ ps | CumulTestCase _ _ ps _ <- rows ]))
  where nubShow xs = [ x | (k, x) <- zip [0 :: Int ..] xs, show x `notElem` map show (take k xs) ]

replayAnswer :: Either String (IRValue, Int) -> IRValue
replayAnswer (Right (v, n)) = VTuple (VInt n) v
replayAnswer (Left e) = VError e

-- | Force an answer under the query timeout; 'Nothing' if it overran or
-- crashed, or holds a closure, which no backend prints in a form to compare
-- (such a query is left out of the fixture).
answer :: IRValue -> IO (Maybe IRValue)
answer v = do
  r <- timeout queryMicros (trySync (evaluate (length (show v) `seq` v)))
  return $ case r of
    Just (Right v') | not (hasClosure v') -> Just v'
    Just (Right _) -> Nothing
    Just (Left (_ :: SomeException)) -> Nothing
    Nothing -> Nothing
  where
    hasClosure x = case x of
      VClosure {} -> True
      VTuple a b -> hasClosure a || hasClosure b
      VEither (Left a) -> hasClosure a
      VEither (Right b) -> hasClosure b
      VList l -> any hasClosure (listValues l)
      VADT _ fs -> any hasClosure fs
      VTensor _ xs -> any hasClosure xs
      _ -> False
    listValues (ListCont a as) = a : listValues as
    listValues _ = []

-- | Uniform and normal draw streams, fixed per seed. Long enough for the
-- corpus's recursive generators; a run past the end is the answer "draw
-- stream exhausted", which a backend must reproduce.
drawStreams :: Int -> ([Double], [Double])
drawStreams seed = (take n us, take n (boxMuller (drop n us)))
  where
    n = 256
    us = randoms (mkStdGen (20261216 + seed)) :: [Double]
    boxMuller (a : b : rest) = sqrt (-2 * log (1 - a)) * cos (2 * pi * b) : boxMuller rest
    boxMuller _ = []

groupsOf :: IREnv -> [IRFunGroup]
groupsOf (IREnv gs _ _) = gs

-- | The runtimes' names against the code generators' reserved-name lists
-- (design @ir-self-contained-test-suite@, S3): what @pythonLib.py@,
-- @pythonLibBatched.py@ and @juliaLib.jl@ define must be escaped by the
-- backends, and the escaped Julia set is exactly @juliaLib.jl@'s exports.
-- Read from the runtime files of this package; nothing from the frontend.
module TestRuntimeNames (runtimeNameTests) where

import Control.Monad (forM_)
import Data.List (isPrefixOf, nub, sort)
import System.Exit (ExitCode(..))
import System.FilePath ((</>))
import System.Process (readProcessWithExitCode)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, assertBool, assertEqual, assertFailure)

import SPLL.ReservedNames (pythonRuntimeClassNames, pythonReservedIdentifiers, juliaRuntimeNames)
import SPLL.TestKit.Runner (runtimeDir)

runtimeNameTests :: TestTree
runtimeNameTests = testGroup "runtime names"
  [ testCase "every class the Python runtimes define is escaped by the Python backend" $ do
      rt <- runtimeDir
      -- A group or constructor class spelled like a runtime class replaced it
      -- for the whole module (a definition `t` broke every tuple).
      forM_ ["pythonLib.py", "pythonLibBatched.py"] $ \lib -> do
        src <- readFile (rt </> lib)
        -- A leading underscore is refused in SPLL source, so a private class
        -- (the recursion memo's _MemoScope) cannot be clashed with.
        let defined = [ c | l <- lines src, Just rest <- [stripPrefix' "class " l]
                          , let c = takeWhile (`notElem` "(: ") rest, take 1 c /= "_" ]
        assertBool ("no classes found in " ++ lib) (not (null defined))
        forM_ defined $ \c ->
          assertBool (lib ++ " defines class " ++ c ++ ", missing from pythonRuntimeClassNames")
                     (c `elem` pythonRuntimeClassNames)
  , testCase "every name the Python runtimes star-import, and every builtin, is escaped by the Python backend" $ do
      rt <- runtimeDir
      -- Task python-runtime-name-shadowing: a user parameter `randn` shadowed
      -- the runtime's draw; a definition `randn` replaced it at module scope.
      -- The escaped set is hand-maintained (emitted code must not depend on
      -- the build machine's Python), so this asks the Python at hand for the
      -- real surface. pythonLibBatched imports torch, so its top-level names
      -- are read with `ast` instead of importing it; it has no star imports.
      (code, out, err) <- readProcessWithExitCode "python3" ["-c", pythonSurfaceScript rt] ""
      case code of
        ExitFailure _ -> assertFailure ("could not list the Python runtime surface:\n" ++ err)
        ExitSuccess -> do
          let surface = lines out
          assertBool "the Python surface listing is implausibly short" (length surface > 100)
          let missing = [ n | n <- surface, n `notElem` pythonReservedIdentifiers ]
          assertBool ("in scope in every emitted Python module but not escaped by pyMangle \
                      \(add to SPLL.ReservedNames.pythonRuntimeValueNames or pythonBuiltinNames): "
                      ++ unwords missing)
                     (null missing)
      -- The names the emitted header imports itself.
      forM_ ["functools", "math", "torch", "Module"] $ \n ->
        assertBool (n ++ " is imported by the emitted header but not escaped") (n `elem` pythonReservedIdentifiers)
  , testCase "the Julia backend escapes exactly juliaLib's exports" $ do
      rt <- runtimeDir
      src <- readFile (rt </> "juliaLib.jl")
      let exportLines = [ rest | l <- lines src, Just rest <- [stripPrefix' "export " l] ]
          trimmed = [ n | l <- exportLines, n <- words (map (\c -> if c == ',' then ' ' else c) l), isIdent n ]
          isIdent n = not (null n) && all (\c -> c == '_' || c `elem` ['a'..'z'] || c `elem` ['A'..'Z'] || c `elem` ['0'..'9']) n
      assertBool "no exports found in juliaLib.jl" (not (null trimmed))
      assertEqual "juliaLib.jl's export list and SPLL.ReservedNames.juliaRuntimeNames differ"
                  (sort (nub trimmed)) (sort (nub juliaRuntimeNames))  ]
  where
    stripPrefix' pre str = if pre `isPrefixOf` str then Just (drop (length pre) str) else Nothing

-- Prints, one per line, every non-underscore name `from pythonLib import *`
-- and `from pythonLibBatched import *` bring into the emitted module, and
-- every builtin. Run from the project root, where the test suite runs.
pythonSurfaceScript :: FilePath -> String
pythonSurfaceScript rt = unlines
  [ "import ast, builtins, sys"
  , "sys.path.insert(0, " ++ show rt ++ ")"
  , "import pythonLib"
  , "names = set(getattr(pythonLib, '__all__', None) or dir(pythonLib))"
  , "tree = ast.parse(open(" ++ show (rt </> "pythonLibBatched.py") ++ ").read())"
  , "for node in tree.body:"
  , "    if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):"
  , "        names.add(node.name)"
  , "    elif isinstance(node, (ast.Assign, ast.AnnAssign, ast.AugAssign)):"
  , "        for target in (node.targets if isinstance(node, ast.Assign) else [node.target]):"
  , "            names.update(n.id for n in ast.walk(target) if isinstance(n, ast.Name))"
  , "    elif isinstance(node, (ast.Import, ast.ImportFrom)):"
  , "        assert not any(a.name == '*' for a in node.names), 'pythonLibBatched grew a star import'"
  , "        names.update((a.asname or a.name).split('.')[0] for a in node.names)"
  , "names.update(dir(builtins))"
  , "print('\\n'.join(sorted(n for n in names if not n.startswith('_'))))"
  ]

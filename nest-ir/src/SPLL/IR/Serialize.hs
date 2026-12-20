-- | Text serialization of the IR, for fixtures that are checked in (task
-- ir-self-contained-test-suite-s4-ir-serialization).
--
-- The format is the Haskell 'Show' syntax of the IR types, laid out over
-- several lines so a change to one subterm is one changed line in a diff,
-- behind a version header. The parser is the types' derived 'Read' (whitespace
-- is free in it), so a printer and a parser cannot disagree about the
-- grammar: the grammar is the data declarations. Consequences, by design:
--
-- * A fixture goes stale when a constructor is added, removed or renamed or a
--   field changes type: it then fails to parse and 'parseFixture' says so
--   (decision 1 of design ir-self-contained-test-suite: stale fixtures fail
--   loudly and are regenerated).
-- * 'Double's round-trip exactly (@Infinity@ and @NaN@ included, but a @NaN@
--   is never 'Eq' to itself, so a property over values compares non-NaN ones).
-- * Only values that 'Show' can print are serializable. A 'VClosure' is
--   serializable (its environment is IR). The interpreter's answers are
--   'IRValue's, so they are.
--
-- A fixture carries what S5 needs: the IR env at the handover point, the
-- queries with the interpreter's answers, and the neural oracle as a table.
module SPLL.IR.Serialize
  ( -- * Generic
    renderIR
  , parseIR
    -- * Environments
  , serializeEnv
  , parseEnv
    -- * Fixtures
  , IRFixture(..)
  , FixtureQuery(..)
  , QueryKind(..)
  , ExpectedFailure(..)
  , TabulatedNeural(..)
  , fixtureOracle
  , fixtureFormatVersion
  , serializeFixture
  , parseFixture
  ) where

import Data.Char (isSpace)
import Data.List (intercalate, isPrefixOf)
import Text.Read (readEither)

import SPLL.IntermediateRepresentation
import SPLL.IR.Neural (NeuralOracle, NeuralPrimitive(..), neuralOracle)
import SPLL.IR.Type (IRType)

-- ---------------------------------------------------------------------------
-- Layout

-- | A token of 'Show' output.
data Tree = Atom String
          | Group Char [[Tree]] Char   -- ^ open, comma-separated items, close

width :: Int
width = 100

-- | The deepest indentation. Compiled IR nests hundreds of levels deep, and
-- indenting every level made a fixture mostly spaces (13x its content on the
-- corpus); below this column a level is still a line of its own, so a change
-- is still a local diff.
maxIndent :: Int
maxIndent = 12

-- | The indentation of a child.
deeper :: Int -> Int
deeper ind = min maxIndent (ind + 2)

tokenize :: String -> [Tree]
tokenize s = case parseSeq s of
  (ts, "") -> ts
  (_, rest) -> error ("renderIR: unbalanced Show output near " ++ take 20 rest)

-- | Parse a sequence up to an unconsumed closer (or the end).
parseSeq :: String -> ([Tree], String)
parseSeq [] = ([], [])
parseSeq s@(c:cs)
  | c `elem` ")]}" = ([], s)
  | isSpace c = parseSeq cs
  | c `elem` "([{" =
      let (items, rest) = parseItems cs
      in case rest of
           (cl:rest') | cl == closer c ->
             let (more, rest'') = parseSeq rest' in (Group c items cl : more, rest'')
           _ -> error "renderIR: unbalanced Show output"
  | c == ',' = ([], s)
  | c == '"' = let (str, rest) = string cs
                   (more, rest') = parseSeq rest
               in (Atom ('"' : str) : more, rest')
  | otherwise = let (a, rest) = break atomEnd s
                    (more, rest') = parseSeq rest
                in (Atom a : more, rest')
  where
    atomEnd x = isSpace x || x `elem` "()[]{},\""

parseItems :: String -> ([[Tree]], String)
parseItems s =
  let (item, rest) = parseSeq s
  in case rest of
       (',':rest') -> let (items, r) = parseItems rest' in (item : items, r)
       _ | null item -> ([], rest)
         | otherwise -> ([item], rest)

-- | The body of a string literal after its opening quote, through the closing
-- quote, escapes intact.
string :: String -> (String, String)
string ('\\':c:cs) = let (a, r) = string cs in ('\\' : c : a, r)
string ('"':cs) = ("\"", cs)
string (c:cs) = let (a, r) = string cs in (c : a, r)
string [] = error "renderIR: unterminated string"

closer :: Char -> Char
closer '(' = ')'
closer '[' = ']'
closer _ = '}'

flat :: [Tree] -> String
flat = unwords . map flatT

flatT :: Tree -> String
flatT (Atom a) = a
flatT (Group o items c) = o : intercalate ", " (map flat items) ++ [c]

-- | Whether text at an indent stays in the width. Lazy in the text, so a huge
-- subterm costs the width, not its size, at every level.
fits :: Int -> String -> Bool
fits ind str = ind + length (take (width + 1) str) <= width

layoutSeq :: Int -> [Tree] -> [String]
layoutSeq ind ts
  | fits ind one = [replicate ind ' ' ++ one]
  | otherwise = case break isGroup ts of
      (atoms, g : rest) ->
        let headLine = replicate ind ' ' ++ flat atoms
            groupLines = layoutTree (deeper ind) g
        in (if null atoms then [] else [headLine]) ++ groupLines
           ++ concatMap (layoutTree (deeper ind)) rest
      (atoms, []) -> [replicate ind ' ' ++ flat atoms]
  where
    one = flat ts
    isGroup (Group {}) = True
    isGroup _ = False

layoutTree :: Int -> Tree -> [String]
layoutTree ind t = case t of
  Atom a -> [replicate ind ' ' ++ a]
  Group o items c
    | fits ind (flatT t) -> [replicate ind ' ' ++ flatT t]
    | otherwise ->
        glue (concat (zipWith (\i item -> commaLast i item (layoutSeq (deeper ind) item)) [1 :: Int ..] items))
    where
      n = length items
      -- The opening bracket starts the first item's line and the closing one
      -- ends the last's: a bracket on a line of its own made two thirds of
      -- a compiled env's lines.
      glue [] = [replicate ind ' ' ++ [o, c]]
      glue (l : ls) = let ls' = (replicate ind ' ' ++ [o] ++ dropWhile (== ' ') l) : ls
                      in init ls' ++ [last ls' ++ [c]]
      commaLast i _ ls | i < n = init ls ++ [last ls ++ ","]
                       | otherwise = ls

-- | The 'Show' text of a value, laid out over lines of at most about 100
-- columns (a single token may exceed that). Whitespace is not significant to
-- 'parseIR'.
renderIR :: Show a => a -> String
renderIR x = unlines (concatMap (layoutTree 0) (tokenize (show x)))

-- | The inverse of 'renderIR' (and of plain 'show'). The error names the
-- failure; a fixture whose types have changed ends up here.
parseIR :: Read a => String -> Either String a
parseIR = readEither

-- ---------------------------------------------------------------------------
-- Environments

-- | Version of the on-disk format. Bump it when the layout (not the types)
-- changes incompatibly.
fixtureFormatVersion :: Int
fixtureFormatVersion = 2

header :: String -> String
header kind = "nest-ir " ++ kind ++ " v" ++ show fixtureFormatVersion ++ "\n"

stripHeader :: String -> String -> Either String String
stripHeader kind s = case break (== '\n') s of
  (h, rest) | h == init (header kind) -> Right rest
            | "nest-ir " `isPrefixOf` h -> Left ("expected header " ++ show (init (header kind))
                                                  ++ ", found " ++ show h)
  _ -> Left ("not a nest-ir " ++ kind ++ " (no header line)")

serializeEnv :: IREnv -> String
serializeEnv env = header "env" ++ renderIR env

parseEnv :: String -> Either String IREnv
parseEnv s = stripHeader "env" s >>= parseIR

-- ---------------------------------------------------------------------------
-- Fixtures

-- | Which function of a group a query calls. 'QWriteLogits' is the group's
-- writeLogits function.
data QueryKind = QGenerate | QProbability | QIntegrate | QWriteLogits
  deriving (Show, Read, Eq, Ord)

-- | One query point and the interpreter's answer to it. The query is the
-- function group's variant of that kind applied to the arguments (the
-- arguments the variant takes, in order: for probability and integrate, the
-- point and the parameters; for generate and writeLogits, the parameters).
--
-- A generate or writeLogits query may draw. Its draws come from 'fqDraws'
-- (uniforms, normals), replayed in order ('IRInterpreter.generateReplay'),
-- and its answer is @VTuple (VInt draws) value@, the number of draws taken
-- and the value. A query the interpreter raised on answers 'VError' with the
-- message; a backend must raise there too.
data FixtureQuery = FixtureQuery
  { fqGroup :: String
  , fqKind :: QueryKind
  , fqArgs :: [IRValue]
  , fqDraws :: ([Double], [Double])
  , fqAnswer :: IRValue
  } deriving (Show, Read, Eq)

-- | A backend known to disagree with the interpreter on a fixture: the
-- backend's name (@python@, @julia@, @batched@), the docs-repo ticket of the
-- bug, and the queries (indices into 'fxQueries') it disagrees on, none
-- meaning all of them. The sweep passes while that backend disagrees there
-- and fails once it agrees ("may be fixed"), as a known-issues pin does.
data ExpectedFailure = ExpectedFailure
  { efBackend :: String
  , efTicket :: String
  , efQueries :: [Int]
  } deriving (Show, Read, Eq)

-- | A neural network as data: its signature and its value at the inputs the
-- queries reach. An input outside the table is an error when evaluated.
data TabulatedNeural = TabulatedNeural
  { tnName :: String
  , tnSignature :: Maybe IRType
  , tnTable :: [(IRValue, IRValue)]
  } deriving (Show, Read, Eq)

data IRFixture = IRFixture
  { fxName :: String
  , fxEnv :: IREnv
  , fxNeurals :: [TabulatedNeural]
  , fxQueries :: [FixtureQuery]
  , fxExpectedFailures :: [ExpectedFailure]
  } deriving (Show, Read, Eq)

-- | The oracle a fixture's tables define.
fixtureOracle :: IRFixture -> NeuralOracle
fixtureOracle fx = neuralOracle [ (tnName tn, prim tn) | tn <- fxNeurals fx ]
  where
    prim tn = NeuralPrimitive
      { neuralSignature = tnSignature tn
      , neuralEval = \v -> case lookup v (tnTable tn) of
          Just out -> out
          Nothing -> error ("fixture neural " ++ show (tnName tn)
                            ++ " has no table entry for input " ++ show v)
      }

serializeFixture :: IRFixture -> String
serializeFixture fx = header "fixture" ++ renderIR fx

parseFixture :: String -> Either String IRFixture
parseFixture s = case stripHeader "fixture" s >>= parseIR of
  Left e -> Left ("stale or malformed fixture: " ++ e)
  Right fx -> Right fx


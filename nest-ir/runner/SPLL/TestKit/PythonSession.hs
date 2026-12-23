{-# LANGUAGE ScopedTypeVariables #-}
-- | One emitted Python module, loaded once in a process of its own and asked queries over
-- a pipe, a few values at a time. For a caller that makes its query points as it goes and
-- keeps none of them (@sanity-check@); a batch of modules with fixed queries goes through
-- "SPLL.TestKit.Runner". The other side is @nest-ir/python_session.py@.
--
-- * Networks are answered by the caller ('Network'): the module's call comes back over
--   the pipe, so the backend reads the very function the interpreter does.
-- * Values travel as tokens ('valueTokens'), so that no value is too deeply nested for a
--   Python literal.
-- * No call has a time limit here. The caller puts a 'System.Timeout.timeout' around it;
--   the process is killed when 'withPythonSession' ends, however it ends.
module SPLL.TestKit.PythonSession
  ( Mode(..)
  , SessionSpec(..)
  , Network(..)
  , InputShape(..)
  , Session
  , NoSession(..)
  , withPythonSession
  , loadRuntime
  , loadModule
  , Method(..)
  , askModule
  , drawModule
    -- * Arguments
  , plainArgument
  , symbolArgument
  , pairArgument
  , listArgument
  , eitherArgument
  , recordArgument
    -- * The protocol
  , valueTokens
  , parseValueTokens
  , readInput
  ) where

import Control.Exception (IOException, SomeAsyncException(..), SomeException, bracket, evaluate, fromException, throwIO, try)
import Control.Monad (replicateM, void)
import Data.Bifunctor (bimap)
import qualified Data.ByteString as B
import qualified Data.Text as T
import Data.List (intercalate)
import System.Directory (removeDirectoryRecursive)
import System.FilePath ((</>))
import System.IO (Handle, IOMode(..), BufferMode(..), hClose, hFlush, hGetLine, hPutStrLn, hSetBuffering, hSetEncoding, openFile, utf8)
import System.IO.Temp (createTempDirectory, getCanonicalTemporaryDirectory)
import System.Process (CreateProcess(std_err, std_in, std_out), ProcessHandle, StdStream(..), createProcess, proc, terminateProcess, waitForProcess)
import Text.Read (readMaybe)

import SPLL.CodeGenPyTorch (pyMangle, pyUnmangle, pyVal)
import SPLL.IntermediateRepresentation (IRValue)
import SPLL.IR.Value
import SPLL.TestKit.Answer (oneLine, readNum)
import SPLL.TestKit.RuntimeFiles (pythonRuntime, pythonSessionScript, writeUtf8)

data Mode = Scalar | Batched
  deriving (Show, Eq)

data SessionSpec = SessionSpec
  { ssPython :: FilePath
  , ssMode :: Mode
  , ssModule :: T.Text       -- ^ The source; a scalar one without its import of torch ('SPLL.TestKit.Runner.stubTorch').
  , ssNetworks :: [Network]
  , ssSeed :: Int            -- ^ Of the random numbers that the module draws.
  , ssArgs :: Method -> [String]
    -- ^ What a query passes after the value, and a draw in all: Python expressions ('plainArgument' and the others).
  , ssMemory :: Integer      -- ^ The most private memory the process may hold, in bytes.
  , ssSeconds :: Double
    -- ^ It kills itself after this long, should the caller be gone. Longer than anything
    -- the caller waits for.
  }

-- | A declared network: its input as the module passes it, and what it answers.
data Network = Network { nwName :: String, nwInput :: InputShape, nwEval :: IRValue -> [Double] }

-- | The shape of a network's input, by which a batch of them is taken apart.
data InputShape = InSymbol | InFloat | InInt | InBool | InPair InputShape InputShape | InTensor Shape InputShape
  deriving (Show, Eq)

data Session = Session { seSpec :: SessionSpec, seIn :: Handle, seOut :: Handle, seErrors :: FilePath }

-- | Why there is no process.
data NoSession
  = NoPlace String    -- ^ No place for its files, whatever the executable.
  | NoPython String   -- ^ No such executable.
  deriving (Show, Eq)

-- | Start the process. An exception of the action itself is the caller's.
withPythonSession :: SessionSpec -> (Session -> IO a) -> IO (Either NoSession a)
withPythonSession spec act = bracket (tryIO (getCanonicalTemporaryDirectory >>= (`createTempDirectory` "nest-python")))
                                     (either (const (return ())) (void . tryIO . removeDirectoryRecursive)) $ \made -> case made of
  Left why -> return (Left (NoPlace why))
  Right dir -> tryIO (files dir) >>= either (return . Left . NoPlace) (\() -> bracket (tryIO (start dir)) (either (const (return ())) stop) $
    either (return . Left . NoPython) (\(hin, hout, _) -> Right <$> act (Session spec hin hout (dir </> "stderr"))))
  where
    tryIO :: IO b -> IO (Either String b)
    tryIO io = either (\e -> Left (show (e :: IOException))) Right <$> try io
    script = "python_session.py"
    modul = "module.py"
    files dir = do
      mapM_ (\(f, bytes) -> B.writeFile (dir </> f) bytes) ((script, pythonSessionScript) : pythonRuntime)
      writeUtf8 (dir </> modul) (ssModule spec)
    start dir = do
      errors <- openFile (dir </> "stderr") WriteMode
      (hin, hout, _, ph) <- createProcess (proc (ssPython spec)
          [ "-X", "utf8", "-u", dir </> script, if ssMode spec == Batched then "batched" else "scalar", dir </> modul
          , show (ssMemory spec), show (max 1 (ceiling (min 1e9 (ssSeconds spec))) :: Int), show (ssSeed spec) ])
        { std_in = CreatePipe, std_out = CreatePipe, std_err = UseHandle errors }
      case (hin, hout) of
        (Just i, Just o) -> mapM_ (`hSetEncoding` utf8) [i, o] >> hSetBuffering i (BlockBuffering Nothing) >> return (i, o, ph)
        _ -> ioError (userError "no pipe to python")

-- | It only holds what it was given, so there is nothing to finish.
stop :: (Handle, Handle, ProcessHandle) -> IO ()
stop (hin, hout, ph) = do
  terminateProcess ph
  _ <- waitForProcess ph
  mapM_ (\h -> try (hClose h) :: IO (Either IOException ())) [hin, hout]

-- | Import the runtime library, and torch for a batched module. 'Left' if this Python
-- cannot, which is no fault of the module.
loadRuntime :: Session -> IO (Either String ())
loadRuntime s = requests s ["runtime"]

-- | Run the module. 'Left' if that raises.
loadModule :: Session -> IO (Either String ())
loadModule s = requests s $
  [ "networks [" ++ intercalate ", " [ "(" ++ show (pyMangle (nwName n)) ++ ", " ++ shape (nwInput n) ++ ")" | n <- ssNetworks (seSpec s) ] ++ "]"
  , "load" ]
  ++ [ "args " ++ methodName m ++ " lambda _n: (" ++ concatMap (++ ", ") (ssArgs (seSpec s) m) ++ ")" | m <- [minBound .. maxBound] ]
  where
    shape t = case t of
      InSymbol -> "('sym',)"
      InFloat -> "('float',)"
      InInt -> "('int',)"
      InBool -> "('bool',)"
      InPair a b -> "('pair', " ++ shape a ++ ", " ++ shape b ++ ")"
      InTensor sh e -> "('tensor', " ++ show (shapeNumel sh) ++ ", " ++ shape e ++ ")"

requests :: Session -> [String] -> IO (Either String ())
requests _ [] = return (Right ())
requests s (l : ls) = request s [l] >>= \r -> case r of
  Got _ -> requests s ls
  Bad why -> return (Left why)
  AllBad why -> return (Left why)
  Died why -> return (Left why)

-- | What to ask.
data Method
  = Forward
  | Unpruned    -- ^ 'Forward' again, for arguments that leave topK nothing to prune.
  | Integrate
  | Generate    -- ^ Has no value to ask at ('drawModule').
  deriving (Show, Eq, Enum, Bounded)

methodName :: Method -> String
methodName m = case m of { Forward -> "forward"; Unpruned -> "unpruned"; Integrate -> "integrate"; Generate -> "generate" }

-- | Ask one method of a function (its name in the program) at some values: an answer for
-- each, or what it raised. 'Left' is a raise of the whole batch, which a batched module
-- does on account of any value in it, or the end of the process.
askModule :: Session -> String -> Method -> [IRValue] -> IO (Either String [Either String IRValue])
askModule s f method vs = case mapM valueTokens vs of
  Left why -> return (Left why)
  Right tokens -> replies s (length vs) (unwords ["ask", pyMangle f, methodName method, show (length vs)] : map unwords tokens)

-- | Have a function's @generate@ draw so many values, at least one, with 'Left' as for
-- 'askModule'.
drawModule :: Session -> String -> Int -> IO (Either String [Either String IRValue])
drawModule s f n = replies s n [unwords ["draw", pyMangle f, show n]]

-- | The answers to a request for so many.
replies :: Session -> Int -> [String] -> IO (Either String [Either String IRValue])
replies s n ls = do
  one <- request s ls
  rest <- case one of
    Got _ -> others
    Bad _ -> others
    _ -> return []
  return $ case [ why | Just why <- map whole (one : rest) ] of
    why : _ -> Left why
    [] -> Right [ r >>= parseValueTokens | r <- map single (one : rest) ]
  where
    others = replicateM (n - 1) (reply s)
    whole r = case r of { AllBad why -> Just why; Died why -> Just why; _ -> Nothing }
    single r = case r of { Got toks -> Right toks; Bad why -> Left why; AllBad why -> Left why; Died why -> Left why }

data Reply = Got [String] | Bad String | AllBad String | Died String

request :: Session -> [String] -> IO Reply
request s ls = do
  sent <- try (mapM_ (hPutStrLn (seIn s)) ls >> hFlush (seIn s))
  either (\(_ :: IOException) -> died s) (const (reply s)) sent

-- | The next answer. A network the module calls on the way is answered here.
reply :: Session -> IO Reply
reply s = try (hGetLine (seOut s)) >>= \r -> case r of
  Left (_ :: IOException) -> died s
  Right l -> case break (== ' ') l of
    ("ok", rest) -> return (Got (words rest))
    ("err", rest) -> return (Bad (drop 1 rest))
    ("all", rest) -> return (AllBad (drop 1 rest))
    ("net", rest) | name : toks <- words rest -> do
      out <- try (evaluate (let o = network name toks in either length (sum . map (`seq` 1)) o `seq` o))
      answer <- case out of
        Right (Right xs) -> return (unwords ("ok" : map pyFloat xs))
        Right (Left why) -> return ("err " ++ why)
        Left e | Just (SomeAsyncException _) <- fromException e -> throwIO e
               | otherwise -> return ("err " ++ oneLine (show (e :: SomeException)))
      request s [answer]
    _ -> return (Died ("the Python process said " ++ show (take 200 l)))
  where
    network name toks = case [ n | n <- ssNetworks (seSpec s), pyMangle (nwName n) == name ] of
      n : _ -> nwEval n <$> (parseValueTokens toks >>= readInput (nwInput n))
      [] -> Left ("no network " ++ name)

-- | What the process said last on its stderr, which is where a crash is.
died :: Session -> IO Reply
died s = do
  said <- try (readFile (seErrors s) >>= \t -> let end = reverse (take 300 (reverse t)) in evaluate (length end) >> return end)
  return (Died ("the Python process ended" ++ either (\(_ :: IOException) -> "") (\t -> if null t then "" else ": " ++ oneLine t) said))

-- ---------------------------------------------------------------------------
-- Arguments

-- | An argument that every value of a batch shares, as the emitted module spells it.
plainArgument :: IRValue -> String
plainArgument = pyVal . flat
  where
    -- A tensor of any rank is one row-major list there, as the module documents its
    -- networks' inputs.
    flat v = case v of
      VTensor sh xs -> VTensor [EFixed (shapeNumel sh)] (map flat xs)
      VTuple a b -> VTuple (flat a) (flat b)
      VEither e -> VEither (bimap flat flat e)
      VADT c xs -> VADT c (map flat xs)
      VList l -> VList (fmap flat l)
      _ -> v

-- | An argument of a batched module for a network's @Symbol@ input: a column of handles,
-- one for each value, as it would get a batch of images.
symbolArgument :: IRValue -> Either String String
symbolArgument v = (\toks -> "_sym(" ++ show (unwords toks) ++ ", _n)") <$> valueTokens v

pairArgument :: String -> String -> String
pairArgument a b = "T(" ++ a ++ ", " ++ b ++ ")"

listArgument :: [String] -> String
listArgument xs = "toList([" ++ intercalate ", " xs ++ "])"

eitherArgument :: Either String String -> String
eitherArgument = either (\a -> "Left(" ++ a ++ ")") (\b -> "Right(" ++ b ++ ")")

-- | A value of an ADT, by its constructor.
recordArgument :: String -> [String] -> String
recordArgument c xs = pyMangle c ++ "(" ++ intercalate ", " xs ++ ")"

-- ---------------------------------------------------------------------------
-- The protocol

pyFloat :: Double -> String
pyFloat x
  | isNaN x = "nan"
  | isInfinite x = if x > 0 then "inf" else "-inf"
  | otherwise = show x

-- | A value as prefix tokens. 'Left' for one the Python runtime has no form of.
valueTokens :: IRValue -> Either String [String]
valueTokens v0 = (\f -> f []) <$> go v0
  where
    go v = case v of
      VFloat x -> tok ('f' : pyFloat x)
      VInt i -> tok ('i' : show i)
      VBool b -> tok (if b then "b1" else "b0")
      VUnit -> tok "u"
      VAny -> tok "y"
      VTuple a b -> node "t" [a, b]
      VEither (Left a) -> node "l" [a]
      VEither (Right b) -> node "r" [b]
      VList l | Just xs <- finite l -> node ('q' : show (length xs)) xs
      VTensor sh xs | shapeRank sh == 1 -> node ('v' : show (length xs)) xs
      VADT c xs -> node ('a' : show (length xs) ++ ":" ++ pyMangle c) xs
      _ -> Left ("no Python form of " ++ take 100 (show v))
    tok t = Right (t :)
    node t xs = (\fs -> (t :) . foldr (.) id fs) <$> mapM go xs
    finite l = case l of
      EmptyList -> Just []
      AnyList -> Nothing
      ListCont x xs -> (x :) <$> finite xs

-- | The values a module answers with, and passes to a network. A list of the runtime's and
-- a plain Python one, which is what a tensor is there, stay apart.
parseValueTokens :: [String] -> Either String IRValue
parseValueTokens toks0 = go toks0 >>= \(v, rest) -> if null rest then Right v else bad rest
  where
    go toks = case toks of
      ('f' : s) : rest | Just x <- readNum s -> Right (VFloat x, rest)
      ('i' : s) : rest | Just i <- readMaybe s -> Right (VInt i, rest)
      "b1" : rest -> Right (VBool True, rest)
      "b0" : rest -> Right (VBool False, rest)
      "u" : rest -> Right (VUnit, rest)
      "t" : rest -> do { (a, r1) <- go rest; (b, r2) <- go r1; Right (VTuple a b, r2) }
      "l" : rest -> (\(a, r) -> (VEither (Left a), r)) <$> go rest
      "r" : rest -> (\(b, r) -> (VEither (Right b), r)) <$> go rest
      ('a' : s) : rest | (k, ':' : name) <- break (== ':') s, Just n <- readMaybe k -> (\(xs, r) -> (VADT (pyUnmangle name) xs, r)) <$> many n rest
      ('q' : s) : rest | Just n <- readMaybe s -> (\(xs, r) -> (constructVList xs, r)) <$> many n rest
      ('v' : s) : rest | Just n <- readMaybe s -> (\(xs, r) -> (VTensor [EFixed n] xs, r)) <$> many n rest
      _ -> bad toks
    many :: Int -> [String] -> Either String ([IRValue], [String])
    many 0 toks = Right ([], toks)
    many n toks = do { (x, r1) <- go toks; (xs, r2) <- many (n - 1) r1; Right (x : xs, r2) }
    bad toks = Left ("unexpected answer: " ++ take 200 (unwords toks))

-- | A network's input as its declared type has it: a tensor of any rank is a flat list in
-- Python, and a whole float may be an int there.
readInput :: InputShape -> IRValue -> Either String IRValue
readInput shape v = case (shape, v) of
  (InSymbol, _) -> Right v
  (InPair a b, VTuple x y) -> VTuple <$> readInput a x <*> readInput b y
  (InTensor sh e, VTensor _ xs) | length xs == shapeNumel sh -> VTensor sh <$> mapM (readInput e) xs
  (InFloat, VFloat _) -> Right v
  (InFloat, VInt i) -> Right (VFloat (fromIntegral i))
  (InInt, VInt _) -> Right v
  (InBool, VBool _) -> Right v
  _ -> Left ("the network got " ++ take 200 (show v) ++ ", its input is " ++ show shape)

{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE ConstraintKinds #-}

module SPLL.Parser (
  pProg
, pExpr
, pIdentifier
, pValue
, pCSV
, tryParseProgram
, tryParseExpr
, reserved
) where

import Control.Monad
import Data.Void
import Text.Megaparsec hiding (State)
import Text.Megaparsec.Char
import qualified Text.Megaparsec.Char.Lexer as L

import qualified Data.Map as Map
import qualified Data.Set as Set

import Control.Monad.Combinators.Expr
import Data.List.NonEmpty (NonEmpty (..))
import Data.List (intercalate, partition, stripPrefix)

import SPLL.Lang.Types
import SPLL.Lang.Lang
import SPLL.Typing.RType
import SPLL.ReservedNames (languageKeywords, reservedIdentifierReason, destructBinderPrefix, observeBinderPrefix)
import SPLL.Pattern
import PredefinedFunctions (globalFEnv, parameterCount, FPair(..), FDecl(contract))
import SPLL.Prelude
import Data.Functor ((<&>))
import Control.Monad.State
import Data.Maybe (fromMaybe, isJust)
import Data.Char (isUpper, isDigit)

--import Text.Megaparsec.Debug (dbg)

dbg :: a -> b -> b
dbg _ y = y
--dbg x y = traceShow x y

--TODO: This parser can by necessity not disambiguate Apply f arg from certain special-treatment builtin functions,
-- like InjF

--TODO: This can't parse type annotations.
-- At some point this deserves fixing.

type MonadParser m = (MonadParsec Void String m, MonadPlus m, MonadFail m, MonadState Int m)

demandUniqueNumber :: MonadState Int m => m Int
demandUniqueNumber = do
  old <- get
  put (old + 1)
  return old

scTop :: MonadParser m => m ()
scTop = L.space space1 (L.skipLineComment "--") (L.skipBlockComment "{-" "-}")

scExpr :: MonadParser m => m ()
scExpr = do
  L.space hspace1 (L.skipLineComment "--") (L.skipBlockComment "{-" "-}")
  _ <- optional $ try $ do
    void eol
    void $ many (satisfy (\c -> c == ' ' || c == '\t' || c == '\n' || c == '\r'))
    col <- L.indentLevel
    guard (col > mkPos 1)
    scExpr
  return ()

sc :: MonadParser m => m ()
sc = scExpr

lexeme :: MonadParser m => m a -> m a
lexeme = L.lexeme sc

symbol :: MonadParser m => String -> m String
symbol = L.symbol sc

-- | The surface keywords, owned by the reserved-name registry.
reserved :: [String]
reserved = languageKeywords

keyword :: MonadParser m => String -> m String
keyword kw = lexeme $ try (string kw <* notFollowedBy (alphaNumChar <|> char '\'' <|> char '_'))

-- | An identifier in the value namespace: a definition, parameter, binder,
-- variable reference, neural declaration, constructor or field name. Besides
-- the keywords, it refuses every name the compiler claims for itself
-- ('SPLL.ReservedNames.reservedIdentifierReason'), so a user name can never
-- land on a generated one -- a parameter called @sample@ used to be captured by
-- every probability function's query parameter.
--
-- Type-level names (a @data@ declaration's own name, a type reference, a
-- depth-bounded recursion binder) never enter the value namespace and are read
-- by 'pTypeIdentifier' instead.
--
-- A reserved identifier is reported with 'registerParseError' rather than
-- 'fail': the parse carries on and the error is raised at the end, at the
-- identifier's own position, and every such identifier in the file is
-- reported, not only the first. (A plain 'fail' was once swallowed by a 'try'
-- around each top-level declaration; those are gone -- see 'pProg' -- but a
-- registered error is still the better report.)
--
-- A keyword is refused *before* anything is consumed ('notKeyword'), so a
-- parser that tries an identifier at @then@\/@else@\/@in@ -- an application
-- looking for one more argument, say -- fails without consuming and can simply
-- stop. That is what lets the expression grammar do without the 'try's that
-- used to rewind a half-parsed construct and lose its error (see 'pProg').
pIdentifier :: MonadParser m => m String
pIdentifier = lexeme $ do
  off <- getOffset
  notKeyword
  ident <- identifierChars
  case () of
    _ | Just why <- reservedIdentifierReason ident -> do
          registerParseError (FancyError off (Set.singleton (ErrorFail
            ("reserved identifier '" ++ ident ++ "': " ++ why ++ ". Rename it."))))
          return ident
      | otherwise -> return ident

-- | An identifier in the type namespace; only the keywords are refused.
pTypeIdentifier :: MonadParser m => m String
pTypeIdentifier = lexeme $ notKeyword *> identifierChars

-- | Fails, without consuming anything, if the input starts with a keyword.
notKeyword :: MonadParser m => m ()
notKeyword = do
  ahead <- optional (lookAhead identifierChars)
  case ahead of
    Just ident | ident `elem` reserved ->
      unexpected (Label ('k' :| ("eyword '" ++ ident ++ "'")))
    _ -> return ()

identifierChars :: MonadParser m => m String
identifierChars = do
  x <- letterChar <|> char '_'
  xs <- many (alphaNumChar <|> char '\'' <|> char '_')
  return (x:xs)

pUniform :: MonadParser m => m Expr
pUniform = do
  _ <- symbol "Uniform"
  return uniform

pNormal :: MonadParser m => m Expr
pNormal = do
  _ <- symbol "Normal"
  return normal

pIfThenElse :: MonadParser m => [ADTDecl] -> m Expr
pIfThenElse adts_ = do
  open <- getSourcePos
  _ <- keyword "if"
  a <- pExpr adts_
  _ <- closer "'then'" "'if'" open (keyword "then")
  b <- pExpr adts_
  _ <- closer "'else'" "'if'" open (keyword "else")
  c <- pExpr adts_
  return (ifThenElse a b c)

-- | The two binding forms (design @let-binding-semantics@). They differ only
-- for a stochastic right-hand side, and there they give different
-- distributions, which is why neither is spelled @let@: the keyword makes the
-- author choose.
data BindingKind
  = DrawBinding    -- ^ @draw x = e in b@: one sample of @e@, shared by every use of @x@
  | DefineBinding  -- ^ @define x = e in b@: @x@ names @e@ itself; every use is a fresh draw

-- | How a binding kind attaches a name to a value inside a body.
--
-- @draw@ is the eager, single-sample reading: an 'Apply' of a 'Lambda', so the
-- argument is evaluated once and the parameter stands for that one value.
--
-- @define@ is the lazy reading, eliminated right here by capture-avoiding
-- substitution: the result is structurally what the author would have got by
-- writing @e@ at every use site, so no later pass ever sees the binding. That
-- is deliberate rather than a shortcut -- every binding that survives parsing
-- is a shared draw, so a pass that needs to tell a shared random source from a
-- fresh one (plan factorization's 'planFactorExternals' guard) can key on the
-- 'Apply'/'Lambda' shape alone.
--
-- A @define@ is not substituted on the spot, though: it is parked as a @draw@
-- over a marked binder ('deferDefine') and decided per declaration by
-- 'resolveDefines', once the enclosing binders are known. Most become the
-- substitution described above; a deterministic one that is read becomes the
-- @draw@ it is equivalent to.
bindWith :: BindingKind -> String -> Expr -> Expr -> Expr
bindWith DrawBinding = letIn
bindWith DefineBinding = deferDefine

-- | The binder a parked @define x@ carries until 'resolveDefines' decides it.
-- The colon keeps it out of reach of anything the user can write, and it
-- never leaves the parser: 'resolveDefines' removes every one.
deferredDefineName :: String -> String
deferredDefineName x = "define:" ++ x

isDeferredDefine :: String -> Maybe String
isDeferredDefine n = case splitAt (length marker) n of
  (pre, x) | pre == marker -> Just x
  _ -> Nothing
  where marker = deferredDefineName ""

-- | The binder a @case@'s scrutinee carries until 'resolveDefines' decides it,
-- around the destructuring binder it gets if it stays bound.
caseScrutineeName :: String -> String
caseScrutineeName binder = "case:" ++ binder

isCaseScrutinee :: String -> Maybe String
isCaseScrutinee = stripPrefix (caseScrutineeName "")

-- | The binder a name of a @case@ pattern carries until 'resolveDefines'
-- replaces it by the read of its place. A read is deterministic, so there is
-- nothing for a binding to share; until then the name counts as the local
-- value it is, so a @case@ or a @define@ on it is decided as on a parameter.
readName :: String -> String
readName = ("read:" ++)

isRead :: String -> Bool
isRead = isJust . stripPrefix (readName "")

parkRead :: String -> Expr -> Expr -> Expr
parkRead x e body = letIn (readName x) e (substituteVar x (var (readName x)) body)

-- | Park @define x = e in body@ as @(\define:x -> body[x := define:x]) e@.
deferDefine :: String -> Expr -> Expr -> Expr
deferDefine x e body = letIn x' e (substituteVar x (var x') body)
  where x' = deferredDefineName x

-- | Decide every parked @define@ in a declaration (or a standalone expression),
-- outermost first.
--
-- @define x = e in body@ is @body[x := e]@, every use of @x@ its own draw of
-- @e@. Where @e@ is deterministic -- built only from total arithmetic,
-- comparison and boolean operators over constants and variables bound by an
-- enclosing @draw@, lambda or parameter, all of which name values -- every
-- draw of @e@ is the same value, so the shared @draw x = e in body@ means the
-- same thing, and it is the better spelling for the compiler: @x@'s law is
-- enumerated once, rather than the reads under @e@ being enumerated jointly
-- with everything around each use. That holds for a single use too: in the
-- ticket's chain @r1 < r2 && r2 < r3@ only @r2@ is read twice, and binding
-- that one alone left the query at D^5 (task
-- define-bound-sums-compared-enumerate-jointly: three sums of two 10-valued
-- reads compared in a chain were 10^6 joint terms). Every other @define@ is
-- substituted. A free variable not bound locally is a top-level declaration
-- or a built-in such as @Uniform@, a fresh draw at each read, so it keeps the
-- substitution; so does a function outside @totalOps@ (a @case@'s read of a
-- field), which a shared draw would evaluate where the substitution may not.
--
-- A parked @case@ scrutinee ('caseScrutineeName') is decided here too, for the
-- same reason: a local variable names one value and a literal is one, so the
-- @case@ tests it in place, exactly as a hand-written @if isNull xs@ does. Anything else is drawn
-- once and shared by every test and field read.
resolveDefines :: Expr -> Expr
resolveDefines = go Set.empty
  where
    go bound (Expr t (Apply (Expr tl (Lambda b body)) e))
      | Just binder <- isCaseScrutinee b = case e of
          Expr _ (Var x) | x `Set.member` bound, occurrences b body > 0 -> go bound (substituteVar b e body)
          Expr _ (Constant _) | occurrences b body > 0 -> go bound (substituteVar b e body)
          _ -> go bound (Expr t (Apply (Expr tl (Lambda binder (substituteVar b (var binder) body))) e))
      | isRead b = substituteVar b e (go (Set.insert b bound) body)
      | Just x <- isDeferredDefine b =
          if deterministicOver bound e && occurrences b body > 0
            then go bound (Expr t (Apply (Expr tl (Lambda x (substituteVar b (var x) body))) e))
            else go bound (substituteVar b e body)
    go bound (Expr t (Lambda y b)) = Expr t (Lambda y (go (Set.insert y bound) b))
    go bound (Expr t f) = Expr t (fmap (go bound) f)

    deterministicOver bound e = pureShape e && not (isAtom e)
      && freeVarsExpr e `Set.isSubsetOf` bound
    isAtom (Expr _ (Var _)) = True
    isAtom (Expr _ (Constant _)) = True
    isAtom _ = False
    pureShape (Expr _ (Var _)) = True
    pureShape (Expr _ (Constant _)) = True
    pureShape (Expr _ (InjF (Named n) args)) = n `elem` totalOps && all pureShape args
    pureShape _ = False
    totalOps = ["plus", "plusI", "mult", "multI", "neg", "negI", "recip", "eq", "lt", "gt", "and", "or", "not"]

    occurrences v (Expr _ (Var w)) = if v == w then 1 else 0 :: Int
    occurrences v (Expr _ (Lambda y b)) | y == v = 0
                                        | otherwise = occurrences v b
    occurrences v (Expr _ f) = sum (fmap (occurrences v) f)

pBinding :: MonadParser m => [ADTDecl] -> m Expr
pBinding adts_ = do
  open <- getSourcePos
  (kind, spelled) <- choice
    [ (DrawBinding, "'draw'") <$ keyword "draw"
    , (DefineBinding, "'define'") <$ keyword "define"
    , (\k -> (k, "'let'")) <$> retiredLet
    ]
  lhsOff <- getOffset
  lhsStart <- getSourcePos
  lhs <- pPattern adts_
  lhsEnd <- getSourcePos
  unless (irrefutable lhs || isBroken lhs) $ registerParseError $ FancyError lhsOff $ Set.singleton $ ErrorFail $
    "the pattern `" ++ patternPhrase lhs ++ "` does not match every value, and " ++ spelled
    ++ " takes only patterns that do (a name, a tuple, or the constructor of a type that has just one).\n"
    ++ "Say what happens otherwise, with an arm for every constructor:\n"
    ++ "  case e of { " ++ patternPhrase lhs ++ " -> ...; _ -> ... }"
  _ <- closer "'='" spelled open (symbol "=")
  definition <- pExpr adts_
  _ <- closer "'in'" spelled open (keyword "in")
  scope <- pExpr adts_
  let sp = SourceSpan lhsStart lhsEnd Nothing
  destr <- bindPattern destructBinder (bindWith kind) lhs
  checkPatternTypes lhsOff [lhs]
  return $ stampSynthesized sp [lhs] (destr (ascribePatterns sp [lhs] definition) scope)

-- | A fresh binder for a destructured value.
destructBinder :: MonadState Int m => m String
destructBinder = (destructBinderPrefix ++) . show <$> demandUniqueNumber

-- | State on an expression the type its patterns say it has, for RInfer to
-- hold it to. The tests and field reads the patterns turn into imply most of
-- it, but a pattern that needs neither (@()@, or @Box _@ of a one-constructor
-- type) would otherwise match a value of any type.
ascribePatterns :: SourceSpan -> [Pattern] -> Expr -> Expr
ascribePatterns sp pats e = case patternsType pats of
  Right ty -> ascribeType (desugaredSpan (patternsPhrase pats) sp) ty e
  Left _ -> e

-- | Refuse patterns for one value that have no type in common.
checkPatternTypes :: MonadParser m => Int -> [Pattern] -> m ()
checkPatternTypes off pats = case patternsType pats of
  Right _ -> return ()
  Left (a, b) -> registerParseError $ FancyError off $ Set.singleton $ ErrorFail $
    "Couldn't match type '" ++ prettyRType a ++ "' with '" ++ prettyRType b ++ "' in " ++ patternsPhrase pats

patternsType :: [Pattern] -> Either (RType, RType) RType
patternsType pats = mapM patternType pats >>= foldM mergeTypes NotSetYet

-- | Rename the binders of an expression that are taken already. The validator
-- refuses a name bound both in a binding's value and under it, which is where
-- the parts of a tuple a @case@ takes apart end up although the source has
-- them side by side: @case (observe a (\\v -> ..), observe b (\\v -> ..)) of ..@.
-- A parked @define x@ counts as @x@, which is what it is bound as if it stays.
renameBinders :: Set.Set String -> Expr -> Expr
renameBinders taken = go
  where
    taken' = Set.map surfaceName taken
    go (Expr t (Lambda x b))
      | surfaceName x `Set.member` taken' =
          let avoid = Set.union taken' (Set.map surfaceName (allNamesExpr b))
              x' = head [ n | i <- [0 :: Int ..], let n = surfaceName x ++ "_c" ++ show i, not (n `Set.member` avoid) ]
              binder = maybe x' (const (deferredDefineName x')) (isDeferredDefine x)
          in Expr t (Lambda binder (go (renameFreeVar x binder b)))
    go (Expr t f) = Expr t (fmap go f)
    surfaceName n = fromMaybe n (isDeferredDefine n)

-- | Does the expression's shape alone show that it takes finitely many values?
finiteShape :: [ADTDecl] -> Expr -> Bool
finiteShape adts_ = go
  where
    go e = case node e of
      Constant (VFloat _) -> False
      Constant _ -> True
      IfThenElse _ t f -> go t && go f
      InjF (Named n) args -> all go args || answersBool n
      _ -> False
    answersBool n = case lookup n (globalFEnv adts_) of
      Just (FPair fwd _) | Forall _ _ ty <- contract fwd -> resultOf ty == TBool
      Nothing -> False
    resultOf (TArrow _ t) = resultOf t
    resultOf t = t

-- | @case e of { p1 -> e1; ...; pn -> en }@ (task
-- no-partial-functions-case-expression). The first arm whose pattern matches
-- the value of @e@ answers. Braces and semicolons delimit the arms, so nothing
-- depends on layout; a trailing semicolon is allowed, and so is a closing brace
-- in the first column.
--
-- Two mistakes are errors here, both found from the patterns and the @data@
-- declarations alone: a value no arm matches, and an arm no value reaches
-- (typically a misspelled constructor read as a name, which would otherwise
-- take every value silently).
--
-- 'caseTree' eliminates the patterns, so no later pass sees a @case@.
pCase :: MonadParser m => [ADTDecl] -> m Expr
pCase adts_ = do
  off <- getOffset
  open <- getSourcePos
  _ <- keyword "case"
  scrutinee <- pExpr adts_
  _ <- closer "'of'" "'case'" open (keyword "of")
  brace <- getSourcePos
  _ <- closer "'{'" "'case'" open (symbol "{")
  armsOff <- getOffset
  armsStart <- getSourcePos
  arms <- pArm `sepEndBy1` symbol ";"
  armsEnd <- getSourcePos
  -- A '}' in the first column first: reading up to it inside 'closer' would
  -- report its absence at the next definition.
  closed <- optional (try (scTop *> symbol "}"))
  when (null closed) $ void $ closer "';' or '}'" "'{'" brace (symbol "}")
  let pats = [ p | (_, p, _) <- arms ]
      sp = SourceSpan armsStart armsEnd Nothing
      refuse_ at msg = registerParseError $ FancyError at $ Set.singleton $ ErrorFail msg
  checkPatternTypes armsOff pats
  -- A pattern already refused stands for anything here, so the coverage of
  -- the others would be reported wrongly.
  unless (any isBroken pats) $ forM_ (unreachableRows pats) $ \i -> let (armOff, p, _) = arms !! i in
    refuse_ armOff ("this arm can never be taken: the arms before it match everything `" ++ patternPhrase p ++ "` does")
  case uncovered pats of
    Just p | any isBroken pats -> return scrutinee
           | otherwise -> do
      refuse_ off ("this 'case' does not cover every constructor: no arm matches `" ++ patternPhrase p ++ "`")
      -- Stand-in only: the registered error fails the parse as a whole.
      return scrutinee
    Nothing -> eliminateCase adts_ sp (patternsPhrase pats) scrutinee [ (p, body) | (_, p, body) <- arms ]
  where
    pArm = do
      armOff <- getOffset
      armOpen_ <- getSourcePos
      p <- pPattern adts_
      _ <- closer "'->'" "pattern" armOpen_ (symbol "->")
      body <- pExpr adts_
      return (armOff, p, body)

-- | A @case@ whose arms are exhaustive, as its tests and field reads. @phrase@
-- names what the user wrote, for diagnostics about the generated nodes.
eliminateCase :: MonadState Int m => [ADTDecl] -> SourceSpan -> String -> Expr -> [(Pattern, Expr)] -> m Expr
eliminateCase adts_ sp phrase scrutinee arms = do
  (value, parts) <- splitScrutinee (caseScrutineeName <$> destructBinder) (map fst arms) scrutinee
  let tree = caseTree parkRead value arms
      bindPart (n, e, ps) (taken, build) =
        let e' = renameBinders taken e
        in (Set.union taken (allNamesExpr e'), letIn n (ascribe ps e') . build)
      ascribe ps e = either (const e) (\ty -> ascribeType (desugaredSpan phrase sp) ty e) (patternsType ps)
      -- The parts are independent, so their order is free. Between a
      -- structured draw and its reads, a binding nothing reads, or one that is
      -- enumerated, hides the draw from the engines; so those go outside.
      (readParts, unreadParts) = partition (\(n, _, _) -> n `Set.member` freeVarsExpr tree) parts
      (finiteParts, otherParts) = partition (\(_, e, _) -> finiteShape adts_ e) readParts
  return $ fillMissingSpans (Just (desugaredSpan phrase sp)) (snd (foldr bindPart (Set.empty, id) (unreadParts ++ finiteParts ++ otherParts)) tree)

-- | State on an expression a type it has to have, for RInfer to hold it to.
ascribeType :: SourceSpan -> RType -> Expr -> Expr
ascribeType sp ty e
  | ty == NotSetYet = e
  | otherwise = Expr (ann e) { ascription = Just (Ascription ty sp) } (node e)

-- ---------------------------------------------------------------------------
-- Maybe (task no-partial-functions-maybe-helpers). @Maybe a@ is @Either () a@.

-- | The names of the @Maybe@ vocabulary, all keywords.
pMaybeName :: MonadParser m => m String
pMaybeName = choice [ name <$ keyword name | name <- ["Nothing", "Just", "isNothing", "isJust", "fromMaybe"] ]

-- | One of 'pMaybeName''s names applied to the arguments given, possibly none.
-- Each is sugar for the @Either@ spelling:
--
-- * @Nothing@ and @Just e@ are @left ()@ and @right e@.
-- * @isNothing m@ and @isJust m@ are @isLeft m@ and @isRight m@, with @m@ held
--   to be a @Maybe@.
-- * @fromMaybe d m@ is @case m of { Nothing -> d; Just x -> x }@, so @d@ is
--   evaluated only where @m@ is @Nothing@.
--
-- Given fewer arguments than it takes, the result is a function of the rest.
-- A default given that way is drawn once, as the argument of any function is.
maybeBuiltin :: MonadParser m => Int -> SourceSpan -> String -> [Expr] -> m Expr
maybeBuiltin off sp name args = case name of
  "Nothing" -> saturating 0 (const (left unitLiteral))
  "Just" -> unary right
  "isNothing" -> unary (\m -> sisLeft (isMaybe m))
  "isJust" -> unary (\m -> sisRight (isMaybe m))
  _ -> fromMaybeOf args
  where
    unitLiteral = Expr makeTypeInfo (Constant VUnit)
    saturating arity build = knownHead off (var name) name arity True args build
    unary f = saturating 1 (construct1 (stamp . f))
    stamp = fillMissingSpans (Just (desugaredSpan phrase sp))
    phrase = "'" ++ name ++ "'"
    isMaybe = ascribeType (desugaredSpan phrase sp) (TEither TUnit NotSetYet)

    fromMaybeOf (d : m : rest) = do
      e <- eliminate d m
      return (foldl apply e rest)
    fromMaybeOf [d@(Expr _ (Constant _))] = lambdaOver (eliminate d)
    fromMaybeOf [d] = do
      -- Bound outside the lambda: one draw per partial application.
      x <- destructBinder
      rest <- lambdaOver (eliminate (var x))
      return (letIn x d rest)
    fromMaybeOf [] = lambdaOver (\d -> lambdaOver (eliminate d))

    lambdaOver f = do
      x <- ("p_m" ++) . show <$> demandUniqueNumber
      (x #->#) <$> f (var x)

    eliminate d m = do
      x <- destructBinder
      let just = maybe (error "SPLL.Parser: no constructor 'Just'") (\(_, build) -> build [PVar x]) (lookupConstructor [] "Just")
          nothing = maybe (error "SPLL.Parser: no constructor 'Nothing'") (\(_, build) -> build []) (lookupConstructor [] "Nothing")
      -- The default and the scrutinee stand side by side in the source, so
      -- their binders must not meet once one is bound around the other.
      eliminateCase [] sp phrase m [(nothing, renameBinders (allNamesExpr m) d), (just, var x)]

-- | What 'pPattern' reads a pattern it refuses as: the refusal is registered,
-- so this only has to let the parse carry on.
brokenPattern :: Pattern
brokenPattern = PVar brokenName

isBroken :: Pattern -> Bool
isBroken = elem brokenName . patternNames

brokenName :: String
brokenName = "<refused>"

-- | A pattern, in a @case@ arm or on the left of a @draw@\/@define@:
--
-- > pattern ::= application [':' pattern]
-- > application ::= constructor atom* | atom
-- > atom ::= name | '_' | constructor | '()' | '(' pattern [',' pattern] ')' | '[' pattern,* ']'
--
-- A constructor is one of a @data@ declaration, @Left@, @Right@, @Nothing@,
-- @Just@, @True@ or @False@ ('lookupConstructor'). Those of @Either@ are
-- capitalised, as in a
-- value; @left@ and @right@ are the functions that build one.
pPattern :: MonadParser m => [ADTDecl] -> m Pattern
pPattern adts_ = do
  off <- getOffset
  p <- pattern_
  let names = patternNames p
      repeated = Set.toList (Set.fromList [ n | n <- names, n /= brokenName, length (filter (== n) names) > 1 ])
  forM_ repeated $ \n -> refuse_ off ("the name '" ++ n ++ "' is bound twice in the pattern `" ++ patternPhrase p ++ "`")
  return p
  where
    refuse_ at msg = registerParseError (FancyError at (Set.singleton (ErrorFail msg)))

    pattern_ = do
      p <- application_
      rest <- optional (symbol ":" *> pattern_)
      return (maybe p (consPattern p) rest)

    application_ = do
      off <- getOffset
      start <- head_
      case start of
        Right p -> return p
        Left n -> many atom_ >>= construct off n

    atom_ = do
      off <- getOffset
      start <- head_
      either (\n -> construct off n []) return start

    -- A name still to be read as a constructor or a variable, or a pattern
    -- that is complete.
    head_ = choice
      [ Right PWild <$ lexeme (try (char '_' <* notFollowedBy (alphaNumChar <|> char '\'' <|> char '_')))
      , Right . listPattern <$> (symbol "[" *> (pattern_ `sepBy` symbol ",") <* symbol "]")
      , Right <$> parens (do
          first <- optional pattern_
          case first of
            Nothing -> return unitPattern
            Just p -> maybe p (tuplePattern p) <$> optional (symbol "," *> pattern_))
      , Left <$> (keyword "Left" <|> keyword "Right" <|> keyword "Nothing" <|> keyword "Just")
      , literal
      , Left <$> pIdentifier
      ]

    literal = do
      off <- getOffset
      _ <- lookAhead (satisfy (\c -> isDigit c || c == '-'))
      parseError $ FancyError off $ Set.singleton $ ErrorFail
        "a number is not a pattern: patterns are names and constructors. Compare with '==' in an 'if' instead"

    construct off n args = case lookupConstructor adts_ n of
      Just (arity, build)
        | length args == arity -> return (build args)
        | otherwise -> stop off ("the constructor '" ++ n ++ "' has " ++ show arity ++ (if arity == 1 then " field" else " fields")
                                 ++ ", but this pattern gives it " ++ show (length args)
                                 ++ (if length args > arity then ". Parenthesise a field that is itself a constructor with fields" else ""))
      Nothing
        | n `elem` ["left", "right"] -> stop off ("'" ++ n ++ "' is a function, not a pattern; the constructors are 'Left' and 'Right'")
        | isUpper (head n) -> stop off ("no 'data' declaration has a constructor '" ++ n ++ "'")
        | not (null args) -> stop off ("'" ++ n ++ "' is not a constructor, so it takes no arguments in a pattern")
        | isJust (lookup n (globalFEnv adts_)) -> stop off ("'" ++ n ++ "' is a function, so a pattern cannot bind it as a name")
        | otherwise -> return (PVar n)

    -- Reported at the end, with every other mistake in the file.
    stop off msg = refuse_ off msg >> return brokenPattern

-- | @let@ was the single binding form before @draw@\/@define@ split it in two.
-- It stays reserved so that old source is refused with the choice spelled out.
--
-- The refusal is *registered* (a delayed error) rather than thrown, and parsing
-- carries on reading the binding as a @draw@. The registered error is
-- reported at the @let@ itself and fails the parse all the same, and every
-- @let@ in the file is reported, not only the first. (It was originally chosen
-- because a thrown failure was backtracked over by a 'try' around each
-- declaration; see 'pProg'.)
retiredLet :: MonadParser m => m BindingKind
retiredLet = do
  off <- getOffset
  _ <- keyword "let"
  registerParseError $ FancyError off $ Set.singleton $ ErrorFail $
       "`let` is no longer a binding form; choose one of\n"
    ++ "  draw x = e in body     -- x is one sample of e, shared by every use of x\n"
    ++ "  define x = e in body   -- x stands for e itself; every use of x is an independent draw\n"
    ++ "(`draw` is what `let` used to mean)"
  return DrawBinding

-- | Give the nodes that eliminating patterns *synthesized* a span pointing back
-- at the patterns the user actually wrote.
--
-- @case e of { h : t -> b; ... }@ becomes applications of the built-in
-- @isNull@\/@head@\/@tail@ InjFs. Those nodes are real and can fail to
-- typecheck -- that is the whole of task @opaque-user-facing-errors@ -- but a
-- diagnostic that printed them would be showing the user code they never wrote.
-- Only nodes with no span of their own are stamped, so @e@ and @b@, which were
-- parsed, keep their own positions.
stampSynthesized :: SourceSpan -> [Pattern] -> Expr -> Expr
stampSynthesized sp pats = fillMissingSpans $ Just $ case pats of
  -- A plain @draw x = ...@ desugars to a LetIn and nothing else; calling
  -- that "the pattern: x" would be noise.
  [PVar _] -> sp
  _ -> desugaredSpan (patternsPhrase pats) sp

patternsPhrase :: [Pattern] -> String
patternsPhrase [p] = "the pattern: " ++ patternPhrase p
patternsPhrase ps = "the patterns: " ++ intercalate "; " (map patternPhrase ps)

-- | Give every node with no span of its own the supplied one.
--
-- Nodes that already carry a span were parsed and keep their own position;
-- everything else was built by desugaring or normalization and belongs, as far
-- as the user is concerned, to the construct being rewritten.
fillMissingSpans :: Maybe SourceSpan -> Expr -> Expr
fillMissingSpans marker = tMap fill
  where
    fill e = case srcPos (ann e) of
      Just _  -> ann e
      Nothing -> (ann e) { srcPos = marker }

-- | Record the source extent of everything a parser consumed on the node it
-- produced. Applied at the term and expression level in 'expr', which covers
-- every node the grammar builds directly.
withSpan :: MonadParser m => m Expr -> m Expr
withSpan p = do
  start <- getSourcePos
  e <- p
  end <- getSourcePos
  return (Expr (ann e) { srcPos = Just (SourceSpan start end Nothing) } (node e))

-- | @observe base pred@ -- conditioning as a total, Maybe-returning expression
-- (design mar-sum-types-observe §2/§5). Both arguments are atoms, as for any
-- other application, so a computed base or a lambda predicate is parenthesised:
-- @observe (camNN sym) (\\v -> v == 0)@. Desugars via 'SPLL.Prelude.observe'
-- into @let o = base in if pred o then right o else left ()@ over a fresh
-- binder -- there is no @Observe@ 'Expr' constructor and no inference rule of
-- its own; the existing let/if/Either machinery already gives the specified
-- semantics (@p(Just v) = p(base = v) * p(pred v)@, @p(Nothing)@ the rest of
-- the mass), and marginalising the binder out with @p(Just ANY)@ is the
-- renormalisation denominator.
pObserve :: MonadParser m => [ADTDecl] -> m Expr
pObserve adts_ = do
  _ <- keyword "observe"
  base <- atom adts_
  predicate <- atom adts_
  case predicate of
    -- A literal lambda is beta-reduced here rather than left as an 'Apply': the
    -- binder becomes the lambda's own parameter and the body becomes the
    -- condition verbatim. This is not cosmetic. Inference has to invert the
    -- condition back onto the binding, and it can only do that for occurrences
    -- it can see through -- an occurrence under an unreduced 'Apply' of a
    -- 'Lambda' defeats both point inversion and the set-valued witness
    -- fallback, so 'observe Normal (\v -> v > 0.0)' would refuse to compile
    -- while the equivalent hand-written let/if idiom compiles fine. Capture is
    -- not a concern: 'letIn' is an 'Apply' of a 'Lambda', so a free occurrence
    -- of the same name inside @base@ is evaluated outside the new binding and
    -- still refers to the outer one.
    Expr _ (Lambda param body) -> return $ observeBound param base body
    _ -> do
      binderId <- demandUniqueNumber
      return $ observe (observeBinderPrefix ++ show binderId) base predicate

-- | @error "..."@ is no expression any more: a program whose run can fail has no
-- proper output distribution (principle partial-operations-and-failure-mass). The
-- string is read, so that the parse goes on and reports every use, as for 'retiredLet'.
retiredError :: MonadParser m => m Expr
retiredError = do
  off <- getOffset
  _ <- keyword "error"
  _ <- optional (lexeme (char '"' *> many (noneOf "\"\n") *> char '"'))
  registerParseError $ FancyError off $ Set.singleton $ ErrorFail $
       "`error` is no longer an expression: a program cannot fail at run time.\n"
    ++ "Make the failure part of the result, `Nothing` where there is no answer and `Just e` where there is one:\n"
    ++ "  if ok then Just e else Nothing"
  return (Expr makeTypeInfo (Constant VUnit))

pExpr :: MonadParser m => [ADTDecl] -> m Expr
pExpr = expr

-- TODO: I think this parser should accept any pExpr instead of identifiers. Might get ambiguous parses though.

pTheta :: MonadParser m => [ADTDecl] -> m Expr
pTheta adts_ = dbg "theta" $ do
  _ <- keyword "theta"
  thetaExpr <- pExpr adts_
  theta thetaExpr <$> pTreeIndex

pSubtree :: MonadParser m => [ADTDecl] -> m Expr
pSubtree adts_ = dbg "subtree" $ do
  _ <- keyword "subtree"
  thetaExpr <- pExpr adts_
  subtree thetaExpr <$> pTreeIndex

-- | The @\@ k@ of a theta tree read. No tree has an entry at a negative index (Python
-- would count from the end).
pTreeIndex :: MonadParser m => m Int
pTreeIndex = do
  _ <- symbol "@"
  off <- getOffset
  ix <- pInt
  when (ix < 0) $ registerParseError $ FancyError off $ Set.singleton $ ErrorFail
    ("the entries of a theta tree are numbered from 0, so there is none @ " ++ show ix)
  return ix

construct1 :: (Expr -> Expr) -> [Expr] -> Expr
construct1 constructor [arg] = constructor arg
construct1 _ _ = error "tried to apply the wrong number of arguments."

construct2 :: (Expr -> Expr -> Expr) -> [Expr] -> Expr
construct2 constructor [arg1, arg2] = constructor arg1 arg2
construct2 _ _ = error "tried to apply the wrong number of arguments."

constructN :: Int -> ([Expr] -> Expr) -> [Expr] -> Expr
constructN n constructor args | n == length args = constructor args
constructN _ _ _ = error "tried to apply the wrong number of arguments."

-- Constructs a partially applied function, by wrapping the constructor in lambdas and using the bound variables as missing parameters
constructNPartial :: MonadParser m => Int -> ([Expr] -> Expr) -> [Expr] -> m Expr
constructNPartial expected constructor params = do
  let missingParamCnt = expected - length params
  substituteParamIDs <- replicateM missingParamCnt demandUniqueNumber
  let substituteParamNames = map (("p_m" ++) . show) substituteParamIDs
  let extendedArgs = params ++ map var substituteParamNames
  return $ foldl (flip (#->#)) (constructor extendedArgs) substituteParamNames

binaryFs :: [(String, Expr -> Expr -> Expr)]
binaryFs = [
  ("multF", (#*#)),
  ("multI", (#<*>#)),
  ("plusF", (#+#)),
  ("plusI", (#<+>#))
  ]

unaryFs :: [(String, Expr -> Expr)]
unaryFs = [
  ("negate", negF)
  ]

pValue :: MonadParser m => m Value
pValue = choice [pBool, try pFloat, pIntVal, try (pParenVal False), pEither, pMaybeVal, pAny, pTensorVal, pList <&> constructVList, pThetaTree <&> VThetaTree, pADTVal]

-- | An ADT value: a constructor name applied to its field values, written by
-- juxtaposition as in the expression syntax -- @Leaf@, @Node Leaf Leaf@,
-- @Node (Node Leaf Leaf) Leaf@. This is what lets a .tst file (or a CLI @-x@)
-- name an ADT-valued query point; without it the corpus can only reach an ADT
-- program through a Bool/Float projection of it.
--
-- The parser has no access to the ADT declarations, so it takes the arity from
-- what is written; a wrong arity or an unknown constructor surfaces in typing,
-- not here. Fields are parsed as atoms, so a field that is itself a
-- constructor application, a @Left@/@Right@, or anything else written by
-- juxtaposition must be parenthesised.
pADTVal :: MonadParser m => m Value
pADTVal = VADT <$> pConstructorName <*> many pValueAtom

-- | An upper-case identifier that is not one of the value keywords the value
-- grammar already spells (@True@/@False@/@ANY@/@Left@/@Right@/@ThetaTree@).
pConstructorName :: MonadParser m => m String
pConstructorName = lexeme $ try $ do
  x <- upperChar
  xs <- many (alphaNumChar <|> char '\'' <|> char '_')
  let ident = x:xs
  if ident `elem` reserved || ident `elem` ["True", "False", "ANY"]
    then fail ("reserved word: " ++ ident)
    else return ident

-- | Values allowed in a constructor field position: everything that is not
-- itself an application. A parenthesised 'pValue' escapes the restriction.
pValueAtom :: MonadParser m => m Value
pValueAtom = choice
  [ pBool, try pFloat, pIntVal
  , pParenVal True
  , nothingValue <$ keyword "Nothing"
  , pAny
  , pTensorVal
  , pList <&> constructVList
  , pThetaTree <&> VThetaTree
  , VADT <$> pConstructorName <*> pure []
  ]

-- | A value opening with a parenthesis: @()@, a tuple @(a, b)@, or, where
-- @grouped@ allows it (a constructor field), a parenthesised value @(v)@. The
-- opening parenthesis and the first component are parsed once. Trying the
-- tuple first and re-parsing the component as a parenthesised value when no
-- comma followed doubled the work per level, so a 210-deep @S (S (.. Z))@ in a
-- .tst row never finished parsing (task python-nesting-limits-stress-test).
pParenVal :: MonadParser m => Bool -> m Value
pParenVal grouped = do
  _ <- symbol "("
  choice
    [ VUnit <$ symbol ")"
    , do v <- pValue
         choice ([ VTuple v <$> (symbol "," *> pValue <* symbol ")") ]
                 ++ [ v <$ symbol ")" | grouped ])
    ]

pUnitVal :: MonadParser m => m Value
pUnitVal = do
  _ <- symbol "("
  _ <- symbol ")"
  return VUnit

pTupleVal :: MonadParser m => m Value
pTupleVal = do
  _ <- (symbol "(")
  val1 <- pValue
  _ <- symbol ","
  val2 <- pValue
  _ <- (symbol ")")
  return (VTuple val1 val2)

pConst :: MonadParser m => m Expr
pConst = (\v -> Expr makeTypeInfo (Constant v)) <$> choice
  [ pBool, try pUnsignedFloat, pUnsignedInt
  , try pUnitVal, pTupleVal, pEither, pAny
  , pList <&> constructVList, pThetaTree <&> VThetaTree
  ]

pBool :: MonadParser m => m Value
pBool = do
  b <- choice [keyword "True" >> return True, keyword "False" >> return False]
  return (VBool b)

-- Signed parsers: used by pValue (standalone values, .tst files, CSV).
pFloat :: MonadParser m => m Value
pFloat = dbg "float" $ VFloat <$> lexeme (L.signed sc L.float)

pIntVal :: MonadParser m => m Value
pIntVal = dbg "int" $ VInt <$> lexeme (L.signed sc L.decimal)

-- Unsigned parsers: used by pConst inside the expression atom.
-- The expression parser handles unary minus via the operator table,
-- so atoms must not greedily consume a leading '-'.
pUnsignedFloat :: MonadParser m => m Value
pUnsignedFloat = dbg "ufloat" $ VFloat <$> lexeme L.float

pUnsignedInt :: MonadParser m => m Value
pUnsignedInt = dbg "uint" $ VInt <$> lexeme L.decimal

pInt :: MonadParser m => m Int
pInt = do
  sign <- optional (symbol "-")
  i <- lexeme L.decimal
  return (if isJust sign then -i else i)

pEither :: MonadParser m => m Value
pEither = do
  side <- choice[keyword "Left", keyword "Right"]
  v <- pPayload
  case side of
    "Left" -> return $ VEither (Left v)
    "Right" -> return $ VEither (Right v)
    s -> fail $ "Unrecognized Either constructor: " ++ s

-- | @Nothing@ and @Just v@ in a query value: the @Left ()@ and @Right v@ they
-- abbreviate.
pMaybeVal :: MonadParser m => m Value
pMaybeVal = choice
  [ nothingValue <$ keyword "Nothing"
  , VEither . Right <$> (keyword "Just" *> pPayload) ]

-- | What follows @Left@, @Right@ or @Just@: a value, which may be parenthesised
-- as in program source (@Just (-1)@, @Right (Obj 1 0.5)@).
pPayload :: MonadParser m => m Value
pPayload = pParenVal True <|> pValue

nothingValue :: Value
nothingValue = VEither (Left VUnit)

pAny :: MonadParser m => m Value
pAny = do
  _ <- keyword "ANY"
  return VAny

pThetaTree :: MonadParser m => m ThetaTree
pThetaTree = do
  _ <- keyword "ThetaTree"
  _ <- symbol "["
  thetas <- (L.signed sc (lexeme L.float)) `sepBy` symbol ","
  _ <- symbol "]"
  _ <- symbol "["
  subtrees <- pThetaTree `sepBy` symbol ","
  _ <- symbol "]"
  return $ ThetaTree thetas subtrees

parseFromList :: MonadParser m => [(String, b)] -> m b
parseFromList kvlist = do
  key <- choice (map (symbol . fst) kvlist)
  case (lookup key kvlist) of
    Nothing -> error "unexpected parse error"
    Just value -> return value

rTypes :: [(String, RType)]
rTypes = [("Int", TInt), ("Float", TFloat), ("Bool", TBool), ("Symbol", TSymbol), ("Unit", TUnit)]

-- this function needs to handle compound types such as "Int -> Float" as well 
-- first, we want to try parsing a compound type, and if that fails assume that a simple type is there instead.
pType :: MonadParser m => m RType
pType = dbg "type" $ choice [pEitherType, pTensorType, try pCompoundType, pSimpleType]

-- | @Tensor[e1, ..., en] τ@ (design tensors-in-core-language §2.5): a statically
-- shaped tensor of a scalar element type. @Tensor@ is a type keyword only when a
-- @[@ follows it, so the word stays usable as an ADT name.
--
-- Every malformed spelling is a /registered/ error at its own position (like
-- 'retiredLet'), not a 'fail': this parser runs under the 'try' of
-- 'pCompoundType' when it is one side of an arrow, and a thrown failure there
-- would be rewound and blamed on the opening parenthesis. Refused:
--
--   * rank 0 (@Tensor[] Float@) and a non-positive extent;
--   * a nested spelling (@Tensor[2] (Tensor[3] Float)@ or @Tensor[2] Tensor[3]
--     Float@), rejected rather than normalized to @Tensor[2,3] Float@ (§2.3:
--     normalizing would make that a law that can never be removed);
--   * any element type that is not a scalar base type ('isTensorElemType').
pTensorType :: MonadParser m => m RType
pTensorType = dbg "TensorType" $ do
  _ <- try (keyword "Tensor" <* lookAhead (char '['))
  shapeOff <- getOffset
  _ <- symbol "["
  extents <- lexeme L.decimal `sepBy` symbol ","
  _ <- symbol "]"
  when (null extents) $
    registerParseError $ FancyError shapeOff $ Set.singleton $ ErrorFail
      "a tensor needs at least one axis: `Tensor[] t` has rank 0, which is not a shape; write a scalar type instead"
  when (any (<= (0 :: Int)) extents) $
    registerParseError $ FancyError shapeOff $ Set.singleton $ ErrorFail
      ("every tensor extent must be positive, got " ++ show extents)
  elemOff <- getOffset
  -- A parenthesized element is read too, so that the nested spelling
  -- @Tensor[2] (Tensor[3] Float)@ reaches the diagnostic below rather than
  -- failing as an unreadable type.
  elemTy <- try (parens SPLL.Parser.pType) <|> SPLL.Parser.pType
  let shape = map EFixed extents
  case elemTy of
    TTensor inner innerElem -> registerParseError $ FancyError elemOff $ Set.singleton $ ErrorFail
      ("nested tensor type: a tensor's element must be a scalar (Float, Int, Bool or Symbol). "
       ++ "Nested tensors are not normalized; write one shape, e.g. Tensor"
       ++ prettyShape (shape ++ inner) ++ " " ++ prettyRType innerElem ++ " instead")
    _ | not (isTensorElemType elemTy) -> registerParseError $ FancyError elemOff $ Set.singleton $ ErrorFail
      ("a tensor's element type must be a scalar (Float, Int, Bool or Symbol), got " ++ prettyRType elemTy)
    _ -> return ()
  return (TTensor shape elemTy)

pEitherType :: MonadParser m => m RType
pEitherType = dbg "EitherType" $ do
  _ <- keyword "Either"
  lType <- SPLL.Parser.pType
  rType_ <- SPLL.Parser.pType
  return $ TEither lType rType_

pCompoundType :: MonadParser m => m RType
pCompoundType = dbg "CompoundType" $ parens $ do
  left_ <- SPLL.Parser.pType
  combinator <- pTypeCombinator
  right_ <- SPLL.Parser.pType
  return $ combinator left_ right_
    where
      pTypeCombinator = parseFromList combinators
      combinators = [("->", TArrow), ("," , Tuple)]

pSimpleType :: MonadParser m => m RType
pSimpleType = dbg "SimpleType" $
  choice [try pUnitType, try $ parseFromList rTypes, pTypeIdentifier <&> TADT]

pUnitType :: MonadParser m => m RType
pUnitType = do
  _ <- symbol "("
  _ <- symbol ")"
  return TUnit

-- | A rank-1 tensor value, @[| v1, ..., vn |]@ (the literal spelling of design
-- tensors-in-core-language, D8): what a query or a @.tst@ row names a
-- @Tensor[n] t@ value with (task tensor-gaussian-heads-rd-diffusion). A value
-- only -- the expression literal is slice S3's. Rank 0 is not a shape, so it
-- is never empty.
pTensorVal :: MonadParser m => m Value
pTensorVal = do
  _ <- try (symbol "[|")
  values <- pCSV
  _ <- symbol "|]"
  when (null values) (fail "a tensor value has at least one element: rank 0 is not a shape")
  return (VTensor [EFixed (length values)] values)

pList :: MonadParser m => m [Value]
pList = do
  _ <- (symbol "[")
  values <- pCSV
  _ <- (symbol "]")
  return values

pListExpr :: MonadParser m => [ADTDecl] -> m Expr
pListExpr adts_ = do
  open <- getSourcePos
  _ <- (symbol "[")
  exprs <- expr adts_ `sepBy` (symbol ",")
  _ <- closer "']'" "'['" open (symbol "]")
  return (foldr cons nul exprs)

valueParser :: MonadParser m => m Value
valueParser = pValue

pCSV :: MonadParser m => m [Value]
pCSV = valueParser `sepBy` (symbol ",")

-- | One top-level declaration after the @data@ block.
data TopDecl = TopFunction FnDecl | TopNeural NeuralDecl | TopSignature FnSignature

pDefinition :: MonadParser m => [ADTDecl] -> m TopDecl
pDefinition adts_ = choice [TopNeural <$> pNeural, TopSignature <$> pSignature, TopFunction <$> pFunction adts_]

-- | A top-level type signature, @name :: T@ (task
-- per-value-query-over-enumerated-slot). Only @name ::@ is tentative: it is
-- what tells a signature from a definition, and once it has been read the
-- signature is committed, so a broken type is reported where it breaks.
--
-- The type is 'pSigType''s grammar: the ordinary types, arrows without
-- parentheses at the top (@Symbol -> (Int, Bool)@), tuples of any width, and
-- the per-value marker @Enumerated t@ on the result or on a tuple component
-- of it. Where the marker may stand is checked here, not later, so a misplaced
-- one is reported at its own position.
pSignature :: MonadParser m => m FnSignature
pSignature = dbg "signature" $ do
  name <- try (pIdentifier <* symbol "::")
  st <- pSigType
  marks <- sigMarks st
  return (FnSignature name (eraseSig st) marks)

-- | A signature type before its @Enumerated@ markers are erased. The offset
-- of each marker is kept for its diagnostic.
data SigType = SigPlain RType
             | SigEnum Int SigType
             | SigTuple [SigType]
             | SigList SigType
             | SigArrow SigType SigType

eraseSig :: SigType -> RType
eraseSig (SigPlain t) = t
eraseSig (SigEnum _ t) = eraseSig t
eraseSig (SigTuple ts) = foldr1 Tuple (map eraseSig ts)
eraseSig (SigList t) = ListOf (eraseSig t)
eraseSig (SigArrow a b) = TArrow (eraseSig a) (eraseSig b)

pSigType :: MonadParser m => m SigType
pSigType = do
  lhs <- pSigTerm
  rhs <- optional (symbol "->" *> pSigType)
  return (maybe lhs (SigArrow lhs) rhs)

pSigTerm :: MonadParser m => m SigType
pSigTerm = do
  off <- getOffset
  marked <- optional (keyword "Enumerated")
  sigAtom <- pSigAtom
  return (maybe sigAtom (const (SigEnum off sigAtom)) marked)

-- | A list type @[t]@, a parenthesized group (unit, a parenthesized type, or a tuple of any
-- width), else any type 'pType' reads that does not start with a parenthesis.
pSigAtom :: MonadParser m => m SigType
pSigAtom = choice
  [ SigList <$> (symbol "[" *> pSigType <* symbol "]")
  , do _ <- symbol "("
       inner <- pSigType `sepBy` symbol ","
       _ <- symbol ")"
       return $ case inner of
         []  -> SigPlain TUnit
         [t] -> t
         ts  -> SigTuple ts
  , SigPlain <$> SPLL.Parser.pType ]

-- | The marked slots of a signature, as accessor paths into its codomain.
-- A marker is allowed on the codomain itself or on a component of a tuple
-- in it, at any tuple depth; one inside a parameter type, inside another
-- marker, or on a function-typed component is a registered error at its
-- position.
sigMarks :: MonadParser m => SigType -> m [[SigStep]]
sigMarks = codomain
  where
    codomain (SigArrow a b) = refuseIn "a parameter type" a >> codomain b
    codomain t = slots [] t
    slots path t = case t of
      SigPlain _ -> return []
      SigEnum _ inner -> refuseIn "another Enumerated" inner >> return [path]
      SigTuple ts -> concat <$> sequence
        [ slots (path ++ replicate i SigSnd ++ [SigFst | i < length ts - 1]) c | (i, c) <- zip [0 ..] ts ]
      SigArrow a b -> refuseIn "a function-typed result component" a >> refuseIn "a function-typed result component" b >> return []
      SigList inner -> refuseIn "a list element type (a slot inside a list is not supported yet)" inner >> return []
    refuseIn what t = case t of
      SigPlain _ -> return ()
      SigEnum off inner -> do
        registerParseError $ FancyError off $ Set.singleton $ ErrorFail
          ("'Enumerated' marks a slot of the function's result for a per-value query, and cannot stand inside "
           ++ what ++ ". Write it on the result type or on one of the result's tuple components, e.g. "
           ++ "f :: Symbol -> (Enumerated Int, Bool)")
        refuseIn what inner
      SigTuple ts -> mapM_ (refuseIn what) ts
      SigList inner -> refuseIn what inner
      SigArrow a b -> refuseIn what a >> refuseIn what b

--TODO: Add validation via AutoNeural.
pNeural :: MonadParser m => m NeuralDecl
pNeural = dbg "neural" $ do
  _ <- keyword "neural"
  name <- pIdentifier
  _ <- symbol "::"
  ty <- SPLL.Parser.pType
  multiVal <- optional (symbol "of" *> pNeuralMultiValue)
  return (name, ty, multiVal)

pNeuralMultiValue :: MonadParser m => m MultiValue
pNeuralMultiValue = dbg "multiVal" $ do
  choice [try pMultiAuto, try pMultiContinuous, try pMultiTypeDef, try pMultiTypeRef, try pMultiTuple, pMultiDiscretes, pMultiADT, try pMultiEither]

-- | "_": auto-derive this slot's MultiValue from its RType (full enumeration for
-- discrete/Bool/ADT/Tuple/Either, continuous for Float; Int/Symbol cannot be derived).
pMultiAuto :: MonadParser m => m MultiValue
pMultiAuto = dbg "multiAuto" $ do
  _ <- lexeme $ char '_' <* notFollowedBy (alphaNumChar <|> char '\'' <|> char '_')
  return MultiAuto

-- | "Real": a continuous (Float) leaf within a composite MultiValue annotation.
pMultiContinuous :: MonadParser m => m MultiValue
pMultiContinuous = dbg "multiContinuous" $ do
  _ <- keyword "Real"
  return MultiContinuous

pMultiTypeDef :: MonadParser m => m MultiValue
pMultiTypeDef = do
  depth <- pDepth
  name <- pTypeIdentifier
  _ <- symbol "."
  inner <- pNeuralMultiValue
  return (resolveMultiValueTypeDecl depth inner (name, inner))

-- | How many levels of constructors a recursive type is unrolled to.
pDepth :: MonadParser m => m Int
pDepth = do
  off <- getOffset
  depth <- pInt
  if depth >= 1 then return depth else parseError $ FancyError off $ Set.singleton $ ErrorFail $
    "a depth counts the levels of constructors a network can answer, so it is at least 1, not " ++ show depth

pMultiTypeRef :: MonadParser m => m MultiValue
pMultiTypeRef = pTypeIdentifier <&> MultiTypeRef

pMultiDiscretes :: MonadParser m => m MultiValue
pMultiDiscretes = dbg "multiDisc" $ do
  _ <- symbol "["
  csv <- pCSV
  _ <- symbol "]"
  return $ MultiDiscretes csv

pMultiEither :: MonadParser m => m MultiValue
pMultiEither = dbg "multiEith" $ parens $ do
  l <- pNeuralMultiValue
  _ <- symbol "|"
  r <- pNeuralMultiValue
  return $ MultiEither l r

pMultiTuple :: MonadParser m => m MultiValue
pMultiTuple = dbg "multiTuple" $ parens $ do
  l <- pNeuralMultiValue
  _ <- symbol ","
  r <- pNeuralMultiValue
  return $ MultiTuple l r

pMultiADT :: MonadParser m => m MultiValue
pMultiADT = dbg "multiADT" $ do
  _ <- symbol "{"
  constrs <- sepBy (
    (do
      cName <- pIdentifier
      params <- many pNeuralMultiValue
      return (cName, params))
    ) (symbol "|")
  _ <- symbol "}"
  return $ MultiADT constrs

pFunction :: MonadParser m => [ADTDecl] -> m FnDecl
pFunction adts_ = dbg "function" $ do
  name <- pIdentifier
  args <- many pIdentifier
  _ <- symbol "="
  e <- pExpr adts_
  let lambdas = foldr (#->#) e args
  return (name, resolveDefines lambdas)

pADT :: MonadParser m => m ADTDecl
pADT = dbg "ADT" $ do
  _ <- keyword "data"
  name <- pTypeIdentifier
  _ <- symbol "="
  constrs <- pADTConstructor `sepBy1` symbol "|"
  -- Optional trailing `depth N`: the default unroll depth used when a neural net
  -- auto-derives an enumeration of this (recursive) type. See ADTDecl.adtDepth.
  depth <- optional (keyword "depth" *> pDepth)
  return $ ADTDecl {dataName=name, constructors=constrs, adtDepth=depth}

pADTConstructor :: MonadParser m => m ADTConstructorDecl
pADTConstructor = dbg "ADT Constr" $ do
  name <- builtinName <|> pIdentifier
  fields <- pADTField `sepBy` symbol ","
  return (name, fields)

  where
    -- The likely first try at a @Maybe@ of one's own.
    builtinName = do
      off <- getOffset
      name <- pMaybeName
      registerParseError $ FancyError off $ Set.singleton $ ErrorFail $
        "'" ++ name ++ "' is built in (Maybe a is Either () a) and cannot be declared. Use the built-in, or rename."
      return name

pADTField :: MonadParser m => m (String, RType)
pADTField = do
    -- Only "name ::" is tentative: it is what tells a field from a trailing
    -- @depth N@. Once it is there the field is committed, so a broken type is
    -- reported where it breaks instead of being rewound.
    fieldName <- try (pIdentifier <* symbol "::")
    fieldType <- choice [SPLL.Parser.pType <&> Left, pTypeIdentifier <&> Right]
    let fieldRT = case fieldType of
                    Left rt -> rt
                    Right adt -> TADT adt
    return (fieldName, fieldRT)

-- | A whole program: @data@ declarations, then definitions, then end of input.
--
-- Neither list is parsed under 'try'. Each declaration starts with a token that
-- identifies it (@data@, @neural@, or the defined name) and fails without
-- consuming when that is absent, which is what ends each 'many'. A declaration
-- that has begun and then breaks must report *its* error. Under 'try' it was
-- rewound instead, 'many' stopped there as if the program had ended, and 'eof'
-- blamed column 1 of the broken declaration with "expecting end of input" --
-- often on a line nothing was wrong with, the mistake being an unclosed
-- parenthesis further down the same definition (task
-- parser-paren-error-misleading-location).
pProg :: MonadParser m => m Program
pProg = do
  scTop
  adtsDecls <- dbg "trying ADTs" (many (pADT <* scTop))
  defs <- dbg "trying definition" (many (pDefinition adtsDecls <* scTop))
  _ <- eof
  return (aggregateDefinitions adtsDecls defs)

-- | "neural writeLogits :: T of M" registers a standalone PartitionPlan annotation for the
-- RType T (the registry; see SPLL.Lang.Types.writeLogitsDecls), rather than declaring a
-- callable neural network -- 'writeLogits' is therefore a reserved network name. Every other
-- NeuralDecl's "of" clause is sugar that also registers into this registry, keyed by
-- the declaration's target/source type (see 'neuralValueType').
aggregateDefinitions :: [ADTDecl] -> [TopDecl] -> Program
aggregateDefinitions adts_ (TopFunction fn : tail_) = rest { functions = fn : functions rest }
  where rest = aggregateDefinitions adts_ tail_
aggregateDefinitions adts_ (TopSignature sig : tail_) = rest { signatures = sig : signatures rest }
  where rest = aggregateDefinitions adts_ tail_
aggregateDefinitions adts_ (TopNeural nr@(name, ty, mtag) : tail_)
  | name == "writeLogits" = rest { writeLogitsDecls = (ty, fromMaybe MultiAuto mtag) : writeLogitsDecls rest }
  | otherwise = rest { neurals = nr : neurals rest, writeLogitsDecls = sugar ++ writeLogitsDecls rest }
  where
    rest = aggregateDefinitions adts_ tail_
    sugar = case (mtag, neuralValueType ty) of
      (Just mv, Just target) -> [(target, mv)]
      _ -> []
aggregateDefinitions adts_ [] = Program [] [] adts_ [] []

tryParseExpr :: FilePath -> String -> Either (ParseErrorBundle String Void) Expr
tryParseExpr filename src = do
  (res, _) <- runParser (runStateT parseExpr 0) filename src
  return res

tryParseProgram :: FilePath -> String -> Either (ParseErrorBundle String Void) Program
tryParseProgram filename src = do
  (prog, _) <- runParser (runStateT pProg 0) filename src
  case normalize prog of
    Right prog_ -> Right prog_
    Left err -> Left $ ParseErrorBundle ((FancyError 0 (Set.singleton (ErrorFail err))) :| []) emptyPosState

emptyPosState :: PosState String
emptyPosState = PosState "" 0 (initialPos "<string>") (mkPos 0) ""

pNull :: MonadParser m => m Expr
pNull = do
  _ <- symbol "[]"
  return $ nul

-- | Parses "(expr)" and "(expr, expr)" sharing a single parse of the first
-- component. A prior version tried a standalone pTuple (parse expr, require
-- comma) before falling back to a standalone parenthesized-expr parser (parse
-- expr again); on a failed tuple guess that re-parsed the whole first
-- component from scratch. Since every nested paren re-triggers the same
-- doubling, a chain of N nested parenthesized subexpressions (e.g. a
-- right-nested if/accessor chain) cost O(2^N) instead of O(N) -- 12 levels of
-- nesting alone measured at 160+ seconds to parse (testCases/planEnumInlineWide).
--
-- It also reads @()@: the unit literal used to be reached only by letting this
-- parser fail on it and backtracking into 'pConst', and the 'try' that took
-- was the same one that rewound a genuinely unclosed parenthesis.
pTuple :: MonadParser m => [ADTDecl] -> m Expr
pTuple adts_ = parens $ do
  first <- optional (expr adts_)
  case first of
    Nothing -> return (Expr makeTypeInfo (Constant VUnit))
    Just x -> do
      rest <- optional (symbol "," *> expr adts_)
      return $ maybe x (tuple x) rest


-- | Parse atomic expressions (no recursion)
atom :: MonadParser m => [ADTDecl] -> m Expr
atom adts_ = choice [
    pNull,
    pListExpr adts_,
    pTuple adts_,  -- "()", "(expr)" and "(expr, expr)" -- see pTuple
    pUniform,     -- Built-in distributions
    pNormal,
    try pConst,   -- Constants (numbers); a literal is small and self-contained
    pBareMaybeName, -- "Nothing", or "Just" and friends as function values
    var <$> pIdentifier  -- Variables last
  ] <* sc
  where
    pBareMaybeName = do
      off <- getOffset
      start <- getSourcePos
      name <- pMaybeName
      end <- getSourcePos
      maybeBuiltin off (SourceSpan start end Nothing) name []

-- | Parse expressions that start with keywords
keywordExpr :: MonadParser m => [ADTDecl] -> m Expr
keywordExpr adts_ = dbg "keywordExpr" $ choice [
    pIfThenElse adts_,
    pBinding adts_,
    pCase adts_,
    pLambda adts_,
    pTheta adts_,
    pSubtree adts_,
    pObserve adts_,
    retiredError
  ] <* sc

-- | Lambda expressions
pLambda :: MonadParser m => [ADTDecl] -> m Expr
pLambda adts_ = do
    open <- getSourcePos
    _ <- symbol "\\"
    params <- some pIdentifier
    _ <- closer "'->'" "lambda '\\'" open (symbol "->")
    body <- expr adts_
    return $ foldr (#->#) body params

-- | Parse function application
-- This handles both normal application and built-in functions like multF
application :: MonadParser m => [ADTDecl] -> m Expr
application adts_ = dbg "application" $ do
    -- Both the callee and the arguments are stamped here rather than relying on
    -- 'expr'/'term': those wrap the application as a whole, so an argument atom
    -- would otherwise reach the solver with no position of its own, and a type
    -- error blamed on an argument would have nowhere to point.
    headOff <- getOffset
    start <- getSourcePos
    builtin <- optional pMaybeName
    case builtin of
      Just name -> do
        args <- many (withSpan (atom adts_))
        end <- getSourcePos
        maybeBuiltin headOff (SourceSpan start end Nothing) name args
      Nothing -> namedApplication headOff
  where
  namedApplication headOff = do
    func <- withSpan (atom adts_)
    -- atom already covers "(expr)"/"(expr, expr)" via pTuple; a separate
    -- parens(expr) fallback here would re-parse the same paren contents a
    -- second time on every atom-alternative failure (see pTuple's comment).
    --
    -- No 'try' around an argument: an atom that is not there fails without
    -- consuming and ends the list, while one that was begun and is broken --
    -- a parenthesis never closed -- must fail here, where it is broken. A
    -- 'try' ended the argument list silently at the open parenthesis instead.
    args <- many (withSpan (atom adts_))
    case func of
        Expr _ (Var name) -> case lookup name binaryFs of
            Just constructor -> knownHead headOff func name 2 False args (construct2 constructor)
            Nothing -> case lookup name unaryFs of
                Just constructor -> knownHead headOff func name 1 False args (construct1 constructor)
                Nothing -> case lookup name (globalFEnv adts_) of
                  Just _ -> knownHead headOff func name (parameterCount adts_ name) True args
                              (constructN (parameterCount adts_ name) (injF name))
                  Nothing -> return $ foldl apply func args
        _ -> return $ foldl apply func args

-- | Builds the application of a head the parser gives special treatment (a
-- built-in binary/unary operator function, an InjF, or an ADT-derived
-- constructor/projector/discriminator) once its arguments are known, checking
-- them against the head's arity. Those heads are not first-class: they cannot
-- be over-applied, and the operator functions cannot be partially applied
-- either (@partialOk@).
--
-- An arity mismatch is reported with 'registerParseError' at the head's
-- position, and the parse then carries on with a well-formed stand-in, so
-- every mismatch in the file is reported. When this was written, a plain
-- 'fail' here was discarded by the backtracking around it -- 'term''s
-- @try (application ...)@ and 'pProg''s @try@ around each definition, both
-- since removed -- and the author saw a generic "unexpected ... / expecting
-- end of input" somewhere unrelated, with no mention of the arity (task
-- parser-injf-overapplication-error).
knownHead :: MonadParser m => Int -> Expr -> String -> Int -> Bool -> [Expr] -> ([Expr] -> Expr) -> m Expr
knownHead off func name arity partialOk args constructor
  | given == arity = return (constructor args)
  | given < arity && partialOk = constructNPartial arity constructor args
  | otherwise = do
      registerParseError (FancyError off (Set.singleton (ErrorFail msg)))
      -- Stand-in only: the registered error fails the parse as a whole.
      return (foldl apply func args)
  where
    given = length args
    plural n = show n ++ (if n == 1 then " argument" else " arguments")
    msg = "'" ++ name ++ "' takes " ++ plural arity ++ ", but is applied to " ++ show given ++ "."
       ++ (if given > arity
             then "\n  A built-in or data-derived function cannot be applied to more arguments than it takes."
               ++ "\n  If a later argument is itself an application, parenthesise it: '" ++ name ++ " (f x)'."
             else "\n  '" ++ name ++ "' cannot be partially applied; supply all of its arguments.")


-- | Main expression parser using makeExprParser
expr :: MonadParser m => [ADTDecl] -> m Expr
expr adts_ = dbg "expr" $ withSpan (makeExprParser term opTable)
  where
    -- Both levels are stamped: 'term' gives each operand its own span, and the
    -- outer 'withSpan' covers the node 'makeExprParser' builds for an infix
    -- operator, which no operand's span would reach.
    --
    -- Neither alternative is under 'try'. An application starts with an atom
    -- and a keyword expression with a keyword, and each fails without
    -- consuming when its start is absent. Once one has begun, its failure is
    -- the error to report: rewinding it made 'pProg' blame column 1 of the
    -- definition with "expecting end of input" (task
    -- parser-paren-error-misleading-location).
    term = withSpan $ choice [
        application adts_,
        keywordExpr adts_
      ]

-- | Top level entry point
parseExpr :: MonadParser m => m Expr
parseExpr = resolveDefines <$> (sc *> expr [] <* eof)

-- | Parse a parenthesized expression
parens :: MonadParser m => m a -> m a
parens p = do
  open <- getSourcePos
  _ <- char '(' *> sc
  x <- p
  _ <- closer "')'" "'('" open (char ')' *> sc)
  return x

-- | The token that finishes a construct: a closing bracket, or the next
-- keyword of a multi-keyword form (@then@\/@else@ of an @if@, @in@ of a
-- binding, @->@ of a lambda). When it is missing, say which token was expected,
-- what was found instead, and where the construct it belongs to was opened:
--
-- > expected ')' to match the '(' at line 4, column 8, but found 'else'
--
-- The position of the error is where the token was expected, which is the
-- first place the mistake is detectable; the opener's position is what lets
-- the author find the other end. Megaparsec's own message here was an
-- "expecting" list of every operator and atom that could have continued the
-- expression, with the one token that mattered somewhere in the middle. The
-- error is fancy, so that list is not merged back into it.
closer :: MonadParser m => String -> String -> SourcePos -> m a -> m a
closer expected opener open p = p <|> do
  off <- getOffset
  found <- describeNext
  parseError $ FancyError off $ Set.singleton $ ErrorFail $
    "expected " ++ expected ++ " to match the " ++ opener ++ " at line "
      ++ show (unPos (sourceLine open)) ++ ", column " ++ show (unPos (sourceColumn open))
      ++ ", but found " ++ found

-- | A short description of the input ahead, for a diagnostic. Consumes nothing.
describeNext :: MonadParser m => m String
describeNext = lookAhead $ choice
  [ "the end of the input" <$ eof
  , "the end of the input" <$ try (space1 *> eof)
  , "the end of the definition (the next line is not indented)" <$ eol
  , (\w -> "'" ++ w ++ "'") <$> identifierChars
  , (\c -> "'" ++ [c] ++ "'") <$> anySingle
  ]

multLikeOpList :: [([Char], Expr -> Expr -> Expr)]
multLikeOpList = [("**", (#<*>#)), ("*", (#*#)), ("/", (#/#)), ("&&", (#&&#))]

addLikeOpList :: [([Char], Expr -> Expr -> Expr)]
addLikeOpList = [("++", (#<+>#)), ("~~", (#<->#)), ("+", (#+#)), ("-", \a b -> a #+# (negF b)), ("||", (#||#))]

listManipulationOpList :: [([Char], Expr -> Expr -> Expr)]
listManipulationOpList = [(":", (#:#))]

cmpOpList :: [([Char], Expr -> Expr -> Expr)]
cmpOpList = [(">", (#>#)), ("<", (#<#)), (":", (#:#)), ("==", (#==#))]

funLikeOps :: [([Char], Expr -> Expr)]
funLikeOps = [("not", (#!#))]

-- Fold negation into literal constants so that roundtrip works for negative literals.
smartNeg :: Expr -> Expr
smartNeg (Expr ti (Constant (VFloat f))) = Expr ti (Constant (VFloat (-f)))
smartNeg (Expr ti (Constant (VInt i)))   = Expr ti (Constant (VInt (-i)))
smartNeg e                         = negF e

prefixOps :: MonadParser m => [Operator m Expr]
prefixOps = [Prefix (smartNeg <$ try (symbol "-" <* notFollowedBy (char '>')))]

mkInfixOp :: MonadParser m => [([Char], Expr -> Expr -> Expr)] -> [Operator m Expr]
mkInfixOp tbl = map infx tbl
  where infx (name, f) = InfixL (f <$ symbol name)

mkPrefixOp :: MonadParser m => [([Char], Expr -> Expr)] -> [Operator m Expr]
mkPrefixOp tbl = map infx tbl
  where infx (name, f) = Prefix (f <$ keyword name)


-- | Operator table (precedence and associativity)
opTable :: MonadParser m => [[Operator m Expr]]
opTable =
  [ mkPrefixOp funLikeOps ++ prefixOps,
    mkInfixOp multLikeOpList,
    mkInfixOp addLikeOpList,
    mkInfixOp listManipulationOpList,
    mkInfixOp cmpOpList
  ]


type ExprBuilder m = [Expr] -> m (Either String Expr)
type BuilderMap m = Map.Map String (ExprBuilder m)

-- | Normalize a Program
--  After normalization, all Vars should be properly resolved as either a ReadNN, a InjF, or a plain Var.
normalize :: Program -> Either String Program
normalize prog =
  let neuralMap = buildNeuralMap (neurals prog) :: BuilderMap (State Int)
      invMap = buildInvMap (adts prog)
      globalFunctionMap = globalFunctions prog
      injFMap = buildInjFMap prog
      paramMap = Map.unions [neuralMap, invMap, injFMap]  -- neural builders take precedence
      functionMap = Map.unions [globalFunctionMap, injFMap] -- InjF are in both Maps, because they can be partially applied, which means they can have zero parameters
  in if Map.disjoint invMap neuralMap && Map.disjoint invMap globalFunctionMap && Map.disjoint neuralMap globalFunctionMap
    then do
      --mapExprInProgram (normalizeExpr (builderMap, functionMap, Set.empty)) prog
      evalState (mapExprInProgram (normalizeExpr (paramMap, functionMap, Set.empty)) prog) 0
    else Left $ "Found identifiers that are in multiple scopes: "
                ++ intercalate ", " (overlaps [ ("a constructor", invMap), ("a neural declaration", neuralMap)
                                              , ("a definition", globalFunctionMap) ])
  where
    -- Name each clash and what claims it: a neural declaration and a
    -- definition sharing a name used to be reported with no name at all.
    overlaps scopes =
      [ "'" ++ n ++ "' (" ++ a ++ " and " ++ b ++ ")"
      | ((a, m1), i) <- zip scopes [(0 :: Int) ..], ((b, m2), j) <- zip scopes [0 ..], i < j
      , n <- Map.keys (Map.intersection m1 m2) ]

-- Build maps from identifiers to expression builders
buildNeuralMap :: MonadState Int m => [NeuralDecl] -> BuilderMap m
buildNeuralMap decls = Map.fromList
  [(name, \args -> return $ case args of
      [arg] -> Right $ readNN name arg
      _     -> Left ("Neural network '" ++ name ++ "' takes exactly one argument, but was applied to " ++ show (length args)))
   | (name, _, _) <- decls]

buildInvMap :: MonadState Int m => [ADTDecl] -> BuilderMap m
buildInvMap adts_ = Map.fromList
  [(name, \args -> case args of
    a | length a /= parameterCount adts_ name -> do
      let missingParamCnt = parameterCount adts_ name - length a
      substituteParamIDs <- replicateM missingParamCnt demandUniqueNumber
      let substituteParamNames = map (("p_m" ++) . show) substituteParamIDs
      let extendedArgs = args ++ map var substituteParamNames
      return $ Right $ foldl (flip (#->#)) (injF name extendedArgs) substituteParamNames
    _ -> return $ Right $ injF name args)
   | name <- fNames]
  where fNames = map fst (globalFEnv adts_)

globalFunctions :: MonadState Int m =>  Program -> BuilderMap m
globalFunctions prog = Map.fromList ([(name, atomicBuilder name (var name)) | (name, _) <- functions prog])

-- | An atomic builder stands for the identifier itself and is only ever looked
-- up in the no-argument position, so a non-empty argument list means the
-- normalizer applied it as if it were parametric.
atomicBuilder :: Monad m => String -> a -> [Expr] -> m (Either String a)
atomicBuilder _ built [] = return (Right built)
atomicBuilder name _ args = return (Left ("'" ++ name ++ "' takes no arguments here, but was applied to " ++ show (length args)))

buildInjFMap:: MonadState Int m => Program -> BuilderMap m
buildInjFMap prog = Map.fromList 
  [(name, \outerArgs -> case outerArgs of
      [] -> do
        substituteParamIDs <- replicateM (parameterCount (adts prog) name) demandUniqueNumber
        let substituteParamNames = map (("p_m" ++) . show) substituteParamIDs
        let args = map var substituteParamNames
        return $ Right $ foldl (flip (#->#)) (injF name args) substituteParamNames
      _ -> return (Left ("'" ++ name ++ "' takes no arguments here, but was applied to " ++ show (length outerArgs))))
    | (name, _) <- globalFEnv (adts prog)]

-- Main expression normalization function
normalizeExpr :: MonadState Int m => (BuilderMap m, BuilderMap m, Set.Set String) -> Expr -> m (Either String Expr)
normalizeExpr env@(parametricBuilders, atomicBuilders, benign) expr_ =
  case expr_ of
    -- Handle scopes first, adding bound variables before processing sub-expressions
    Expr ti (Lambda name body) -> do
      let body' = normalizeExpr (parametricBuilders, atomicBuilders, Set.insert name benign) body
      fmap (fmap (\b -> Expr ti (Lambda name b))) body'

    -- For all other expressions, normalize sub-expressions first then check for Apply pattern
    _ -> do
      subExprs <- fmap sequence (mapM (normalizeExpr env) (getSubExprs expr_))
      let mExpr = fmap (setSubExprs expr_) subExprs
      case mExpr of
        Left s -> return $ Left s
        Right expr' ->
          case expr' of
            -- Start of an Apply chain
            Expr _ (Apply (Expr _ (Apply _ _)) _) ->
              -- Need to collect all args in the chain and find base function.
              -- Collect from expr' (not expr_) so the args keep their normalization.
              let (base, args) = collectApplyChain expr'
              in case base of
                Expr _ (Var fname) | Just builder <- Map.lookup fname parametricBuilders -> do
                  build <- builder args
                  case build of
                    Left _ -> return $ Right expr' -- This prevents InjFs, which have multiple arguments from failing to build because here only one argument is applied
                    e -> return (keepSpanOf expr' e)
                _ -> return $ Right expr'
            Expr _ (Apply (Expr _ (Var fname)) arg)
              | not (Set.member fname benign)
              , Just builder <- Map.lookup fname parametricBuilders -> do
                build <- builder [arg]
                case build of
                  Left _ -> return $ Right expr' -- This prevents InjFs, which have multiple arguments from failing to build because here only one argument is applied
                  e -> return (keepSpanOf expr' e)
            Expr _ (Var fname)
              | not (Set.member fname benign)
              , Just builder <- Map.lookup fname atomicBuilders -> fmap (keepSpanOf expr') (builder [])
            _ -> return $ Right expr'

-- | A builder rebuilds an application into a @ReadNN@\/@InjF@\/projector node
-- with a fresh 'makeTypeInfo', which would otherwise throw away the position of
-- the application it is replacing, and the type its patterns gave it. Hand the
-- replacement both.
keepSpanOf :: Expr -> Either String Expr -> Either String Expr
keepSpanOf original = fmap (keepAscription . fillMissingSpans (srcPos (ann original)))
  where
    -- What a pattern says about the application's type holds for its replacement.
    keepAscription (Expr ti f) = Expr ti { ascription = ascription (ann original) } f

--replaceExpr :: Expr -> Expr -> Expr
--replaceExpr

-- Returns (base expression, arguments in application order)
collectApplyChain :: Expr -> (Expr, [Expr])
collectApplyChain (Expr _ (Apply left_ arg)) =
  let (base, args) = collectApplyChain left_
  in (base, args ++ [arg])  -- maintain order of application
-- Quick and dirty fix for multi parameter InjFs. The normalizatzion first creates a 1 parameter InjF and then stops with the normalization
-- We bypass this by tricking the normalization  that the InjF is in reality an application on a variable
collectApplyChain (Expr t (InjF (Named name) args)) = (Expr t (Var name), args)
collectApplyChain e = (e, [])

-- Helper to map over all expressions in a program
mapExprInProgram :: MonadState Int m => (Expr -> m (Either String Expr)) -> Program -> m (Either String Program)
mapExprInProgram f prog = do
  newFuncs <- mapM (\(name, expr_) -> f expr_ >>= \e -> return (name, e)) (functions prog)
  let newFuncs' = mapM (\(s, e) -> (e <&> \ex -> (s, ex))) newFuncs
  case newFuncs' of
    Right fs -> return $ Right $ prog { functions = fs }
    Left err -> return $ Left err

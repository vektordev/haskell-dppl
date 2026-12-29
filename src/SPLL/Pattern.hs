-- | Patterns of the surface language: the constructors they may name, whether a
-- set of them covers a type, and their elimination into constructor tests and
-- field reads (task @no-partial-functions-case-expression@).
--
-- A pattern never reaches a later pass. 'caseTree' turns a @case@ into the
-- @if@s and field reads a user would write by hand (@case o of { Obj c x ->
-- Obj Red x; Nil -> Nil }@ is @if isObj o then Obj Red (px o) else Nil@), and
-- 'bindPattern' turns an irrefutable @draw@\/@define@ pattern into one binding
-- per name. So a pattern has exactly the inference its guarded spelling has.
--
-- 'listFamily', 'eitherFamily', ... are the one place that says how a
-- constructor is tested and its fields are read. A read is /partial/ wherever
-- the type has another constructor, and the ones built here sit behind the
-- constructor's test, or behind the proof ('uncovered') that nothing else is
-- left.
module SPLL.Pattern
  ( Pattern(..)
  , Constructor(..)
  , lookupConstructor
  , tuplePattern
  , unitPattern
  , consPattern
  , listPattern
  , patternNames
  , patternPhrase
  , irrefutable
  , patternType
  , mergeTypes
  , uncovered
  , unreachableRows
  , splitScrutinee
  , caseTree
  , bindPattern
  ) where

import Data.List (find)
import qualified Data.Map as Map
import Data.Maybe (fromMaybe, isJust, isNothing, listToMaybe)

import SPLL.Lang.Lang (setSubExprs)
import SPLL.Lang.Types
import SPLL.Prelude
import SPLL.Typing.AlgebraicDataTypes (fieldRead)
import SPLL.Typing.RType

data Pattern
  = PVar String                   -- ^ binds the value it meets; always matches
  | PWild                         -- ^ @_@
  | PCon Constructor [Pattern]    -- ^ as many sub-patterns as 'conFields'

-- | A constructor as a pattern sees it.
data Constructor = Constructor
  { conName :: String
  , conShown :: String
    -- ^ how a diagnostic writes it; 'conName' but for @Nothing@ and @Just@
  , conTest :: Test
  , conFields :: [Expr -> Expr]    -- ^ reads each field; only defined on a value of this constructor
  , conLiteral :: Expr -> Maybe [Expr]
    -- ^ the fields as written, if the expression applies this constructor
  , conType :: [RType] -> Either (RType, RType) RType
    -- ^ the type of the value, given its fields' as far as their patterns say
    -- ('patternType')
  , conFamily :: [Constructor]     -- ^ every constructor of the type, this one included
  }

-- | How to ask a value for its constructor.
data Test
  = Only                   -- ^ the type's only constructor: nothing to ask
  | Is (Expr -> Expr)      -- ^ true on this constructor
  | IsNot (Expr -> Expr)   -- ^ false on this constructor, true on the type's other one

-- | A constructor by its name in a pattern: its number of fields, and the
-- pattern it makes of theirs. A name that abbreviates another pattern is one
-- more entry here: @Just p@ is @Right p@ and @Nothing@ is @Left ()@, both
-- saying that the @Left@ side is unit.
lookupConstructor :: [ADTDecl] -> String -> Maybe (Int, [Pattern] -> Pattern)
lookupConstructor decls name = case name of
  "True"  -> constructor boolTrue
  "False" -> constructor boolFalse
  "Left"  -> constructor eitherLeft
  "Right" -> constructor eitherRight
  "Nothing" -> Just (0, const (PCon maybeNothing [unitPattern]))
  "Just" -> constructor maybeJust
  _ -> find ((== name) . conName) (concatMap adtFamily decls) >>= constructor
  where constructor c = Just (length (conFields c), PCon c)

tuplePattern :: Pattern -> Pattern -> Pattern
tuplePattern a b = PCon con [a, b]
  where con = Constructor "(,)" "(,)" Only [tfst, tsnd] (applied "TCons") tupleType [con]
        tupleType ts = case ts of
          [x, y] -> Right (Tuple x y)
          _ -> arityError "(,)"

unitPattern :: Pattern
unitPattern = PCon con []
  where con = Constructor "()" "()" Only [] (const Nothing) (const (Right TUnit)) [con]

-- | @p : ps@
consPattern :: Pattern -> Pattern -> Pattern
consPattern p ps = PCon listCons [p, ps]

-- | @[p1, ..., pn]@
listPattern :: [Pattern] -> Pattern
listPattern = foldr consPattern (PCon listNil [])

listNil, listCons, eitherLeft, eitherRight, boolTrue, boolFalse :: Constructor
listNil  = Constructor "[]" "[]" (Is isNull) [] emptyList (const (Right (ListOf NotSetYet))) [listNil, listCons]
  where emptyList e = case node e of
          Constant (VList EmptyList) -> Just []
          _ -> Nothing
listCons = Constructor ":" ":" (IsNot isNull) [lheadPartial, ltailPartial] (applied "Cons") consType [listNil, listCons]
  where consType ts = case ts of
          [x, xs] -> mergeTypes (ListOf x) xs
          _ -> arityError ":"
eitherLeft  = Constructor "Left" "Left" (Is sisLeft) [sfromLeftPartial] (applied "left") (\ts -> Right (TEither (head ts) NotSetYet)) [eitherLeft, eitherRight]
eitherRight = Constructor "Right" "Right" (Is sisRight) [sfromRightPartial] (applied "right") (\ts -> Right (TEither NotSetYet (head ts))) [eitherLeft, eitherRight]
boolTrue  = Constructor "True" "True" (Is id) [] (const Nothing) (const (Right TBool)) [boolTrue, boolFalse]
boolFalse = Constructor "False" "False" (IsNot id) [] (const Nothing) (const (Right TBool)) [boolTrue, boolFalse]

-- | 'eitherLeft' and 'eitherRight' as @Maybe a = Either () a@. The names stay
-- @Left@ and @Right@, so the arms of one @case@ may mix both spellings.
maybeNothing, maybeJust :: Constructor
maybeNothing = eitherLeft { conShown = "Nothing", conType = const maybeOfAnything, conFamily = maybeFamily }
  where maybeOfAnything = Right (TEither TUnit NotSetYet)
maybeJust = eitherRight { conShown = "Just", conType = \ts -> Right (TEither TUnit (head ts)), conFamily = maybeFamily }

maybeFamily :: [Constructor]
maybeFamily = [maybeNothing, maybeJust]

adtFamily :: ADTDecl -> [Constructor]
adtFamily decl = family
  where
    family = [ Constructor c c (test c) [ injF (fieldRead decl f) . (: []) | (f, _) <- fields ] (applied c) (adtType (map snd fields)) family
             | (c, fields) <- constructors decl ]
    test c | length (constructors decl) == 1 = Only
           | otherwise = Is (injF ("is" ++ c) . (: []))
    -- A field's type is declared, so a pattern of another type is a mismatch
    -- here and the ADT's own type is just its name.
    adtType declared ts = TADT (dataName decl) <$ sequence (zipWith mergeTypes declared ts)

-- | The arguments of an application of the constructor function named.
applied :: String -> Expr -> Maybe [Expr]
applied name e = case node e of
  InjF (Named n) args | n == name -> Just args
  _ -> Nothing

-- | The constructor among these an expression applies, and its arguments.
literalOf :: [Constructor] -> Expr -> Maybe (Constructor, [Expr])
literalOf family e = listToMaybe [ (c, args) | c <- family, Just args <- [conLiteral c e] ]

-- | The fields of a value of this constructor.
readFields :: Constructor -> Expr -> [Expr]
readFields c v = fromMaybe (map ($ v) (conFields c)) (conLiteral c v)

arityError :: String -> a
arityError c = error ("SPLL.Pattern: wrong number of fields for " ++ c)

-- | The names a pattern binds, left to right.
patternNames :: Pattern -> [String]
patternNames (PVar n) = [n]
patternNames PWild = []
patternNames (PCon _ ps) = concatMap patternNames ps

-- | A pattern in surface syntax.
patternPhrase :: Pattern -> String
patternPhrase = go False False
  where
    -- Whether the position needs an atom, and whether it needs at least an application.
    go _ _ (PVar n) = n
    go _ _ PWild = "_"
    go asAtom asApp (PCon c ps) = case (conShown c, ps) of
      ("(,)", [a, b]) -> "(" ++ go False False a ++ ", " ++ go False False b ++ ")"
      (":", [a, b]) | Just elements <- closedList b -> "[" ++ concatMap ((++ ", ") . go False False) (init (a : elements))
                                                           ++ go False False (last (a : elements)) ++ "]"
                    | otherwise -> parenIf (asAtom || asApp) (go False True a ++ " : " ++ go False False b)
      ("Nothing", _) -> "Nothing"   -- its unit field is not written
      (n, []) -> n
      (n, _) -> parenIf asAtom (unwords (n : map (go True True) ps))
    parenIf b s = if b then "(" ++ s ++ ")" else s
    closedList (PCon c [])     | conName c == "[]" = Just []
    closedList (PCon c [a, b]) | conName c == ":"  = (a :) <$> closedList b
    closedList _ = Nothing

-- | Does the pattern match every value of its type? Decided statically: every
-- constructor in it is its type's only one.
irrefutable :: Pattern -> Bool
irrefutable (PCon c ps) = length (conFamily c) == 1 && all irrefutable ps
irrefutable _ = True

-- | What a pattern says about the type of the value it meets, 'NotSetYet'
-- where it says nothing. 'Left' gives two types that would have to be one.
patternType :: Pattern -> Either (RType, RType) RType
patternType (PCon c ps) = mapM patternType ps >>= conType c
patternType _ = Right NotSetYet

-- | The type that says what both say.
mergeTypes :: RType -> RType -> Either (RType, RType) RType
mergeTypes NotSetYet t = Right t
mergeTypes t NotSetYet = Right t
mergeTypes (Tuple a b) (Tuple c d) = Tuple <$> mergeTypes a c <*> mergeTypes b d
mergeTypes (TEither a b) (TEither c d) = TEither <$> mergeTypes a c <*> mergeTypes b d
mergeTypes (ListOf a) (ListOf b) = ListOf <$> mergeTypes a b
mergeTypes a b | a == b = Right a
               | otherwise = Left (a, b)

-- ---------------------------------------------------------------------------
-- Coverage (Maranget, "Warnings for pattern matching", 2007)

-- | A value of the scrutinee's type no pattern matches, itself as a pattern;
-- 'Nothing' when the patterns are exhaustive.
uncovered :: [Pattern] -> Maybe Pattern
uncovered ps = head <$> missing 1 [ [p] | p <- ps ]

-- | A row of @width@ patterns that none of the given rows matches.
missing :: Int -> [[Pattern]] -> Maybe [Pattern]
missing 0 rows = if null rows then Just [] else Nothing
missing width rows = case headConstructors rows of
  [] -> (PWild :) <$> missing (width - 1) (defaultRows rows)
  used@(c : _)
    | (absent : _) <- [ k | k <- conFamily c, conName k `notElem` map conName used ] ->
        (wildcards absent :) <$> missing (width - 1) (defaultRows rows)
    | otherwise -> firstJust [ rebuild k <$> missing (conArity k + width - 1) (specialise k rows) | k <- conFamily c ]
  where
    wildcards k = PCon k (replicate (conArity k) PWild)
    rebuild k row = let (fields, rest) = splitAt (conArity k) row in PCon k fields : rest
    firstJust = foldr (\x r -> maybe r Just x) Nothing

-- | The positions of the patterns that no value reaches, because the patterns
-- before them match everything they would.
unreachableRows :: [Pattern] -> [Int]
unreachableRows ps = [ i | (i, p) <- zip [0 ..] ps, not (useful [ [q] | q <- take i ps ] [p]) ]

-- | Is there a row the pattern row matches and none of the given rows does?
useful :: [[Pattern]] -> [Pattern] -> Bool
useful rows [] = null rows
useful rows row@(p : rest) = case p of
  PCon c _ -> useful (specialise c rows) (concat (specialise c [row]))
  _ -> case headConstructors rows of
    used@(c : _) | length used == length (conFamily c) ->
      or [ useful (specialise k rows) (concat (specialise k [row])) | k <- conFamily c ]
    _ -> useful (defaultRows rows) rest

conArity :: Constructor -> Int
conArity = length . conFields

-- | The distinct constructors in the first column.
headConstructors :: [[Pattern]] -> [Constructor]
headConstructors rows = Map.elems (Map.fromList [ (conName c, c) | (PCon c _ : _) <- rows ])

-- | The rows that can match a value whose first component is this constructor,
-- with its fields in the component's place.
specialise :: Constructor -> [[Pattern]] -> [[Pattern]]
specialise c rows = concatMap one rows
  where
    one (PCon k ps : rest) = [ ps ++ rest | conName k == conName c ]
    one (_ : rest) = [ replicate (conArity c) PWild ++ rest ]
    one [] = []

-- | The rows that match whatever the first component is, without it.
defaultRows :: [[Pattern]] -> [[Pattern]]
defaultRows rows = [ rest | (p : rest) <- rows, isNothing (constructorOf p) ]
  where constructorOf (PCon c _) = Just c
        constructorOf _ = Nothing

-- ---------------------------------------------------------------------------
-- Elimination

-- | A place inside the scrutinee: the fields leading to it, which name it, and
-- the expression that reads it.
data Place = Place { placePath :: [(String, Int)], placeRead :: Expr }

-- | An arm on the way down the tree: the tests still open (the pattern's
-- constructors, outermost first) and the names already bound.
data Arm = Arm { armOpen :: [(Place, Constructor, [Pattern])], armBinds :: [(String, Expr)], armBody :: Expr }

-- | Bind what a @case@ takes apart: the scrutinee over names, and the value of
-- each name with the patterns it meets.
--
-- A scrutinee written as a constructor application that some pattern looks
-- into is not a value of its own but its fields side by side, each with its own
-- name: @case (a, b) of { (Obj _ x, True) -> .. }@ tests @a@ and @b@, not
-- projections of a drawn pair. Anything else is one value under one name, and so
-- is an application some pattern names whole while none tests a field: @p@ in
-- @{ (p, True) -> p; ((a, b), _) -> .. }@ is then the drawn pair itself.
splitScrutinee :: Monad m => m String -> [Pattern] -> Expr -> m (Expr, [(String, Expr, [Pattern])])
splitScrutinee fresh ps e = case [ c | PCon c _ <- ps ] of
  (c : _) | Just (k, args) <- literalOf (conFamily c) e, not (named && all irrefutable ps) -> do
    parts <- sequence [ splitScrutinee fresh [ qs !! i | PCon c' qs <- ps, conName c' == conName k ] arg
                      | (i, arg) <- zip [0 ..] args ]
    return (setSubExprs e (map fst parts), concatMap snd parts)
  _ -> do
    n <- fresh
    return (var n, [(n, e, ps)])
  where named = not (null [ () | PVar _ <- ps ])

-- | @caseTree bind v arms@: the @case@ of @v@, names or constructors applied to
-- them ('splitScrutinee'), as nested conditionals. The arms must be exhaustive ('uncovered'). @bind@ attaches a
-- name of a pattern to the read of its place, in the arm's body.
--
-- Every body and every test is emitted once, so the result is linear in the
-- arms. A test that decides every arm still in play splits them, as in a hand
-- written chain. Where an arm needs several tests and a later arm is
-- indifferent to them, splitting would copy the later arm into both sides, one
-- doubling per such arm, so the arm's tests become one condition instead:
-- @case p of { (Left x, Left y) -> a; _ -> b }@ is
-- @if (if isLeft (fst p) then isLeft (snd p) else False) then a else b@. The
-- condition is a conditional, not an @&&@, because a later test may read a
-- field that exists only if an earlier one holds.
caseTree :: (String -> Expr -> Expr -> Expr) -> Expr -> [(Pattern, Expr)] -> Expr
caseTree bind scrutinee arms = go Map.empty [ open (Place [] scrutinee) p (Arm [] [] body) | (p, body) <- arms ]
  where
    go _ [] = error "SPLL.Pattern.caseTree: the arms are not exhaustive"
    go _ [arm] = bound arm
    go excluded (arm0 : arms0) = case armOpen first of
      [] -> bound first
      [(place, c, ps)] | null (armOpen (enter place c ps first)) ->
        split place c (bound (enter place c ps first))
      opens -> case [ t | t@(place, _, _) <- opens, all (tests place) rest ] of
        ((place, c, _) : _) ->
          split place c
            (go excluded [ enter place k ps arm | arm <- first : rest, Just (k, ps) <- [openAt place arm], conName k == conName c ])
        [] -> ifThenElse (condition first) (bound first) (go excluded rest)
      where
        (first, rest) = case map settle (filter possible (arm0 : arms0)) of
          (a : as) -> (a, as)
          [] -> error "SPLL.Pattern.caseTree: no arm is left"
        -- Where no arm is left for another constructor, the arms before took every
        -- value that has one, by a condition ('condition') this no longer knows of.
        split place c yes = case [ arm | arm <- rest, maybe True ((/= conName c) . conName . fst) (openAt place arm) ] of
          [] -> yes
          others -> branch c (placeRead place) yes (go (Map.insertWith (++) (placePath place) [conName c] excluded) others)
        ruledOut place c = conName c `elem` Map.findWithDefault [] (placePath place) excluded
        possible arm = not (or [ ruledOut place c | (place, c, _) <- armOpen arm ])
        -- Enter every constructor that is the only one left at its place.
        settle arm = case [ t | t@(place, c, _) <- armOpen arm, all (\k -> conName k == conName c || ruledOut place k) (conFamily c) ] of
          ((place, c, ps) : _) -> settle (enter place c ps arm)
          [] -> arm

    tests place arm = isJust (openAt place arm)
    openAt place arm = case [ (c, ps) | (at, c, ps) <- armOpen arm, placePath at == placePath place ] of
      (t : _) -> Just t
      [] -> Nothing

    -- The arm, its constructor at the place taken as given.
    enter place c ps arm =
      foldr (\(i, field, p) -> open (Place (placePath place ++ [(conName c, i)]) field) p)
            arm { armOpen = [ t | t@(at, _, _) <- armOpen arm, placePath at /= placePath place ] }
            (zip3 [0 ..] (readFields c (placeRead place)) ps)

    -- The arm with one more pattern to match at the place, before the others.
    open place p arm = case p of
      PWild -> arm
      PVar n -> arm { armBinds = (n, placeRead place) : armBinds arm }
      PCon c ps | length (conFamily c) == 1 -> enter place c ps arm
                | otherwise -> arm { armOpen = (place, c, ps) : armOpen arm }

    -- The arm's body, the rest of its pattern taken as given.
    bound arm = case armOpen arm of
      ((place, c, ps) : _) -> bound (enter place c ps arm)
      [] -> foldr (uncurry bind) (armBody arm) (armBinds arm)

    condition arm = case armOpen arm of
      [] -> constB True
      ((place, c, ps) : _)
        | Just (k, _) <- literalOf (conFamily c) (placeRead place) ->
            if conName k == conName c then condition arm' else constB False
        | null (armOpen arm') -> asCondition c (placeRead place)
        | otherwise -> branch c (placeRead place) (condition arm') (constB False)
        where arm' = enter place c ps arm

    -- A constructor that is written out needs no test. The arms it rules out
    -- stay, under a constant, for type inference to check.
    branch c v yes no | Just (k, _) <- literalOf (conFamily c) v = ifThenElse (constB (conName k == conName c)) yes no
    branch c v yes no = case conTest c of
      Only -> yes
      Is t -> ifThenElse (t v) yes no
      IsNot t -> ifThenElse (t v) no yes
    asCondition c v = case conTest c of
      Only -> constB True
      Is t -> t v
      IsNot t -> (#!#) (t v)

-- | Bind the names of an irrefutable pattern. @bind@ attaches one name to a
-- value in a body, and is used for the generated binders too, so a
-- destructuring @define@ stays lazy all the way down. The value is bound to a
-- generated name first and projected from that: projecting from the value
-- itself would put it into the tree once per field, each a draw of its own.
bindPattern :: Monad m => m String -> (String -> Expr -> Expr -> Expr) -> Pattern -> m (Expr -> Expr -> Expr)
bindPattern _ bind (PVar n) = return (bind n)
bindPattern fresh bind PWild = bind <$> fresh
bindPattern fresh bind (PCon c ps) = do
  fields <- sequence [ (\f -> f . readField) <$> bindPattern fresh bind p
                     | (readField, p) <- zip (conFields c) ps, not (wild p) ]
  n <- fresh
  return $ \v body -> bind n v (foldr (\field -> field (var n)) body fields)
  where wild PWild = True
        wild _ = False

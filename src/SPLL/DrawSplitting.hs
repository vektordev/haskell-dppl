-- | Splitting the @draw@ of a pair or record into one draw per field (task
-- @total-reads-compile-time@).
--
-- > draw e = (as, b) in (snd e, (tail (fst e), head (fst e)))
--
-- becomes
--
-- > (b, draw e_fst = as in (tail e_fst, head e_fst))
--
-- A read of a list, an @Either@ or an ADT of several constructors leaves
-- several cases of the drawn value (it was @[]@, or a cell), and the
-- set-witness engine measures the whole value once per combination of the
-- cases of all its reads. Reads of different fields have nothing to do with
-- each other, but their cases multiplied all the same: three objects in one
-- drawn tuple, each read once, took minutes to compile. Apart, each field is
-- inverted from its own reads only.
--
-- __Why this is sound.__ The drawn value is a constructor application (of the
-- pair, or of an ADT with one constructor), and the body reads nothing of it
-- but fields. So the body is a function of the fields. Each field's expression
-- is evaluated once, as before. A declaration without parameters stands for its
-- body, each reference to one being a draw of its own, and so does a call that
-- is handed the drawn value (@h e@), with its arguments bound. A drawn mixture
-- of products is not one: the masks of a query ("SPLL.ObservationMask") are
-- planned per constructor of the answer, and no such constructor is above both
-- halves of the split.
--
-- The new bindings then sink to where they are read: into the one operand of a
-- constructor that reads the field, or into the value of a nested binding.
-- Such a place is evaluated once, like the binding itself. Nothing moves under
-- a function value or into an @if@.
--
-- __Scope.__ Only where a field has cases at all ('hasCases'), and only where
-- it pays: some field ends in an operand that does not read all of them, or is
-- not read. Not where the value reads an enclosing @draw@, or a parameter, which
-- may be one: its fields then share that latent, and the engines invert onto it
-- through the one value they are parts of. "SPLL.Prelude" takes the split back
-- for a declaration that the modality engine admits only without it. Anything
-- else keeps its one draw, and with it the engine that answered it.
module SPLL.DrawSplitting
  ( splitDraws
  ) where

import Data.List (nub)
import qualified Data.Set as Set
import Data.Maybe (isJust)

import PredefinedFunctions (isObsConstructor)
import SPLL.DrawSinking (accessorReads, bindAs, namesIn, substAccessors)
import SPLL.Lang.Lang
import SPLL.Lang.Types
import SPLL.ReservedNames (normalName, uniformName)
import SPLL.Typing.RType (RType (..))

-- | Split and sink every such draw of an RType-inferred program. 'Nothing'
-- where there is none.
splitDraws :: Program -> Maybe Program
splitDraws prog
  | rewritten == functions prog = Nothing
  | otherwise = Just prog { functions = rewritten }
  where
    rewritten = [ (n, splitIn prog names Set.empty body) | (n, body) <- functions prog ]
    -- Every name of the program, as a split may enter another declaration.
    names = Set.unions [ namesIn body | (_, body) <- functions prog ]

-- | @taken@ holds every name in use, @local@ those bound around
-- the expression.
splitIn :: Program -> Set.Set String -> Set.Set String -> Expr -> Expr
splitIn prog taken local e = case e of
  Expr ti (Apply (Expr _ (Lambda x b)) v)
    | Just split <- splitDraw prog taken local x v ti b ->
        splitIn prog (taken `Set.union` namesIn split) local split
  Expr ti (Lambda x b) -> Expr ti (Lambda x (splitIn prog taken (Set.insert x local) b))
  _ -> setSubExprs e (map (splitIn prog taken local) (getSubExprs e))

-- | @draw x = v in b@ with a draw for each field of @v@. @letTi@ is the
-- binding's annotation, whose span the new bindings keep.
splitDraw :: Program -> Set.Set String -> Set.Set String -> String -> Expr -> TypeInfo -> Expr -> Maybe Expr
splitDraw prog taken local x v letTi b
  | not (Set.disjoint (freeVarsExpr v) local) = Nothing
  | length fields > 1
  , names' <- map fst fields, nub names' == names'
  , any (hasCases (adts prog) [] . rType . getTypeInfo . snd) fields
  , not (any (wholeBesideParts . fst) fields)
  , any snd placed = Just (foldr ((.) . fst) id placed body)
  | otherwise = Nothing
  where
    (fields, body) = fieldDraws (functions prog) x v b
    placed = map place fields
    place (n, rhs)
      | not (n `Set.member` freeVarsExpr body), cannotRaise (adts prog) rhs = (id, True)
      | otherwise = (sinkDraw (adts prog) letTi n rhs, isJust (sunkInto n))
    -- A field that a called declaration answers whole and reads elsewhere too.
    -- The call is refused where a query leaves a part of it open, and its body
    -- would drop what the other read knows of it
    -- (known issue @wholeDrawBesideItsFieldPartlyOpen@).
    wholeBesideParts n = enterCalls prog local x b /= b && countReads n body > 1 && answeredWhole n body
    countReads n e = case e of
      Expr _ (Var y) -> if y == n then 1 else 0 :: Int
      _ -> sum (map (countReads n) (getSubExprs e))
    answeredWhole n e = case e of
      Expr _ (InjF (Named c) args) | isObsConstructor (adts prog) c, any (isVar n) args -> True
      _ -> any (answeredWhole n) (getSubExprs e)
    isVar n e = case e of { Expr _ (Var y) -> y == n; _ -> False }
    -- Whether a constructor on the way has an operand that does not read the field.
    sunkInto n = operandReading (adts prog) n body

    -- The parts of a value that is a product, each under a name of its own,
    -- and the body that reads them by it.
    fieldDraws decls n rhs aliased = case productFields decls rhs of
      Just (decls', parts)
        | Just uses <- accessorReads (map fst parts) n inner, not (null uses) ->
            let names = zip (map fst parts) (freshNames [ n ++ "_" ++ f | (f, _) <- parts ])
            in foldr (\((_, part), (_, n')) (rest, acc) -> let (new, acc') = fieldDraws decls' n' part acc in (new ++ rest, acc'))
                     ([], substAccessors n names inner) (zip parts names)
      _ -> ([(n, rhs)], inner)
      where inner = readDirectly n (enterCalls prog local n aliased)
    freshNames = map (\base -> head [ n | n <- base : [ base ++ "_" ++ show i | i <- [1 :: Int ..] ]
                                        , n `Set.notMember` taken, n `notElem` map fst (functions prog) ])

    productFields decls e = case e of
      Expr _ (InjF (Named "TCons") [p, q]) -> Just (decls, [("fst", p), ("snd", q)])
      Expr ti (InjF (Named c) args)
        | TADT ty <- rType ti
        , [ADTDecl { constructors = [(c', fs)] }] <- [ d | d <- adts prog, dataName d == ty ]
        , c' == c, length fs == length args, not (null fs) -> Just (decls, zip (map fst fs) args)
      -- A declaration is a draw per reference. Looked into once on the way
      -- down, as it may be recursive.
      Expr _ (Var f)
        | f `Set.notMember` local, Just e' <- lookup f decls
        , Set.null (freeVarsExpr e' `Set.intersection` local) -> productFields (filter ((/= f) . fst) decls) e'
      _ -> Nothing

-- | The calls of declarations that are handed a variable whole, as the
-- declaration's body: @h e@ reads the fields of @e@ that @h@ reads. Not of a
-- recursive one.
enterCalls :: Program -> Set.Set String -> String -> Expr -> Expr
enterCalls prog local n body = go body
  where
    bound = local `Set.union` Set.fromList (binders body)
    binders e = case e of { Expr _ (Lambda y b) -> y : binders b; _ -> concatMap binders (getSubExprs e) }
    go e = case e of
      Expr _ (Lambda y _) | y == n -> e
      _ | Just e' <- entered e -> go e'
        | otherwise -> setSubExprs e (map go (getSubExprs e))
    entered e = case spine e [] of
      (Expr _ (Var f), args)
        | any isIt args, f `Set.notMember` bound
        , Just decl <- lookup f (functions prog)
        , f `notElem` reachable (freeVarsExpr decl)
        , Set.null (freeVarsExpr decl `Set.intersection` bound) -> bindArgs (getTypeInfo e) decl args
      _ -> Nothing
    isIt a = case a of { Expr _ (Var y) -> y == n; _ -> False }
    spine e args = case e of { Expr _ (Apply f a) -> spine f (a : args); _ -> (e, args) }
    bindArgs ti decl args = case (decl, args) of
      (_, []) -> Just decl
      (Expr _ (Lambda p b), a : rest)
        | isName a -> bindArgs ti (substituteVar p a b) rest
        | otherwise ->
            let p' = head [ q | i <- [0 :: Int ..], let q = p ++ "_c" ++ show i
                              , q `Set.notMember` Set.unions (bound : allNamesExpr decl : map allNamesExpr args) ]
            in bindAs ti p' a <$> bindArgs ti (renameFreeVar p p' b) rest
      _ -> Nothing
    -- A name of a value; a declaration's would draw at each use.
    isName a = case a of { Expr _ (Var y) -> y == n || y `Set.member` bound; Expr _ (Constant _) -> True; _ -> False }
    reachable = Set.toList . grow
    grow known
      | Set.size more == Set.size known = known
      | otherwise = grow more
      where more = Set.unions (known : [ freeVarsExpr d | (g, d) <- functions prog, g `Set.member` known ])

-- | A variable read by its own name where a nested binding only renames it, as
-- the pattern of @draw (a, b) = e@ does.
readDirectly :: String -> Expr -> Expr
readDirectly n = go
  where
    go e = case e of
      Expr _ (Apply (Expr _ (Lambda y b)) a@(Expr _ (Var m))) | m == n, y /= n -> go (substituteVar y a b)
      Expr _ (Lambda y _) | y == n -> e
      _ -> setSubExprs e (map go (getSubExprs e))

-- | Whether a value of the type is one of several constructions, at any depth.
hasCases :: [ADTDecl] -> [String] -> RType -> Bool
hasCases decls seen ty = case ty of
  TEither _ _ -> True
  ListOf _ -> True
  Tuple a b -> hasCases decls seen a || hasCases decls seen b
  TADT n | n `elem` seen -> False
         | otherwise -> or [ length (constructors d) > 1 || any (hasCases decls (n : seen) . snd) (concatMap snd (constructors d))
                           | d <- decls, dataName d == n ]
  _ -> False

-- | The binding @draw n = rhs in b@ at the place in @b@ that reads @n@.
sinkDraw :: [ADTDecl] -> TypeInfo -> String -> Expr -> Expr -> Expr
sinkDraw decls letTi n rhs = go
  where
    reads' = Set.member n . freeVarsExpr
    go b = case b of
      Expr _ (Var y) | y == n -> rhs
      Expr ti (Apply (Expr lti (Lambda y inner)) v)
        | free y, not (reads' v) -> Expr ti (Apply (Expr lti (Lambda y (go inner))) v)
        | not (reads' (Expr lti (Lambda y inner))) -> Expr ti (Apply (Expr lti (Lambda y inner)) (go v))
      Expr ti (InjF (Named c) args)
        | isObsConstructor decls c, [i] <- [ i | (i, a) <- zip [0 :: Int ..] args, reads' a ] ->
            Expr ti (InjF (Named c) [ if i == j then go a else a | (j, a) <- zip [0 ..] args ])
      _ -> bindAs letTi n rhs b
    free y = y /= n && y `Set.notMember` freeVarsExpr rhs

-- | The operand of a constructor with several that alone reads a variable, on
-- the way 'sinkDraw' takes.
operandReading :: [ADTDecl] -> String -> Expr -> Maybe Expr
operandReading decls n b = case b of
  Expr _ (Apply (Expr _ (Lambda y inner)) v)
    | y /= n, not (reads' v) -> operandReading decls n inner
    | y == n || not (reads' inner) -> operandReading decls n v
  Expr _ (InjF (Named c) args)
    | isObsConstructor decls c, [a] <- filter reads' args ->
        if length args > 1 then Just a else operandReading decls n a
  _ -> Nothing
  where reads' = Set.member n . freeVarsExpr

-- | Whether leaving an expression out leaves nothing out but its value: it is
-- built of literals, distributions, constructors, conditions and total arithmetic.
cannotRaise :: [ADTDecl] -> Expr -> Bool
cannotRaise decls e = here && all (cannotRaise decls) (getSubExprs e)
  where
    here = case e of
      Expr _ (Constant _) -> True
      Expr _ (Var n) -> n `elem` [normalName, uniformName]
      Expr _ (IfThenElse {}) -> True
      Expr _ (InjF (Named f) args) -> isObsConstructor decls f || null args
        || f `elem` ["lt", "gt", "eq", "and", "or", "not", "plus", "plusI", "mult", "multI", "neg", "negI"]
      _ -> False

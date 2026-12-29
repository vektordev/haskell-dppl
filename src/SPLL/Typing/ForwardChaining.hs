{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE InstanceSigs #-}
module SPLL.Typing.ForwardChaining
  ( FCData(..)
  , ExprInfo(..)
  , annotateProg
  , progToFCData
  , InvChain(..)
  , anyScalar
  , splitGuard
  , singularError
  , FieldDerivs(..)
  , mapDerivs
  , traverseDerivs
  , productDerivs
  , knownDerivs
  , constructorSpine
  , exposeConstructIR
  , toInvExpr
  , toInvExprMaybe
  , toInvExprMaybeWith
  , toInvExprMaybeVia
  , toInvExprMaybeKnowing
  , recoversReads
  , missesARead
  , toMergedSeededInvExpr
  , constructionIR
  , splitPrefix
  , PointInverses
  , pointInverseTable
  , lookupPointInverse
  , witnessPath
  , IfCond(..)
  , ifConditionVars
  , toSeededInvExpr
  , toSeededMonotoneInvExpr
  , Monotonicity(..)
  , Image(..)
  , fullImage
  , injFImage
  , clampToImage
  , imageGuards
  , isInvertibleLambda
  , isWitnessedLambda
  , WitnessCert(..)
  , pointWitnessCert
  , pointWitnessCertVia
  , WorldsShape(..)
  , WorldsCtx(..)
  , worldsShape
  , valueVar
  , hasRandomLeaf
  , permissiveDet
  , findEquivalentExpression
  , boundArgument
  , findExprWithCN
  , unwrapLambdas
  , untag
  , getTag
  , showClause
  , showClauseGroup
  , showClauseGroups
  ) where
import SPLL.Lang.Types
import SPLL.IntermediateRepresentation
import Data.Functor ((<&>))
import SPLL.Lang.Lang
import PredefinedFunctions
import SPLL.Typing.AlgebraicDataTypes (fieldRead)
import Data.Functor.Identity (Identity(..))
import Data.List (inits, intercalate, partition)
import Data.Containers.ListUtils (nubOrd, nubOrdOn)
import Data.Set (Set)
import qualified Data.Set as Set
import qualified Data.Map.Strict as Map
import qualified Data.Map.Lazy as LMap
import Data.Maybe
import Control.Monad (mfilter, zipWithM)
import SPLL.Typing.Typing (setChainName)
import Data.Foldable
import Data.Char (isUpper)
import Utils
import SPLL.Typing.RType
import SPLL.Typing.PType (PType(Deterministic))
import SPLL.ReservedNames (uniformName, normalName)
import Control.Applicative ((<|>))
import SPLL.IRUtil (pruneDeadLetIns)



data FCData = FCData
  { hornClauses :: [[HornClause]]
  -- | What every node is, by chain name (the first entry 'progToChainNameInfo'
  -- lists for a name). A 'Map', like the fields below: every query asks it
  -- per node, and a list lookup made each query cost the program.
  , chainNameInfo :: Map.Map ChainName ExprInfo
  -- | The determinism field's known-anchor set seeded into 'hornClauses'. Kept
  -- around so codegen (IRCompiler) can materialise the value of any non-constant
  -- anchor a forward-chaining inverse path lands on.
  , fcAnchors :: Set ChainName
  -- | For every Lambda node (keyed by its chain name): the occurrences of ITS
  -- bound variable inside its own body, shadowing-aware. Occurrence lookup must
  -- be scoped like this: a global by-name search would pick up same-named
  -- variables bound by unrelated lambdas elsewhere in the program, and anchor
  -- seeding can make those foreign occurrences solvable, yielding an inverse
  -- built from another function's material.
  , lambdaVarOccurrences :: Map.Map ChainName [ChainName]
  -- | Every alias (@draw y = x in b@: a non-function @let@ whose value is a
  -- variable, bare or behind projections of a literal pair), by the chain
  -- name of that variable read: the occurrences of @y@ in @b@. A witnessed
  -- variable read only through an alias is recovered from those, merged as
  -- its own occurrences would be ('witnessOccurrences').
  , fcAliasOccurrences :: Map.Map ChainName [ChainName]
  -- | Every occurrence of a lambda's variable, with all of that variable's.
  , fcSiblingReads :: Map.Map ChainName [ChainName]
  -- | Where the value of a node is read again ('valueReads').
  , fcValueReads :: ValueReads
  -- | Every if-then-else node, by its chain name: what the point inverse
  -- needs to split the observation over the two arms ('toInvExprMaybeWith').
  , fcIfConds :: Map.Map ChainName IfCond
  -- | Every @let@ (an application of a literal lambda), by the chain name of
  -- the application: the point inverse steps through one into its body on
  -- the way to an if-then-else ('toInvExprMaybeWith').
  , fcLetSteps :: Map.Map ChainName LetStep
  -- | The equivalence clauses of 'hornClauses', by conclusion, in clause
  -- order ('findEquivalentExpression' follows them per lookup).
  , fcEquivByConclusion :: Map.Map ChainName [HornClause]
  }

-- | An if-then-else node as the point inverse splits it: the chain names of
-- its condition and arms, every node of each, and whether the condition draws
-- fresh randomness itself ('hasRandomLeaf').
data IfCond = IfCond
  { icCond :: ChainName
  , icThen :: ChainName
  , icElse :: ChainName
  , icCondNodes :: Set ChainName
  , icThenNodes :: Set ChainName
  , icElseNodes :: Set ChainName
  , icCondRandom :: Bool
  }

-- | A @let@ (@(\\y -> b) v@) as the point inverse steps through it: the
-- chain names of its body and of its value, every node of the value, and
-- whether the value draws fresh randomness itself ('hasRandomLeaf'). The
-- application's value is its body's, so an observation of the one is an
-- observation of the other.
data LetStep = LetStep
  { lsBody :: ChainName
  , lsValue :: ChainName
  , lsValueNodes :: Set ChainName
  , lsValueRandom :: Bool
  , lsDead :: Bool   -- ^ the body does not read the variable
  }

-- Information on what type of expression a HornClause originated from
data ExprInfo = StubInfo ExprStub   -- Generic Expression without additional Info
              | InjFInfo String     -- InjF with the name of the InjF
              | LambdaInfo String ChainName  -- Lambda with the name of the bound variable and the ChainName of the body
              | IfInfo ChainName ChainName ChainName
              | ConstantInfo Value  -- Contant with the value
              | VarInfo String
              | ApplyInfo ChainName ChainName -- Chain name of the left parameter of the Apply
              | AppliedInfo         -- Does not directly correlate to an expression. Via application a value is assigned to a bound variable
              deriving (Eq, Show)

data EquivalenceType = VariableEquivalence String
                     | AppliedEquivalence
                     deriving (Eq, Show)

-- Horn clauses state: When all premises are known, we can derive the conclusion. Expression info holds information about the original expression.
-- inversion represents which direction the HornClause represents. E.g.
-- Original: a = b + c
-- Inversion 0: b, c -> a
-- Inversion 1: a, c -> b
-- Inversion 2: a, b -> c
-- Parameter HornClauses define a ChainName to be known. This could represent the sample passed to the top-level expression, or the parameter passed to an inverse expression
data HornClause = ExprHornClause {premises' :: [ChainName], conclusion :: ChainName, exprInfo :: ExprInfo, inversion :: Int}
                | EquivalenceHornClause {premises' :: [ChainName], conclusion :: ChainName, equivalenceType :: EquivalenceType, inversion :: Int}
                | ParameterHornClause {conclusion :: ChainName} deriving (Eq, Show)

-- Wraps the premises field, because ParameterHornClauses have an empty set of premises by definition
premises :: HornClause -> [ChainName]
premises ParameterHornClause {} = []
premises ExprHornClause {premises'=p} = p
premises EquivalenceHornClause {premises'=p} = p

-- | An expression the chaining reached by following equivalences to a lambda.
-- Which expressions those are is decided by the clause set, so a non-lambda
-- here means the clauses and the AST disagree.
asLambda :: String -> Expr -> (String, Expr)
asLambda _ (Expr _ (Lambda n bodyExpr)) = (n, bodyExpr)
asLambda ctx e = error (ctx ++ ": expected chain name " ++ getChainName e ++ " to be a Lambda")

getChainName :: Expr -> ChainName
getChainName = chainName . getTypeInfo


isEquivalenceHornClause :: HornClause -> Bool
isEquivalenceHornClause (EquivalenceHornClause {}) = True
isEquivalenceHornClause _ = False

isExprHornClause :: HornClause -> Bool
isExprHornClause (ExprHornClause {}) = True
isExprHornClause _ = False


-- The forward-chaining setup shared by the invertibility certificate
-- ('isInvertibleLambda') and the inverse codegen ('toInvExpr'), so the two can
-- never disagree about which lambdas invert. For the lambda resolved from a
-- chain name it returns: the bound variable's name, the chain names of every
-- occurrence of that variable inside the body (the points we try to solve for),
-- and the ParameterHornClause declaring the observed body known. 'Nothing' when
-- the chain name does not resolve to a lambda.
inversionSetup :: FCData -> ChainName -> Maybe (String, [ChainName], HornClause)
inversionSetup fcData lambdaCN = do
  (resolvedCN, info, tag) <- findEquivalentExpression fcData lambdaCN
  inversionSetupAt fcData resolvedCN info tag

-- | 'inversionSetup' for a resolved lambda, its body read under a given
-- invocation tag.
inversionSetupAt :: FCData -> ChainName -> ExprInfo -> String -> Maybe (String, [ChainName], HornClause)
inversionSetupAt fcData resolvedCN info tag =
  case info of
    -- If the lambda is applied multiple times, @tag@ uniquely identifies our
    -- application; it suffixes both the occurrences and the observed body.
    LambdaInfo toInvVarName lambdaBodyCN ->
      case fromMaybe [] (Map.lookup resolvedCN (lambdaVarOccurrences fcData)) of
        -- A dead binding (no occurrence of the bound variable) has nothing to
        -- invert through: not an invertible/witnessable lambda.
        []   -> Nothing
        occs ->
          let toInvCNs = map (++ tag) (witnessOccurrences fcData occs)
              -- If the function being inverted is itself a function, strip the
              -- additional lambdas; those are re-added by the caller around the
              -- whole inference function (the inverse is only a part of it).
              (unwrappedChainName, _) = unwrapLambdas fcData lambdaBodyCN
              paramClause = ParameterHornClause (unwrappedChainName ++ tag)
          in Just (toInvVarName, toInvCNs, paramClause)
    _ -> Nothing

-- | Invertibility certificate (modality stage 2): is the variable bound by the
-- lambda at this chain name algebraically recoverable from the known anchors and
-- the observed body? The IR realisation that shares the very same 'FCData' is
-- 'toInvExpr', so the certificate and the codegen can never disagree.
-- (Finiteness/preimage of the recovered value is the orthogonal DiscreteValues
-- axis — Fin in the design — not a FC concern.)
--
-- NOTE: the modality engine does not consult this verdict today — the shipped
-- engine's marginalize+Fin lattice reproduces it on the current corpus, so the
-- only consumers are the tests (investigation
-- fc-recovers-capability-marginalize-floors scoped that finding to the corpus).
-- The engine-facing variant that the witnessed-inference feature wires in is
-- 'isWitnessedLambda' (design modality-witnessed-inference, milestone 2).
isInvertibleLambda :: FCData -> [ADTDecl] -> ChainName -> Bool
isInvertibleLambda fcData adtsDecls lambdaCN = case inversionSetup fcData lambdaCN of
  Just (_, toInvCNs, paramClause) ->
    any (isJust . toValueExpr (hornClauses fcData) [paramClause] adtsDecls) toInvCNs
  Nothing -> False

-- | Witnessed-binding query (design modality-witnessed-inference, milestone 1):
-- is the variable bound by the lambda at @lambdaCN@ algebraically recoverable
-- when @obsCN@ — not the lambda's own body — is the observed value?
--
-- This differs from 'isInvertibleLambda' only in the seed of the chaining: the
-- certificate observes the binding's own body, which for a let nested under a
-- non-invertible context over-claims (the body is not actually observed there).
-- Seeding at the declaration's observed result instead makes the verdict honest
-- for the let-chains-feeding-output shape: the observation reaches the let body
-- through Apply/variable equivalences exactly when the surrounding context
-- preserves it. Pass the declaration root's chain name as @obsCN@; wrapping
-- lambdas (a function declaration's parameters) are stripped, mirroring
-- 'inversionSetup', because the observation is the applied function's result.
--
-- The verdict is per-binding: a True here says only that THIS bound variable is
-- recoverable from the observation. Whether the residual fresh latents of the
-- body are also single-witnessable is the modality engine's marginalize floor's
-- concern (milestone 2), not this query's.
--
-- Partially applied up to @obsCN@, it solves the clause set seeded at the
-- observation once and shares it across every lambda it is then asked about:
-- the modality engine asks once per application, and a solve per ask was
-- quadratic in the program (task noisy-operator-fold-compile-time-wall).
isWitnessedLambda :: FCData -> [ADTDecl] -> ChainName -> ChainName -> Bool
isWitnessedLambda fcData adtsDecls obsCN = \lambdaCN -> case inversionSetup fcData lambdaCN of
  Just (_, toInvCNs, paramClause) ->
    any reached toInvCNs
       -- Through an if-then-else, which has no clauses to chain through: the
       -- observation reaches the lambda's body, and the body recovers the
       -- variable arm by arm ('toInvExprMaybeWith'). The shared reach test
       -- goes first: the inverse is seeded per application, so it is the
       -- expensive conjunct.
       || (splitsAt (untag (conclusion paramClause))
           && reached (conclusion paramClause) && isJust (toInvExprMaybe fcData adtsDecls lambdaCN))
  Nothing -> False
  where
    -- An if-then-else, possibly under @let@s ('toInvExprMaybeWith').
    splitsAt cn = Map.member cn (fcIfConds fcData)
               || maybe False (splitsAt . lsBody) (Map.lookup cn (fcLetSteps fcData))
    (unwrappedObsCN, _) = unwrapLambdas fcData obsCN
    obsClause = ParameterHornClause unwrappedObsCN
    reached = isJust . toValueExpr (hornClauses fcData) [obsClause] adtsDecls

-- ===== Engine applicability (law-carrying-modality M5) =====
--
-- Two of the probabilistic application's engines decide on forward chaining
-- alone, so their applicability is answered here, as a certificate the
-- modality engine's let rule and IRCompiler's dispatch both read
-- (task engine-applicability-as-data).

-- | The point-inversion engine's certificate for a binding: the inverse the
-- codegen applies, seeded at the lambda's body ('toInvExprMaybe'), and the
-- witness verdict seeded at the declaration's observed root
-- ('isWitnessedLambda'), which the modality engine's let rule reads. Two
-- seeds, deliberately (design law-carrying-modality §C): the IR applies the
-- inverse to the sample reaching the binding, while the verdict says whether
-- the observation reaches the binding at all.
data WitnessCert = WitnessCert
  { wcChain  :: InvChain
  , wcAtRoot :: Bool
  }

-- | The point-inversion certificate of the binding of the lambda that head
-- @headCN@ resolves to, in the declaration observed at @obsCN@: 'Nothing'
-- when no occurrence of the bound variable is point-invertible from the
-- lambda's body. A chain name forward chaining never saw (a node a later pass
-- synthesized) has no certificate. The predicate says which @let@ values on
-- the way to an if-then-else are known points ('toInvExprMaybeWith'), by
-- their law.
pointWitnessCert :: (ChainName -> Bool) -> FCData -> [ADTDecl] -> ChainName -> ChainName -> Maybe WitnessCert
pointWitnessCert = pointWitnessCertVia Nothing

-- | 'pointWitnessCert', reading the point inverse from a table where one is
-- given ('toInvExprMaybeVia').
pointWitnessCertVia :: Maybe PointInverses -> (ChainName -> Bool) -> FCData -> [ADTDecl] -> ChainName -> ChainName -> Maybe WitnessCert
pointWitnessCertVia tbl valueKnown fcData adtsDecls obsCN headCN
  | isNothing (Map.lookup headCN (chainNameInfo fcData)) = Nothing
  | otherwise = do
      chain <- toInvExprMaybeVia tbl (const True) valueKnown fcData adtsDecls headCN
      Just (WitnessCert chain (isWitnessedLambda fcData adtsDecls obsCN headCN))

-- | The set-witness engine's certificate (design set-valued-witnesses): how
-- the observation is inverted onto the bound variable, one node per
-- structural case of IRCompiler's @invertToWorlds@. The walk is that
-- function's shape walk, factored out of its IR construction.
data WorldsShape
  = WSFree
    -- ^ A subtree the bound variable does not reach: a membership test, or an
    -- independent factor.
  | WSTransport
    -- ^ A point or monotone interval transport, by forward chaining seeded at
    -- this node, down to the variable's one occurrence below it.
  | WSEquality WorldsShape
    -- ^ An @==@ against a deterministic operand, inverted at the point.
  | WSSplit WorldsShape WorldsShape WorldsShape
    -- ^ An @if@: its condition (free when it does not read the variable) and
    -- its two arms.
  | WSCompare WorldsShape
    -- ^ A comparison against a deterministic bound: an interval on its side.
  | WSConnective [WorldsShape]
    -- ^ @not@, @and@, @or@ over Boolean parts.
  | WSTuple WorldsShape WorldsShape
    -- ^ A tuple observed at a point, per field.
  | WSThrough WorldsShape (Maybe WorldsShape)
    -- ^ A binding the variable reaches only through its value (a nested
    -- @let@, a call, or the one operand of an InjF step that reads it): the
    -- body inverted onto the inner parameter, then, where the body
    -- constrains it, the value inverted onto the variable.
  | WSOpaqueCall
    -- ^ A call of a function parameter, whose callee only the compile in
    -- scope knows; admitted here, decided there.
  deriving (Eq, Show)

-- | What the set-witness walk reads besides forward chaining: the program's
-- declarations (a call of a top-level function is entered) and whether an
-- x-free subtree is deterministic given scope.
data WorldsCtx = WorldsCtx
  { wcFC    :: FCData
  , wcADTs  :: [ADTDecl]
  , wcDecls :: [FnDecl]
  , wcDet   :: Expr -> Bool
  }

data WTarget = WTPoint | WTInterval
  deriving Eq

-- | The set-witness certificate of a binding whose variable occurs at @occs@
-- in @body@, or 'Nothing' when some node between an occurrence and the
-- observation is none of the shapes the engine inverts: a comparison against
-- a deterministic bound, an @if@ split, a Boolean connective, a tuple, an
-- @==@, a step forward chaining transports, a binding the variable reaches
-- through its value, or a subtree the variable does not reach. Either
-- target the engine builds (a point, or an interval for a cumulative query)
-- will do.
--
-- This is the engine's necessary condition, not its whole contract: the IR
-- construction can still decline (a transported sentinel it cannot measure,
-- an x-free factor reading a random local, a function-valued body), which
-- stays a refusal. Where the walk asks whether a part is deterministic it
-- asks 'wcDet', which a caller makes permissive enough to admit every part
-- the compiler might find deterministic once enclosing variables are
-- recovered.
worldsShape :: WorldsCtx -> [ChainName] -> Expr -> Maybe WorldsShape
worldsShape wc occs bodyE = walk occs bodyE WTPoint <|> walk occs bodyE WTInterval
  where
    fc = wcFC wc
    det = wcDet wc
    walk os e tgt
      | not (hasOcc os e) = Just WSFree
      | Expr _ (InjF (Named "eq") [l, r]) <- e, tgt == WTPoint
      , Just side <- eqSide os l r, not (isBareOcc os side) = WSEquality <$> walk os side WTPoint
      | Just t <- transport os e tgt = Just t
      | otherwise = structural os e tgt
    hasOcc os e = any (`elem` os) (subtreeCNs e)
    isBareOcc os (Expr ti (Var _)) = chainName ti `elem` os
    isBareOcc _ _ = False
    eqSide os l r
      | hasOcc os l && not (hasOcc os r) && det r = Just l
      | hasOcc os r && not (hasOcc os l) && det l = Just r
      | otherwise = Nothing
    transport os e tgt = case filter (`elem` subtreeCNs e) os of
      [occ] -> case tgt of
        WTPoint    -> WSTransport <$ toSeededInvExpr fc (wcADTs wc) (getChainName e) occ
        WTInterval -> WSTransport <$ toSeededMonotoneInvExpr fc (wcADTs wc) (getChainName e) occ
      _ -> Nothing
    structural os e tgt = case e of
      Expr _ (IfThenElse c t f)
        | not (hasOcc os c) && det c -> WSSplit WSFree <$> walk os t tgt <*> walk os f tgt
        | otherwise -> WSSplit <$> walk os c WTPoint <*> walk os t tgt <*> walk os f tgt
      Expr _ (InjF (Named op) [a, b])
        | op `elem` ["lt", "gt"] -> case () of
            _ | hasOcc os a && not (hasOcc os b) && det b -> WSCompare <$> walk os a WTInterval
              | hasOcc os b && not (hasOcc os a) && det a -> WSCompare <$> walk os b WTInterval
              | otherwise -> Nothing
        | op `elem` ["and", "or"] -> (\x y -> WSConnective [x, y]) <$> walk os a WTPoint <*> walk os b WTPoint
        | op == "TCons", tgt == WTPoint -> WSTuple <$> walk os a WTPoint <*> walk os b WTPoint
      Expr _ (InjF (Named "not") [a]) -> WSConnective . (: []) <$> walk os a WTPoint
      -- An inner binding read once, not under a function value, is its value
      -- at that read ('readOnceInPlace', the in-place engine's predicate), and
      -- so is an alias of a local at every read ('entersInPlace'), so the
      -- body can be walked with the value in place ('enterInPlace'). That
      -- is the walk where the body reads x too, or reads an x-free value it
      -- compares x against; where x is in the value alone, it is the
      -- fallback when the two-stage walk through the binding fails, as for a
      -- body that projects the bound pair (@draw v = (x, 0.0) in fst v@).
      Expr _ (Apply (Expr lamTI (Lambda y b)) v)
        | hasOcc os v && not (hasOcc os b) ->
            through os (fromMaybe [] (Map.lookup (chainName lamTI) (lambdaVarOccurrences fc))) b v tgt
              <|> inPlace
        | otherwise -> inPlace
        where inPlace = if entersInPlace (valueVar wc) y v b then walk os (enterInPlace (valueVar wc) e) tgt else Nothing
      Expr _ (Apply _ _) -> call os e tgt
      -- A projection of a literal pair is that field, also where an inner
      -- binding read in place holds the pair ('enterInPlace').
      Expr _ (InjF (Named "fst") [p])
        | Expr _ (InjF (Named "TCons") [a, _]) <- enterInPlace (valueVar wc) p -> walk os a tgt
      Expr _ (InjF (Named "snd") [p])
        | Expr _ (InjF (Named "TCons") [_, b]) <- enterInPlace (valueVar wc) p -> walk os b tgt
      -- One invertible step over the one operand the variable reaches, which
      -- does not transport as a whole: the step transported onto the
      -- operand, then the operand walked at the same kind of target.
      Expr _ (InjF (Named op) args)
        | op `notElem` ["eq", "lt", "gt", "not", "and", "or", "TCons"]
        , not (isFieldConstructor (wcADTs wc) op)
        , [a] <- filter (hasOcc os) args
        , all (\o -> hasOcc os o || det o) args
        , Just _ <- transport [getChainName a] e tgt
        -> WSThrough WSTransport . Just <$> walk os a tgt
      _ -> Nothing
    -- The body onto the inner parameter (@osY@), then the value @v@ onto the
    -- variable, which the body consults only where it constrains the
    -- parameter at all. Where the body leaves an interval on the parameter
    -- (it was walked at an interval target, or it compares the parameter
    -- somewhere: a comparison's worlds are intervals, and meeting a point
    -- keeps an interval side for a wildcard sample, 'pointInInterval'), the
    -- engine transports that interval through @v@
    -- ('SPLL.IRCompiler.Worlds.invertOntoValue'), so @v@ has to walk at an
    -- interval target; a value with only a point inverse
    -- (@fromRightPartial m@ under @if w < 1.0@) is declined there (task
    -- admitted-binding-refused-by-engine-construction).
    through os osY b v tgt = do
      wy <- walk osY b tgt
      case wy of
        WSFree -> Just (WSThrough WSFree Nothing)
        _ | isBareOcc os v -> Just (WSThrough wy Nothing)
          | tgt == WTInterval || leavesInterval wy -> WSThrough wy . Just <$> walk os v WTInterval
          | otherwise -> WSThrough wy . Just <$> (walk os v WTPoint <|> walk os v WTInterval)
    leavesInterval s = case s of
      WSCompare _       -> True
      WSFree            -> False
      WSTransport       -> False
      WSOpaqueCall      -> False
      WSEquality a      -> leavesInterval a
      WSSplit c t f     -> any leavesInterval [c, t, f]
      WSConnective ps   -> any leavesInterval ps
      WSTuple a b       -> leavesInterval a || leavesInterval b
      WSThrough a mb    -> leavesInterval a || maybe False leavesInterval mb
    -- A call: a saturated call of a non-recursive top-level function entered
    -- at the one parameter the variable reaches; a function parameter's call,
    -- whose callee is known only in scope; or a callee forward chaining
    -- resolves to a lambda the variable is not in.
    call os e tgt
      | (Expr _ (Var f), args@(_:_)) <- spine e
      , Just decl <- lookup f (wcDecls wc) = do
          let lams = lambdaSpine decl
          guard' (length lams == length args && not (recursive f))
          k <- case [ i | (i, a) <- zip [0 :: Int ..] args, hasOcc os a ] of
                 [i] -> Just i
                 _   -> Nothing
          guard' (and [ det a | (i, a) <- zip [0 ..] args, i /= k ])
          let (lamK, pK) = lams !! k
          guard' (pK `notElem` map snd (drop (k + 1) lams))
          through os (fromMaybe [] (Map.lookup lamK (lambdaVarOccurrences fc))) (finalBody decl) (args !! k) tgt
      | Expr _ (Apply (Expr _ (Var g)) _) <- e, isNothing (lookup g (wcDecls wc)) = Just WSOpaqueCall
      | Expr _ (Apply l v) <- e
      , isJust (Map.lookup (getChainName l) (chainNameInfo fc))
      , not (hasOcc os l)
      , Just (lamCN, LambdaInfo _ bodyCN, _) <- findEquivalentExpression fc (getChainName l)
      , Just b <- findInDecls (untag bodyCN)
      = through os (fromMaybe [] (Map.lookup lamCN (lambdaVarOccurrences fc))) b v tgt
      | otherwise = Nothing
    guard' True = Just ()
    guard' False = Nothing
    spine = go []
      where go args (Expr _ (Apply l v)) = go (v : args) l
            go args e = (e, args)
    lambdaSpine (Expr ti (Lambda p b)) = (chainName ti, p) : lambdaSpine b
    lambdaSpine _ = []
    finalBody (Expr _ (Lambda _ b)) = finalBody b
    finalBody e = e
    findInDecls cn = listToMaybe (mapMaybe (findExprWithCN' cn . snd) (wcDecls wc))
    -- Does top-level @f@ reach itself through the declarations its body names?
    recursive f = go Set.empty (callees f)
      where
        go _ [] = False
        go seen (g : gs)
          | g == f = True
          | g `Set.member` seen = go seen gs
          | otherwise = go (Set.insert g seen) (callees g ++ gs)
        callees g = maybe [] (filter (`elem` map fst (wcDecls wc)) . Set.toList . freeVarsExpr) (lookup g (wcDecls wc))

-- | Does a variable name a value, one the set-witness walk may substitute at
-- every read ('SPLL.Lang.Lang.entersInPlace'): not a declaration (whose
-- every read is a call, a fresh draw for a nullary one) and not a primitive
-- distribution.
valueVar :: WorldsCtx -> String -> Bool
valueVar wc v = isNothing (lookup v (wcDecls wc)) && v /= normalName && v /= uniformName

-- | The chain names of every node of an expression.
subtreeCNs :: Expr -> [ChainName]
subtreeCNs e = getChainName e : concatMap subtreeCNs (getSubExprs e)

-- | The permissive determinism test of the set-witness walk: deterministic as
-- annotated, or drawing no fresh randomness itself ('hasRandomLeaf').
permissiveDet :: Expr -> Bool
permissiveDet e = pType (getTypeInfo e) == Deterministic || not (hasRandomLeaf e)

-- | One inversion chain, as codegen consumes it. The three IR expressions past
-- 'invValue' are all tests or corrections *about* that value, and every one of
-- them is only meaningful together with it, which is why they travel as a
-- record rather than as separate builders that could drift apart: they are all
-- derived from the same clause path.
data InvChain = InvChain
  { invValue :: IRExpr
    -- ^ The recovered value of the witnessed variable, free in the seed.
  , invCoV :: IRExpr
    -- ^ The derivative of that inverse, for the change of variables: the
    -- product of 'invDerivs'.
  , invDerivs :: FieldDerivs
    -- ^ The same, field by field of the value.
  , invGuard :: IRExpr
    -- ^ Read through 'splitGuard': it answers the error 'singularError' where a
    -- zero factor leaves the value undetermined.
    -- ^ See 'guardChain': False exactly when a step is out of its domain, in
    -- which case 'invValue' must not be evaluated at all.
  , invReadsAny :: IRExpr
    -- ^ See 'readsAnyChain': True exactly when a step would read a marginal
    -- wildcard, in which case 'invValue' must not be evaluated at all either.
  , invCumValue :: IRExpr
    -- ^ The bound a CUMULATIVE query transports to the witnessed variable, or
    -- an 'IRError' saying why there is none ('solveReads'):
    -- 'invValue' with every exact integer-quotient step rounded in the
    -- direction its bound points ('cumulativeStep'). Identical to 'invValue'
    -- on a chain with no such step.
  , invCumGuard :: IRExpr
    -- ^ 'invGuard' for 'invCumValue': a rounded step is applicable at every
    -- non-zero divisor, not only an exact one.
  , invFree :: IRExpr
    -- ^ See 'freeChain': True exactly when the chain stops at a product
    -- observed as zero whose other factor is zero, so that the observation it
    -- starts from holds for every value of the variable. Tested after
    -- 'invReadsAny' and before 'invGuard'.
  , invCumFree :: IRExpr
    -- ^ 'invFree' for a cumulative query: True only where the bound holds.
  , invDomain :: IRExpr
    -- ^ 'invGuard' without the steps that say nothing about a bound on this
    -- variable ('toValueSteps'): the cumulative guard of a chain whose
    -- cumulative form is its point form ('pointChain').
  }

-- | A chain whose cumulative form is its point form -- a merge of several
-- occurrences (see 'mergeExpr'), which keeps the point inverse it always had.
pointChain :: IRExpr -> IRExpr -> FieldDerivs -> IRExpr -> IRExpr -> IRExpr -> InvChain
pointChain v cov ds g ra domain = InvChain v cov ds g ra v domain (IRConst (VBool False)) (IRConst (VBool False)) domain

-- | The derivative of a point inverse, field by field of the value it
-- recovers. Each field is one coordinate, computed along a spine of its own,
-- so its density scales, and its bound turns around, by its own derivative
-- and not by a sibling's (task
-- cdf-of-negatively-scaled-field-complements-the-sibling).
data FieldDerivs
  = Unrecovered
    -- ^ A hole of the value: no coordinate.
  | DerivOf IRExpr
    -- ^ One coordinate, or several whose derivatives are not told apart.
  | DerivFields String [FieldDerivs]
    -- ^ A construction, by its tag or constructor name, as in 'Knowledge'.
  deriving (Eq)

mapDerivs :: (IRExpr -> IRExpr) -> FieldDerivs -> FieldDerivs
mapDerivs f = runIdentity . traverseDerivs (Identity . f)

traverseDerivs :: Applicative f => (IRExpr -> f IRExpr) -> FieldDerivs -> f FieldDerivs
traverseDerivs f ds = case ds of
  Unrecovered -> pure Unrecovered
  DerivOf d -> DerivOf <$> f d
  DerivFields c fs -> DerivFields c <$> traverse (traverseDerivs f) fs

-- | The derivatives of the recovered fields.
knownDerivs :: FieldDerivs -> [IRExpr]
knownDerivs ds = case ds of
  Unrecovered -> []
  DerivOf d -> [d]
  DerivFields _ fs -> concatMap knownDerivs fs

productDerivs :: FieldDerivs -> IRExpr
productDerivs ds = case knownDerivs ds of
  [] -> IRConst (VFloat 1.0)
  es -> foldr1 (IROp OpMult) es

-- | One field's derivatives, of a value whose own are given.
derivsAt :: String -> Int -> FieldDerivs -> FieldDerivs
derivsAt c i ds = case ds of
  DerivFields c' fs | c == c', (f : _) <- drop i fs -> f
  DerivFields _ _ -> DerivOf (productDerivs ds)
  _ -> ds

-- | The derivatives of a value put together from two that know disjoint
-- fields of it.
joinDerivs :: FieldDerivs -> FieldDerivs -> FieldDerivs
joinDerivs a b = case (a, b) of
  (Unrecovered, _) -> b
  (_, Unrecovered) -> a
  (DerivFields c fs, DerivFields c' gs) | c == c', length fs == length gs -> DerivFields c (zipWith joinDerivs fs gs)
  _ -> DerivOf (IROp OpMult (productDerivs a) (productDerivs b))

-- | The derivatives of a value one of two chains recovers, picked field by field.
derivsByArm :: (IRExpr -> IRExpr -> IRExpr) -> FieldDerivs -> FieldDerivs -> FieldDerivs
derivsByArm pick a b = case (a, b) of
  (Unrecovered, Unrecovered) -> Unrecovered
  (DerivFields c fs, DerivFields c' gs) | c == c', length fs == length gs -> DerivFields c (zipWith (derivsByArm pick) fs gs)
  _ -> DerivOf (pick (productDerivs a) (productDerivs b))

-- | A step along a chain's spine, for its derivatives.
data DerivStep
  = IntoField String Int
    -- ^ To this field of a construction.
  | OutOfField String Int Int
    -- ^ To a construction of this many fields, holes but for one.
  | Scaling
    -- ^ Arithmetic.

-- | The derivatives after a chain, from those before it: its arithmetic, of
-- this total derivative, acts on the one coordinate its steps lead to.
derivsAlong :: IRExpr -> [DerivStep] -> FieldDerivs -> FieldDerivs
derivsAlong total = go False
  where
    go _ [] ds = ds
    go scaled (st : rest) ds = case st of
      IntoField c i -> go scaled rest (derivsAt c i ds)
      OutOfField c n i -> go scaled rest (DerivFields c [ if j == i then ds else Unrecovered | j <- [0 .. n - 1] ])
      Scaling | scaled -> go scaled rest ds
              | otherwise -> go True rest (DerivOf (case knownDerivs ds of
                  [IRConst (VFloat 1.0)] -> total
                  _ -> IROp OpMult (productDerivs ds) total))

derivStep :: [ADTDecl] -> HornClause -> Maybe DerivStep
derivStep adtsDecls c = case c of
  ExprHornClause _ _ (InjFInfo name) inv
    | inv > 0, isObsConstructor adtsDecls name, Just (con, _) <- built name -> Just (IntoField con (inv - 1))
    | Just (_, con, i, holes) <- projectionField adtsDecls name ->
        Just (if inv > 0 then OutOfField con (length holes) i else IntoField con i)
    | otherwise -> Just Scaling
  _ -> Nothing
  where
    built name = case knowledgeOf adtsDecls [] (body fwd) of
      KnowsFields _ con fs -> Just (con, length fs)
      _ -> Nothing
      where FPair fwd _ = lookupFPair adtsDecls name

-- Takes the chainName of a function (May be a lambda, a variable, an Apply ...) and returns the inverse function of that lambda together with the derivative of the inverse
toInvExpr :: FCData -> [ADTDecl] -> ChainName -> InvChain
toInvExpr fcData adtsDecls lambdaCN = merged
  where
    (toInvVarName, toInvCNs, paramClause) = case inversionSetup fcData lambdaCN of
      Just x  -> x
      Nothing -> error $ "toInvExpr: chain name does not resolve to an invertible lambda: " ++ lambdaCN
    -- Create the expression that calculates each occurrence; merge those that
    -- carry complementary information.
    valueExprs = informative (occurrenceValueExprs fcData [paramClause] adtsDecls toInvCNs)
    merged = mergeExpr toInvVarName lambdaCN toInvCNs valueExprs

-- | 'toInvExpr' with a recoverable outcome: Nothing when no occurrence of the
-- bound variable yields an inversion path (where 'toInvExpr' dies in
-- 'mergeExpr'). The set-valued witness fallback in IRCompiler dispatches on
-- this instead of the hard error.
toInvExprMaybe :: FCData -> [ADTDecl] -> ChainName -> Maybe InvChain
toInvExprMaybe = toInvExprMaybeWith (const True) (const True)

-- | 'toInvExprMaybe' with further nodes taken as known: each of @known@
-- (chain names, invocation-tagged as the clauses are) seeds forward chaining
-- as an anchor does, so a step reading one of them is invertible through.
-- For a function value whose body reads a local it does not bind -- a
-- lambda closing over a parameter or an enumerated draw, a partial
-- application's bound argument -- whose value the caller knows where the
-- inverse is applied, and binds there (task
-- map-closure-over-local-random-list-refused). The caller vouches that
-- every seed is a point at that site.
--
-- The body is read under the invocation tag given, which need not be the one
-- the function value resolves under: a partial application (@add c@) relates
-- its argument to a tagged copy of the parameter's occurrence, but the body
-- it closes over has its clauses only untagged. The caller materializes each
-- seed under the resolved tag either way.
toInvExprMaybeKnowing :: String -> [ChainName] -> FCData -> [ADTDecl] -> ChainName -> Maybe InvChain
toInvExprMaybeKnowing tag known fcData adtsDecls lambdaCN = do
  (resolvedCN, info, _) <- findEquivalentExpression fcData lambdaCN
  (toInvVarName, toInvCNs, paramClause) <- inversionSetupAt fcData resolvedCN info tag
  let seeds = ParameterHornClause (conclusion paramClause) : map ParameterHornClause known
  case informative (occurrenceValueExprs fcData seeds adtsDecls toInvCNs) of
    [] -> Nothing
    ves -> mfilter (not . hasAnyExceptExpr . invValue) (Just (mergeExpr toInvVarName lambdaCN toInvCNs ves))

-- | 'toInvExprMaybe', which also inverts through an if-then-else whose
-- condition is known at the binding (task
-- witness-through-deterministic-if-over-list-arms). Forward chaining has no
-- clauses for an @if@, so a variable whose every occurrence sits in its arms
-- had no point inverse. With the condition @c@ free of the bound variable and
-- known where the binding is compiled, the observation is the then-arm's
-- value when @c@ holds and the else-arm's otherwise, so each arm is inverted
-- on its own, seeded at the arm, and the two chains are selected by @c@
-- field by field. Nested ifs split recursively; an arm that recovers nothing
-- (the variable is dead there) leaves the whole split without an inverse.
--
-- The condition enters the chain as the free variable 'ifConditionVars'
-- names, which the caller binds to the condition's value in its scope. The
-- first predicate says which conditions (by untagged chain name) the caller
-- can compile as known; the syntactic floor -- no occurrence of the bound
-- variable, no fresh randomness -- is checked here. The second says the same
-- of the value of a @let@ the split is reached through: the binding is
-- stepped into only where its value is known, which is where a condition
-- reading its variable is.
--
-- A chain through an '==' or a constructor test recovers, on the False
-- polarity, the set "any value but this one" ('VAnyExcept'), not a point,
-- and every caller measures this witness as a point: the interpreter died on
-- a type error or answered the sentinel as a point (@h == 0@ at False answered
-- 0), and no text backend can render it. Such a chain is no point inverse;
-- the set-witness engine turns that polarity into an exclusion set and
-- answers both (task point-inversion-vanyexcept-witness-crashes).
toInvExprMaybeWith :: (ChainName -> Bool) -> (ChainName -> Bool) -> FCData -> [ADTDecl] -> ChainName -> Maybe InvChain
toInvExprMaybeWith = toInvExprMaybeVia Nothing

-- | The point inverse of the variable a lambda binds, where it reads neither
-- predicate of 'toInvExprMaybeWith': the lambda has no inversion setup, or
-- an occurrence of its variable is recovered from the body directly, with
-- no split through an @if@ or step through a @let@. 'Nothing' where the
-- answer depends on the predicates.
directPointInverse :: FCData -> [ADTDecl] -> ChainName -> Maybe (Maybe InvChain)
directPointInverse fcData adtsDecls lambdaCN = case inversionSetup fcData lambdaCN of
  Nothing -> Just Nothing
  Just (toInvVarName, toInvCNs, paramClause) ->
    case informative (occurrenceValueExprs fcData [ParameterHornClause (conclusion paramClause)] adtsDecls toInvCNs) of
      [] -> Nothing
      ves -> Just (mfilter (not . hasAnyExceptExpr . invValue) (Just (mergeExpr toInvVarName lambdaCN toInvCNs ves)))

-- | 'directPointInverse' of every node of a program, lazy in its values, so
-- each lambda's inverse is solved at most once however often the modality
-- engine asks about its binding: it asks at every inference of the body
-- around it, and the codegen re-inferences ('ModalityInfer.reinferGiven')
-- re-infer those bodies once per node they are asked about (task
-- draw-chain-compile-time-polynomial-in-chain-length).
newtype PointInverses = PointInverses (LMap.Map ChainName (Maybe (Maybe InvChain)))

pointInverseTable :: FCData -> [ADTDecl] -> PointInverses
pointInverseTable fcData adtsDecls =
  PointInverses (LMap.mapWithKey (\cn _ -> directPointInverse fcData adtsDecls cn) (chainNameInfo fcData))

-- | A table's entry, solved afresh for a chain name the table lacks.
lookupPointInverse :: PointInverses -> FCData -> [ADTDecl] -> ChainName -> Maybe (Maybe InvChain)
lookupPointInverse (PointInverses tbl) fcData adtsDecls cn =
  fromMaybe (directPointInverse fcData adtsDecls cn) (LMap.lookup cn tbl)

-- | 'toInvExprMaybeWith', reading its predicate-free answer from a table
-- built over the same forward-chaining data and ADTs where one is given.
toInvExprMaybeVia :: Maybe PointInverses -> (ChainName -> Bool) -> (ChainName -> Bool) -> FCData -> [ADTDecl] -> ChainName -> Maybe InvChain
toInvExprMaybeVia tbl condKnown valueKnown fcData adtsDecls lambdaCN =
  case maybe directPointInverse lookupPointInverse tbl fcData adtsDecls lambdaCN of
    Just answer -> answer
    Nothing -> splitting
  where
    splitting = mfilter (not . hasAnyExceptExpr . invValue) $ do
      (toInvVarName, toInvCNs, paramClause) <- inversionSetup fcData lambdaCN
      let seeded occs seed =
            case informative (occurrenceValueExprs fcData [ParameterHornClause seed] adtsDecls occs) of
              []  -> throughIf occs seed
              ves -> Just (mergeExpr toInvVarName lambdaCN occs ves)
          throughIf occs seed = splitIf occs seed <|> throughLet occs seed
          -- A @let@ whose value reads none of the occurrences: its body is
          -- observed as the application is, so the occurrences are recovered
          -- from the body. The binding's value must be known here, as an @if@'s
          -- condition must (a condition reading the let-bound variable is known
          -- exactly when the value is): a @draw c = 0.2 < 0.5@ ahead of
          -- @if c then .. else ..@ splits as the inline condition does (task
          -- if-split-ignores-draw-bound-point-condition).
          throughLet occs seed = do
            ls <- Map.lookup (untag seed) (fcLetSteps fcData)
            let tag = getTag seed
            if lsValueRandom ls || any ((`Set.member` lsValueNodes ls) . untag) occs || not (valueKnown (lsValue ls))
              then Nothing
              else do
                c <- seeded occs (lsBody ls ++ tag)
                let at field = IRLetIn (lsBody ls ++ tag) (IRVar seed) (field c)
                Just InvChain { invValue = at invValue, invCoV = at invCoV, invGuard = at invGuard
                              , invDerivs = mapDerivs (IRLetIn (lsBody ls ++ tag) (IRVar seed)) (invDerivs c)
                              , invReadsAny = at invReadsAny, invCumValue = at invCumValue
                              , invCumGuard = at invCumGuard, invFree = at invFree, invCumFree = at invCumFree
                              , invDomain = at invDomain }
          splitIf occs seed = do
            ic <- Map.lookup (untag seed) (fcIfConds fcData)
            let tag = getTag seed
                inside nodes = filter ((`Set.member` nodes) . untag) occs
            if icCondRandom ic || not (condKnown (icCond ic)) || not (null (inside (icCondNodes ic)))
              then Nothing
              else do
                ct <- seeded (inside (icThenNodes ic)) (icThen ic ++ tag)
                cf <- seeded (inside (icElseNodes ic)) (icElse ic ++ tag)
                let inThen = IRLetIn (icThen ic ++ tag) (IRVar seed)
                    inElse = IRLetIn (icElse ic ++ tag) (IRVar seed)
                    sel field = IRIf (IRVar (icCond ic ++ tag))
                                     (inThen (field ct))
                                     (inElse (field cf))
                Just InvChain { invValue = sel invValue, invCoV = sel invCoV, invGuard = sel invGuard
                              , invDerivs = derivsByArm (\a b -> IRIf (IRVar (icCond ic ++ tag)) (inThen a) (inElse b)) (invDerivs ct) (invDerivs cf)
                              , invReadsAny = sel invReadsAny, invCumValue = sel invCumValue
                              , invCumGuard = sel invCumGuard, invFree = sel invFree, invCumFree = sel invCumFree
                              , invDomain = sel invDomain }
      seeded toInvCNs (conclusion paramClause)

-- | The chain names the point inverse of the variable bound by the lambda at
-- @lambdaCN@ ('toInvExprMaybe') computes its value from: the needed steps of
-- the path to its first occurrence that has one. 'mergeExpr' keeps the first
-- path's value and Jacobian whenever the paths carry the same information
-- (always, for a scalar; a tuple- or constructor-valued occurrence holding a
-- wildcard is where it combines paths, and this ignores that), so the observed slot among these names is the one
-- whose coordinate a recovered density is measured in. An occurrence that is
-- only reachable through another one (@x * x@ next to a plain @x@) has that
-- other occurrence's slot on its path. Diagnostic only: read by the
-- chart-dependent-density warning ("SPLL.CompileWarnings"). Nothing when no
-- occurrence inverts; it does not follow 'toInvExprMaybeWith''s split through
-- an @if@.
witnessPath :: FCData -> ChainName -> Maybe [ChainName]
witnessPath fcData lambdaCN = do
  (_, occs, paramClause) <- inversionSetup fcData lambdaCN
  let pathTo = toValuePath (hornClauses fcData) [paramClause]
      paths  = [ p | o <- occs, Just p <- [pathTo o] ]
  map conclusion . neededClauses <$> listToMaybe paths

-- | The free variables a chain from 'toInvExprMaybeWith' may read for the
-- conditions it split on, under an invocation tag: each paired with the
-- (untagged) chain name of the condition whose value the caller binds it to.
ifConditionVars :: FCData -> String -> [(String, ChainName)]
ifConditionVars fcData tag = [ (icCond ic ++ tag, icCond ic) | ic <- Map.elems (fcIfConds fcData) ]

-- | The occurrences' chains with those that certainly recover nothing left
-- out, where any other remains. An occurrence reached through a hole another
-- inverse made up (the other slot of @fst@'s @(s, ANY)@, see
-- 'injectedWildcards') recovers the variable as that hole whatever the
-- observation: it carries no information, and merging it would only add its
-- "read a wildcard" verdict to an occurrence that does constrain the
-- variable. Where every occurrence is such, the witness is genuinely the
-- hole, and they stay.
informative :: [InvChain] -> [InvChain]
informative chains = case filter (not . certainHole . invValue) chains of
  [] -> chains
  cs -> cs
  where
    certainHole (IRLetIn _ _ e) = certainHole e
    certainHole e = isHoleConst e

-- | The value chains of a bound variable's occurrences, seeded at @seeds@,
-- for 'mergeExpr'. An occurrence whose path runs through the value another
-- binder binds -- an alias (@draw s = t in (fst s, snd s)@), a helper's
-- argument (@h e@ with @h q = (fst q, snd q)@), either behind a structural
-- wrapper (@draw s = fst (t, 0.0)@) -- has that value recovered from the
-- binder's occurrences, each on its own path, merged as the occurrences of
-- one variable are, and the rest of its path continued from there. Forward
-- chaining concludes such a value through ONE of the binder's occurrences
-- (each equivalence concludes the same node, and the first solved wins), so
-- the chain carried one read's information only: @s@'s @fst@ recovered @t@
-- as @(s0, ANY)@ and the Uniform behind @snd s@ went unconstrained (task
-- structured-draw-reread-through-binder-drops-field).
--
-- Each reader is solved without the equivalences from the bound value to the
-- readers, so its path is its own read and not a sibling's through the
-- value. Only a value some binder at or below it reads more than once is
-- expanded, the first on the path from the seed that determines the
-- occurrence alone; each expansion solves the clause set again, so a program
-- with no such binder solves nothing extra.
-- Where no reader recovers anything, the occurrence's own chain stands.
--
-- These chains stand wherever, merged, they know every field the program
-- reads of the value. Where one is left a hole, the fields are solved for
-- instead, if that recovers them all ('solveReads').
occurrenceValueExprs :: FCData -> [HornClause] -> [ADTDecl] -> [ChainName] -> [InvChain]
occurrenceValueExprs fcData seeds adtsDecls
  | anyBranching = \occs ->
      let found = chains Set.empty (hornClauses fcData) occs
          merged = mergeExpr "" "" occs found
          nodes = fieldNodes fcData occs
      in if not (null found) && Map.size (fnReads nodes) > 1 && picksUserConstruction (invValue merged) then []
         else if null found || hasAnyExceptExpr (invValue merged) || knowsReads adtsDecls nodes (chainKnowledge adtsDecls merged)
           then found
           else case solveReads fcData seeds adtsDecls nodes of
             Just c -> [c]
             Nothing | any (conditional . invValue) found
                     , not (feedsReads fcData adtsDecls nodes (invValue (uniteChains True found))) -> []
                     | otherwise -> found
  | otherwise = mapMaybe (toValueExpr (hornClauses fcData) seeds adtsDecls)
  where
    -- The value the occurrences themselves are read from is not expanded:
    -- its readers are these occurrences, already merged by the caller (a
    -- sibling's path runs through it, @y@ in @(x + y, (x, y))@).
    chains seen0 clauses occs =
      let pathTo = toValuePath clauses seeds
          direct = toValueExpr clauses seeds adtsDecls
          seen = foldr Set.insert seen0 (concatMap boundTo occs)
      in mapMaybe (occChain seen clauses pathTo direct) occs
    occChain seen clauses pathTo direct o = (<|> direct o) $ do
      path <- pathTo o
      -- The value must determine the occurrence on its own (a wrapper around
      -- it), not merely lie on its path: @x@ in @x + y@ is recovered through
      -- @y@'s value, which says nothing about how @x@ is read.
      (n, rest) <- listToMaybe
        [ (n, rest) | EquivalenceHornClause [_] n (VariableEquivalence _) 0 <- neededClauses path
                    , n `Set.notMember` seen, branches (Set.insert n seen) n
                    , rest <- if n == o then [Nothing]
                              else maybeToList (Just <$> toValueSteps clauses [ParameterHornClause n] adtsDecls o) ]
      merged <- expandAt (Set.insert n seen) clauses n
      Just (maybe merged (composeChain n merged) rest)
    expandAt seen clauses n =
      let rs = readers n
          intoReader c = case c of
            EquivalenceHornClause [p] r (VariableEquivalence _) 1 -> p == n && r `elem` rs
            _ -> False
          cut = filter (not . null) (map (filter (not . intoReader)) clauses)
      in case informative (chains seen cut rs) of
           [] -> Nothing
           ves -> Just (mergeExpr "" n rs ves)
    -- The occurrences of the binder a node is the value of.
    readers n = [ p | EquivalenceHornClause [p] _ (VariableEquivalence _) 0
                        <- Map.findWithDefault [] n (fcEquivByConclusion fcData) ]
    -- The value an occurrence is read from.
    boundTo o = [ p | EquivalenceHornClause [p] _ (VariableEquivalence _) 1
                        <- Map.findWithDefault [] o (fcEquivByConclusion fcData) ]
    -- Whether some binder at or below the value reads it more than once.
    branches seen n = case readers n of
      [] -> False
      [r] -> r `Set.notMember` seen && branches (Set.insert r seen) r
      _ -> True
    anyBranching = any ((> 1) . length . filter isReader) (Map.elems (fcEquivByConclusion fcData))
    isReader c = case c of
      EquivalenceHornClause [_] _ (VariableEquivalence _) 0 -> True
      _ -> False

-- | What a chain's value says about the variable it recovers.
data Knowledge
  = KnowsNothing IRExpr
    -- ^ A hole: this path does not constrain the (sub)value.
  | KnowsSome IRExpr
    -- ^ Holds a wildcard, but not as a field of a construction (an @if@ with a
    -- wildcard arm).
  | KnowsAll IRExpr
  | KnowsFields ([IRExpr] -> IRExpr) String [Knowledge]
    -- ^ A construction, by its tag or constructor name, field by field.

knowledgeExpr :: Knowledge -> IRExpr
knowledgeExpr k = case k of
  KnowsNothing e -> e
  KnowsSome e -> e
  KnowsAll e -> e
  KnowsFields build _ fs -> build (map knowledgeExpr fs)

-- | The knowledge in a value under the let prefix that binds its variables.
knowledgeOf :: [ADTDecl] -> [(String, IRExpr)] -> IRExpr -> Knowledge
knowledgeOf adtsDecls prefix = go (reverse prefix)
  where
    go env e = case e of
      _ | isHoleConst e -> KnowsNothing e
      IRConstruct t fs -> KnowsFields (IRConstruct t) (show t) (map (go env) fs)
      -- A name may be bound again further in: it is what the last binding
      -- before its use says.
      IRVar n | (_, d) : earlier <- dropWhile ((/= n) . fst) env
              , k <- go earlier d, not (knowsAll k) -> if structured k then k else KnowsSome e
      _ | Just (step, x) <- projected e
        , KnowsFields _ c ks <- go env x
        , Just (_, c', i, _) <- projectionField adtsDecls step, c == c' -> ks !! i
      _ | Just (c, fs) <- constructorSpine e -> KnowsFields (foldl IRApply (IRVar c)) c (map (go env) fs)
        | holdsHole e -> KnowsSome e
        | otherwise -> KnowsAll e
    projected e = case e of
      IRDestruct AcFst x -> Just ("fst", x)
      IRDestruct AcSnd x -> Just ("snd", x)
      IRDestruct AcHead x -> Just ("headPartial", x)
      IRDestruct AcTail x -> Just ("tailPartial", x)
      IRApply (IRVar f) x -> (\read' -> (read', x)) <$> lookup f reads'
      _ -> Nothing
    reads' = [ (f, fieldRead d f) | d <- adtsDecls, (_, fs) <- constructors d, (f, _) <- fs ]
    structured k = case k of { KnowsSome _ -> False; _ -> True }

-- | Whether a hole, or the "any value but this one" of a failed constructor
-- test or equality, occurs in an expression, also inside a constant.
holdsHole :: IRExpr -> Bool
holdsHole e = isWildcard e || any holdsHole (getIRSubExprs e)
  where
    isWildcard (IRConst v) = inValue v
    isWildcard _ = False
    inValue v = case v of
      VAny -> True
      VAnyExcept _ -> True
      VList AnyList -> True
      VList (ListCont x xs) -> inValue x || inValue (VList xs)
      VTuple x y -> inValue x || inValue y
      VEither (Left x) -> inValue x
      VEither (Right y) -> inValue y
      VADT _ fs -> any inValue fs
      _ -> False

knowsAll :: Knowledge -> Bool
knowsAll k = case k of
  KnowsAll _ -> True
  KnowsFields _ _ fs -> all knowsAll fs
  _ -> False

-- | The two values put together field by field, where they constrain disjoint
-- parts of one construction, at any depth.
joinDisjoint :: Knowledge -> Knowledge -> Maybe Knowledge
joinDisjoint a b = case (a, b) of
  (KnowsNothing _, _) -> Just b
  (_, KnowsNothing _) -> Just a
  (KnowsFields build c fs, KnowsFields _ d gs) | c == d, length fs == length gs ->
    KnowsFields build c <$> sequence (zipWith joinDisjoint fs gs)
  _ -> Nothing

-- | The chain's let prefix and the value under it.
splitPrefix :: IRExpr -> ([(String, IRExpr)], IRExpr)
splitPrefix (IRLetIn n v b) = let (ls, e) = splitPrefix b in ((n, v) : ls, e)
splitPrefix e = ([], e)

chainKnowledge :: [ADTDecl] -> InvChain -> Knowledge
chainKnowledge adtsDecls = uncurry (knowledgeOf adtsDecls) . splitPrefix . invValue

-- | Whether a value is known in every field the program reads of it
-- ('fieldNodes').
knowsReads :: [ADTDecl] -> FieldNodes -> Knowledge -> Bool
knowsReads adtsDecls nodes k0 = all (known k0) (Map.elems (fnReads nodes))
  where
    known k p = knowsAll k || case (k, p) of
      (KnowsFields _ c ks, step : rest) | Just (_, c', i, _) <- projectionField adtsDecls step, c == c' -> known (ks !! i) rest
      _ -> False

-- | Whether a witness is an @if@ somewhere above its fields, as a total read's inverse is
-- ('PredefinedFunctions.maybeOfCons').
conditional :: IRExpr -> Bool
conditional = go . exposeConstructIR
  where go e = case e of
          IRLetIn _ v b -> conditional v || go b
          IRIf _ _ _ -> True
          IRConstruct _ fs -> any go fs
          _ -> False

-- | Whether an @if@ of a witness picks between constructions of a user ADT, as the
-- inverse of a total accessor does ('PredefinedFunctions.maybeFieldFPair').
picksUserConstruction :: IRExpr -> Bool
picksUserConstruction = go . exposeConstructIR
  where go e = case e of
          IRLetIn _ v b -> picksUserConstruction v || go b
          IRIf _ a b -> any built [a, b] || any go [a, b]
          _ -> maybe False (\(_, _, fs) -> any go fs) (constructionIR e)
        built e = case constructionIR e of
          Just (_, c : _, _) -> isUpper c && not (isTag e)
          _ -> False
        isTag e = case e of { IRConstruct _ _ -> True; IRConst v -> case v of { VADT _ _ -> False; _ -> True }; _ -> False }

-- | Whether every read of a value finds what it needs in a witness of it, whichever arm of
-- its @if@s the run takes: a total read (@head@) needs its field where there is one, a
-- test (@isNull@) only the constructor, and any other read all that is under it.
feedsReads :: FCData -> [ADTDecl] -> FieldNodes -> IRExpr -> Bool
feedsReads fcData adtsDecls nodes witness =
  and [ fed prefix value (p ++ more) | (n, p) <- Map.toList (fnReads nodes), untag n `Set.notMember` dead, more <- needs n ]
  where
    dead = Set.fromList [ lsValue ls | ls <- Map.elems (fcLetSteps fcData), lsDead ls ]
    (outermostFirst, value) = splitPrefix (exposeConstructIR witness)
    prefix = reverse outermostFirst
    consumers = Map.fromListWith (++) [ (n, [f]) | ExprHornClause ns _ (InjFInfo f) 0 <- concat (hornClauses fcData), [n] <- [ns] ]
    -- The paths under a read that must be known, for each thing done with it.
    needs n = concatMap need (Map.findWithDefault [""] n consumers)
    need f | Just field <- partialRead adtsDecls f = [[field]]
           | isConstructorTest adtsDecls f = [[onlyTested]]
           | otherwise = [[]]
    onlyTested = "?"
    -- True for an @ANY@ only: what a slot the query leaves open would have said
    -- ('mergeExpr', of a binder further in) is not missing.
    opensOnly c = case c of
      IRUnaryOp OpIsAny _ -> True
      IRConst (VBool False) -> True
      IROp OpOr a b -> opensOnly a && opensOnly b
      IRLetIn _ _ b -> opensOnly b
      IRIf t a b -> (opensOnly a || opensOnly t) && opensOnly b
      _ -> False
    fed env e p = case e of
      -- An @==@ observed False says all there is to say of its operand but no value, and
      -- the caller sums the open field out.
      IRConst (VAnyExcept [x]) | null p, isNothing (constructionIR x) -> True
      _ | isHoleConst e -> False
      IRIf c a b -> (opensOnly c || fed env a p) && fed env b p
      IRLetIn n v b -> fed ((n, v) : env) b p
      IRVar n | (_, d) : earlier <- dropWhile ((/= n) . fst) env -> fed earlier d p
      _ | p == [onlyTested] -> not (hasAnyExceptExpr e)
        | Just (_, c, fs) <- constructionIR e -> case p of
            [] -> all (\f -> fed env f []) fs
            step : rest | Just (_, c', i, _) <- projectionField adtsDecls step -> c /= c' || fed env (fs !! i) rest
                        | otherwise -> False
        | otherwise -> not (holdsHole e)

-- | Whether the inverse from an observed node (@seedCN@) onto the value a binder binds
-- (@valueCN@: a @draw@'s, a call's argument) misses what one of its reads knows. Such an
-- inverse runs through one read, and nothing says so where the others constrain more.
missesARead :: FCData -> [ADTDecl] -> ChainName -> ChainName -> Bool
missesARead fcData adtsDecls seedCN valueCN =
  Map.size (fnReads nodes) > 1
  && maybe False misses (toSeededInvExpr fcData adtsDecls seedCN valueCN)
  where nodes = fieldNodesFrom fcData [valueCN]
        misses chain = picksUserConstruction (invValue chain) || not (knowsReads adtsDecls nodes (chainKnowledge adtsDecls chain))

-- | Whether the point inverse of the variable a lambda binds leaves no hole
-- where the program reads a field.
recoversReads :: FCData -> [ADTDecl] -> ChainName -> InvChain -> Bool
recoversReads fcData adtsDecls lambdaCN chain = case inversionSetup fcData lambdaCN of
  Just (_, occs, _) -> knowsReads adtsDecls (fieldNodes fcData occs) (chainKnowledge adtsDecls chain)
  Nothing -> True

-- | An ADT value's constructor and fields, where it is built in place.
constructorSpine :: IRExpr -> Maybe (String, [IRExpr])
constructorSpine = go []
  where
    go acc (IRApply f x) = go (x : acc) f
    go acc@(_ : _) (IRVar c@(h : _)) | isUpper h = Just (c, acc)
    go _ _ = Nothing

-- | The nodes whose value is the value of a variable's occurrences or a field
-- of it, each with the projections that lead there.
data FieldNodes = FieldNodes
  { fnNodes :: Map.Map ChainName [String]
  , fnReads :: Map.Map ChainName [String]
    -- ^ Those the program reads as they are: not only to project a field, bind
    -- another variable or wrap in a constructor that is projected in place.
  , fnComplete :: Bool
    -- ^ Whether the clauses hold every read. A per-invocation copy of a
    -- function leaves out what it does not chain through.
  }

-- | The value an occurrence reads, followed through projections, through the
-- reads of a binder whose value is such a node (an alias's, a called
-- function's parameter), and through a projection of a constructor the
-- program wraps one in (@fst (t, 0.0)@).
fieldNodes :: FCData -> [ChainName] -> FieldNodes
fieldNodes fcData occs = fieldNodesFrom fcData (occs ++ aliased occs)
  where
    -- The reads 'witnessOccurrences' replaced by an alias's.
    aliased os = case [ v ++ t | (v, rs) <- Map.toList (fcAliasOccurrences fcData)
                               , t <- take 1 [ getTag o | o <- os, untag o `elem` rs ] ] of
      [] -> []
      vs -> vs ++ aliased vs

-- | 'fieldNodes' of the reads of the given nodes alone.
fieldNodesFrom :: FCData -> [ChainName] -> FieldNodes
fieldNodesFrom fcData starts = FieldNodes nodes (Map.filterWithKey (\n _ -> n `Set.notMember` passedOn) nodes) (all visible (Map.keys nodes))
  where
    ValueReads{vrOnward = next, vrWrapped = wrapped} = fcValueReads fcData
    nodes = go Map.empty [ (o, []) | o <- starts ]
    go seen [] = seen
    go seen ((n, p) : todo)
      | n `Map.member` seen = go seen todo
      | otherwise = go (Map.insert n p seen) ([ (m, p ++ steps) | (m, steps) <- Map.findWithDefault [] n next ] ++ todo)
    passedOn = Map.keysSet (Map.filterWithKey (\n _ -> Map.findWithDefault (n `Map.member` next) n wrapped) nodes)
    visible n = all ((`Map.member` nodes) . (++ getTag n)) (Map.findWithDefault [] (untag n) (fcSiblingReads fcData))

-- | A value recovered field by field in one solve, where that yields every
-- field the program reads of it.
--
-- Forward chaining's clauses hold a value as one node, so a tuple known in one
-- field is a node with a hole, and whichever read is solved first decides
-- which. Here a field is one variable, whatever nodes read it: they are all
-- given one name, and no clause fills a value in from a part or carries it
-- between the reads as a whole. A solve concludes each name once and fires
-- each clause group once, so a field is recovered from exactly one slot, from
-- fields recovered before it, and never through another read of itself.
--
-- Only an observation that determines what it is made of takes part
-- ('determines'): a comparison, an @==@, a constructor test or a square is no
-- recovery, and neither is anything under an @if@, which has no clauses.
--
-- The product of the fields' Jacobians is the Jacobian of the whole when the
-- slots turn into the fields one coordinate at a time, which is checked: the
-- fields' spines ('spineFrom') part at a constructor of the observation and
-- never meet again, and what else a step reads is a function of the other
-- coordinates as they then are ('oneAtATime'). So a step that reads another
-- draw, which takes a slot of its own that this cannot see, is out. Where that
-- fails, or a field stays unknown, the answer is 'Nothing' and the caller
-- keeps its chains.
--
-- No cumulative form: the slots are not one product of per-slot bounds.
solveReads :: FCData -> [HornClause] -> [ADTDecl] -> FieldNodes -> Maybe InvChain
solveReads fcData seeds adtsDecls FieldNodes{fnNodes = nodes, fnReads = fieldReads, fnComplete = complete} = do
  seed <- conclusion <$> listToMaybe seeds
  require (complete && not (null chosen) && all covered (Map.elems fieldReads) && not (any anchored seeds) && not (any (any anchored) clauses))
  spines <- mapM (spineFrom fieldClauses path [seed] . snd) chosen
  let sides c = [ p | p <- premises c, Just p /= spineParent fieldClauses c ]
  require (all (fromSeed seed) spines && pairwise apartAfterFork (map reverse spines) && oneAtATime sides (map reverse spines))
  known <- join' [ foldr unproject (KnowsAll (IRVar n)) p | (p, n) <- chosen ]
  let derivs = [ derivativeOfPath adtsDecls (filter (`elem` spine) path) | spine <- spines ]
      fieldDerivs = foldr joinDerivs Unrecovered [ foldr placed (DerivOf (block d)) p | ((p, _), d) <- zip chosen derivs ]
      block = wrapInLetInBlockWith (const id) fieldClauses adtsDecls path
      -- A step whose domain turns on a side operand (a product's other factor
      -- being zero) recovers nothing outside it, which is no impossibility.
      undetermined = foldr (\c rest -> IRIf (clauseApplicability adtsDecls c) rest (IRConst (VBool True)))
                           (IRConst (VBool False)) [ c | c <- concat spines, not (null (sides c)) ]
      readsHole = readsAnyChain fieldClauses adtsDecls (path ++ fillIns)
      domain = guardChain (zeroAtPoint fieldClauses) [] fieldClauses adtsDecls path
      point = pointChain (block (knowledgeExpr known)) (block (foldr1 (IROp OpMult) derivs)) fieldDerivs domain
                         (IRIf readsHole (IRConst (VBool True)) (blockUnder undetermined)) domain
      blockUnder e = if any (not . null . sides) (concat spines) then block e else IRConst (VBool False)
  Just point{ invCumValue = noCumulative }
  where
    clauses = hornClauses fcData
    noCumulative = IRError "cannot compute a cumulative distribution through a structured value whose fields are recovered from several slots"
    require b = if b then Just () else Nothing
    isNode = (`Map.member` nodes)
    anchored c = case c of { ParameterHornClause n -> isNode n; _ -> False }
    -- The clause set over the fields.
    fieldName = Map.fromListWith (\_later earlier -> earlier) [ (p, n) | (n, p) <- Map.toList nodes ]
    field n = maybe n (fieldName Map.!) (Map.lookup n nodes)
    fieldClauses = filter (not . null) (map (mapMaybe overFields) clauses)
                   ++ [ [EquivalenceHornClause [a] b (VariableEquivalence "") 0, EquivalenceHornClause [b] a (VariableEquivalence "") 1]
                      | (a0, b0) <- vrThrough (fcValueReads fcData), let (a, b) = (field a0, field b0), a /= b ]
    overFields c = case c of
      EquivalenceHornClause [a] b (VariableEquivalence _) _ | isNode a || isNode b -> Nothing
      EquivalenceHornClause [a] b AppliedEquivalence _ | isNode a, isNode b -> Nothing
      EquivalenceHornClause ps n t i -> Just (EquivalenceHornClause (map field ps) (field n) t i)
      ExprHornClause ps n info i
        | i > 0, InjFInfo name <- info, not (determines name i) -> Nothing
        | otherwise -> Just (ExprHornClause (map field ps) (field n) info i)
      _ -> Just c
    -- Whether an inverse recovers its operand from the result (and the other
    -- operands) wherever it applies.
    determines name i =
      let FPair _ invs = lookupFPair adtsDecls name
          inv = invs !! (i - 1)
      in (deconstructing inv && not (holdsHole (body inv))) || name `elem` ["plus", "plusI", "neg", "negI", "mult", "exp", "log", "recip", "not"]
    -- The fields recovered, the outermost where one lies in another.
    solved = topSortDAGKeyed conclusion premises (solveHCSet (map (: []) seeds ++ fieldClauses))
    concluding = Map.fromListWith (\_later earlier -> earlier) [ (conclusion c, c) | c <- solved ]
    recovered = Map.filter (`Map.member` concluding) fieldName
    chosen = [ (p, n) | (p, n) <- Map.toList recovered, p `elem` map outermost (Map.elems fieldReads) ]
    outermost p = fromMaybe p (find (`Map.member` recovered) (prefixesOf p))
    covered p = any (`Map.member` recovered) (prefixesOf p)
    prefixesOf p = [ take k p | k <- [0 .. length p] ]
    -- What the chosen fields need, in order.
    path = filter ((`Set.member` needed) . conclusion) solved
    needed = foldr (\c acc -> if conclusion c `Set.member` acc then foldr Set.insert acc (premises c) else acc)
                   (Set.fromList (map snd chosen)) solved
    -- Putting an unobserved field among holes counts as reading it, as it does
    -- where a clause fills the value in: the callers' wildcard routes trust a
    -- chain that reads none to have every field.
    fillIns = [ ExprHornClause [n] (n ++ "_field") (InjFInfo (last p)) 1 | (p@(_ : _), n) <- chosen ]
    fromSeed seed spine = case reverse spine of
      c : _ -> spineParent fieldClauses c == Just seed
      [] -> null chosen || length chosen == 1
    pairwise ok xs = and [ ok a b | (i, a) <- zip [0 :: Int ..] xs, b <- drop (i + 1) xs ]
    apartAfterFork (a : as) (b : bs)
      | a == b = apartAfterFork as bs
      | otherwise = fromField a && fromField b && null [ () | x <- a : as, x `elem` (b : bs) ]
    apartAfterFork _ _ = False
    fromField c = case c of
      ExprHornClause [_] _ (InjFInfo name) i -> i > 0 && isFieldConstructor adtsDecls name
      _ -> False
    -- The spines' steps in the order of the path, each replacing its spine's
    -- coordinate by the value it concludes. What it reads besides must not
    -- depend on that coordinate, given the others. A value a later step has
    -- since replaced depends on the new coordinate and on what that step read.
    oneAtATime sides spines = and [ maybe False (j `Set.notMember`) (dependsOn before Set.empty n)
                                  | (before, (j, c)) <- zip (inits steps) steps, n <- sides c ]
      where
        steps = [ (j, c) | c <- path, (j, spine) <- zip [0 :: Int ..] spines, c `elem` spine ]
        spineOf = Map.fromListWith (++) [ (conclusion c, [j]) | (j, c) <- steps ]
        dependsOn before visited n
          | n `Set.member` visited = Nothing
          | otherwise = case (Map.lookup n spineOf, Map.lookup n concluding) of
              (Just [j], _) -> Set.insert j <$> through (concat [ sides c | (j', c) <- drop 1 (dropWhile ((/= n) . conclusion . snd) (filter ((== j) . fst) before)), j' == j ])
              (Just _, _) -> Nothing
              (_, Just c) | null (premises c), Just c /= listToMaybe seeds -> Just Set.empty
                          | not (null (premises c)), isEquivalenceHornClause c || inversion c == 0 -> through (premises c)
              _ -> Nothing
          where through = fmap Set.unions . mapM (dependsOn before (Set.insert n visited))
    unproject step k = case projectionField adtsDecls step of
      Just (build, c, i, holes) -> KnowsFields build c [ if j == i then k else KnowsNothing h | (j, h) <- zip [0 ..] holes ]
      Nothing -> k
    placed step ds = case projectionField adtsDecls step of
      Just (_, c, i, holes) -> DerivFields c [ if j == i then ds else Unrecovered | (j, _) <- zip [0 ..] holes ]
      Nothing -> ds
    join' ks = case ks of
      [] -> Nothing
      k : rest -> foldl' (\acc k' -> acc >>= (`joinDisjoint` k')) (Just k) rest

-- | Where the clauses read a node's value again.
data ValueReads = ValueReads
  { vrOnward :: Map.Map ChainName [(ChainName, [String])]
    -- ^ The nodes that are a node's value or a projection of it, one step on,
    -- with the projection.
  , vrThrough :: [(ChainName, ChainName)]
    -- ^ A field of a constructor in place, with each projection of the
    -- constructor to that field: the two are one value.
  , vrWrapped :: Map.Map ChainName Bool
    -- ^ For a field of a constructor in place: whether the constructor has no
    -- use but to be projected. The projections are then all that reads the
    -- field, and one none of them asks for is not read.
  }

valueReads :: [ADTDecl] -> [[HornClause]] -> ValueReads
valueReads adtsDecls clauses = ValueReads
  { vrOnward = Map.fromListWith (flip (++)) $
      [ (a, [(b, [name])]) | (a, ps) <- Map.toList projections, (b, name) <- ps ]
      ++ [ (a, [ (b, []) | b <- bs ]) | (a, bs) <- Map.toList bound ]
      ++ [ (a, [(b, [])]) | (a, b) <- through ]
  , vrThrough = through
  , vrWrapped = Map.fromListWith (&&) [ (a, all (`Map.member` projections) (uses w)) | (w, a, _) <- wrappers ]
  }
  where
    flat = concat clauses
    projections = Map.fromListWith (flip (++))
      [ (a, [(b, name)]) | ExprHornClause [a] b (InjFInfo name) 0 <- flat, isJust (projectionField adtsDecls name) ]
    bound = Map.fromListWith (flip (++)) [ (a, [b]) | EquivalenceHornClause [a] b _ 1 <- flat ]
    wrappers = [ (w, a, i - 1) | ExprHornClause [w] a (InjFInfo name) i <- flat, i > 0, isFieldConstructor adtsDecls name ]
    through = [ (a, b) | (w, a, i) <- wrappers, n <- uses w, (b, step) <- Map.findWithDefault [] n projections
                       , Just (_, _, j, _) <- [projectionField adtsDecls step], j == i ]
    -- The nodes a node's value arrives at, through what is bound to it: an
    -- alias, a function's parameter, a call's result.
    uses = go [] . (: [])
    go _ [] = []
    go seen (n : todo)
      | n `elem` seen = go seen todo
      | otherwise = case Map.lookup n bound of
          Just bs -> go (n : seen) (bs ++ todo)
          Nothing -> n : go (n : seen) todo

-- | For an InjF that reads one field of a construction (@fst@, @tail@, a user
-- ADT's accessor): how to build the construction, its tag, the field's
-- position, and a hole for every position. Read off its inverse, which puts
-- the field among holes.
projectionField :: [ADTDecl] -> String -> Maybe ([IRExpr] -> IRExpr, String, Int, [IRExpr])
projectionField adtsDecls name = case lookupFPair adtsDecls name of
  FPair fwd [inv] | deconstructing fwd, IRConst (VBool True) <- applicability inv
                  , KnowsFields build c fs <- knowledgeOf adtsDecls [] (body inv)
                  , [(i, KnowsAll (IRVar v))] <- [ (i, k) | (i, k) <- zip [0 ..] fs, not (isHole k) ]
                  , [v] == inputVars inv ->
    Just (build, c, i, [ if isHole k then knowledgeExpr k else IRConst VAny | k <- fs ])
  _ -> Nothing
  where
    isHole k = case k of { KnowsNothing _ -> True; _ -> False }

-- | A chain to the node @n@ followed by a chain from @n@ (its free variable)
-- on to an occurrence, with the steps of its spine: the second runs on the
-- first's value, its Jacobian multiplies that of the field of @n@ it reads
-- ('derivsAlong'), and it is evaluated only where the first is ('pointChain').
-- The first's let prefix is hoisted, so 'exposeConstructIR' still sees
-- through the result.
composeChain :: ChainName -> InvChain -> (InvChain, Maybe [DerivStep]) -> InvChain
composeChain n outer (inner, steps) = pointChain (at invValue)
  (productDerivs derivs) derivs
  (IRIf (invGuard outer) (at invGuard) (IRConst (VBool False)))
  (IRIf (invReadsAny outer) (IRConst (VBool True)) (at invReadsAny))
  (IRIf (invDomain outer) (at invDomain) (IRConst (VBool False)))
  where
    derivs = case steps of
      Just sts -> derivsAlong (at invCoV) sts (invDerivs outer)
      Nothing -> DerivOf (IROp OpMult (invCoV outer) (at invCoV))
    at field = bindAs (invValue outer) (field inner)
    bindAs (IRLetIn a v b) e = IRLetIn a v (bindAs b e)
    bindAs v e = IRLetIn n v e

-- | Point-inversion of the chain from an arbitrary observed node (@seedCN@)
-- down to one occurrence of a witnessed variable (@occCN@). The returned
-- expressions have @seedCN@ as their free variable. This is the machinery of
-- 'isWitnessedLambda' exposed for codegen: the set-valued witness fallback
-- inverts if-branches and comparison operands from their own roots rather than
-- from the lambda body.
toSeededInvExpr :: FCData -> [ADTDecl] -> ChainName -> ChainName -> Maybe InvChain
toSeededInvExpr fcData adtsDecls seedCN occCN =
  toValueExpr (hornClauses fcData) [ParameterHornClause seedCN] adtsDecls occCN

-- | 'toSeededInvExpr', for a scalar occurrence in the given bound values (an
-- alias's, a helper's argument). Where the chain runs through one of several reads
-- of such a value and can stop there at a product with a zero factor ('freeChain'),
-- another read may recover it (@h y = (0.0 * y, y)@): the reads are merged as a
-- binding's are ('occurrenceValueExprs'). Only where none does, that read being open
-- in the query, does the observation leave the variable free.
toMergedSeededInvExpr :: FCData -> [ADTDecl] -> ChainName -> [ChainName] -> ChainName -> Maybe InvChain
toMergedSeededInvExpr fcData adtsDecls seedCN valueCNs occCN = case toSeededInvExpr fcData adtsDecls seedCN occCN of
  Just c | invFree c /= false, any readTwice valueCNs
         , [m] <- occurrenceValueExprs fcData [ParameterHornClause seedCN] adtsDecls [occCN]
         , invFree m == false ->
      let true = IRConst (VBool True)
          (inDomain, singular) = splitGuard (invGuard m)
          open = IRIf (invReadsAny m) true (IRIf (fromMaybe false singular) true (IRIf inDomain (openAt (invValue m)) false))
          saysNothing = IRIf (invReadsAny c) false (invFree c)
          pick field = IRIf saysNothing (field m) (field c)
      in Just (pointChain (pick invValue) (pick invCoV) (derivsByArm (IRIf saysNothing) (invDerivs m) (invDerivs c))
                          (pick invGuard) (invReadsAny c) (pick invDomain)) { invFree = IRIf saysNothing open false }
  one -> one
  where
    false = IRConst (VBool False)
    readTwice v = Map.size (fnReads (fieldNodesFrom fcData [v])) > 1

-- Performs forward chaining to create an expression, which calculates the value of a specific point in the AST given a set of parameter points in the AST.
-- Also returns the derivative of that expression, and a guard: a Bool IRExpr that
-- is False exactly when some step of the chain is a deconstructing inverse (e.g.
-- fromLeft/fromRight's applicability = isLeft/isRight) applied outside its domain
-- -- see 'guardChain'. Callers must skip evaluating the returned value/deriv
-- entirely when the guard is False (wrap with IRIf guard ... , not just zero the
-- result afterward): the value expression itself crashes on out-of-domain input
-- (observe-partials-umbrella N1b).
toValueExpr :: [[HornClause]] -> [HornClause] -> [ADTDecl] -> ChainName -> Maybe InvChain
-- Partially applied up to the ADTs, it solves the clause set once and is
-- shared by every start it is then asked about ('toValuePath').
toValueExpr clauses paramClauses adtsDecls = let steps = toValueSteps clauses paramClauses adtsDecls in fmap fst . steps

-- | 'toValueExpr', with the steps of its spine from the seed on ('Nothing'
-- where the spine cannot be traced).
toValueSteps :: [[HornClause]] -> [HornClause] -> [ADTDecl] -> ChainName -> Maybe (InvChain, Maybe [DerivStep])
toValueSteps clauses paramClauses adtsDecls = let pathTo = toValuePath clauses paramClauses in \startCN -> do
  relevantSortedClauses <- pathTo startCN
  -- The change of variables is the derivative along the spine alone: a
  -- side computation recovering another latent (the divisor of a @mult@
  -- inverse, the subtrahend of a @plus@ one) supplies its value, not its
  -- derivative ('jacobianClauses').
  let jac = jacobianClauses clauses (map conclusion paramClauses) relevantSortedClauses startCN
  let deriv = derivativeOfPath adtsDecls jac
  let spine = spineFrom clauses relevantSortedClauses (map conclusion paramClauses) startCN
  let steps = mapMaybe (derivStep adtsDecls) . reverse <$> spine
  let cumStep = cumulativeStep adtsDecls relevantSortedClauses jac
  -- A division by a factor that may be zero on the way to another variable
  -- only: a zero there says nothing about this one. Nor does, for a bound, any
  -- computing step to another variable: its result lies below a bound outside
  -- the range of the function (@recip v2 <= 0@, @2.0 - exp v2 <= 3@) with a
  -- probability its own factor measures.
  let needed = Set.fromList (map conclusion (neededClauses relevantSortedClauses))
  let without leaves = reverse (fst (foldl' (\(kept, dropped) c ->
        if conclusion c `Set.notMember` needed && (leaves c || any (`Set.member` dropped) (premises c))
          then (kept, Set.insert (conclusion c) dropped) else (c : kept, dropped)) ([], Set.empty) relevantSortedClauses))
  let guarded = without (isJust . possibleZeroDivisor clauses)
  let boundGuarded = without (\c -> isJust (possibleZeroDivisor clauses c)
        || clauseApplicability adtsDecls c /= IRConst (VBool True) && isNothing (deconstructionDecl adtsDecls c))
  let atPoint = zeroAtPoint clauses
  let atBound = zeroAtBound clauses adtsDecls relevantSortedClauses jac
  -- A wildcard a step of the chain itself introduces is passed on, not read
  -- ('injectedWildcards').
  let wild = injectedWildcards adtsDecls relevantSortedClauses
  let passWild = passInjectedWildcard adtsDecls wild
  let cov = wrapInLetInBlockWith passWild clauses adtsDecls relevantSortedClauses deriv
  -- Generate code
  Just (InvChain
    { invValue    = toLetInBlockWith passWild clauses adtsDecls relevantSortedClauses
    , invCoV    = cov
    , invDerivs = maybe (DerivOf cov) (\sts -> derivsAlong cov sts (DerivOf (IRConst (VFloat 1.0)))) steps
    , invGuard    = guardChain atPoint wild clauses adtsDecls guarded
    -- Over the needed steps only, as 'computesOnCertainWildcard' is: the
    -- path may hold steps toward other occurrences ('neededClauses'), which
    -- the caller prunes from the inverse ('pruneDeadLetIns'), and a wildcard
    -- one of them reads says nothing about the witness. Counted, it sent a
    -- witness observed at a concrete slot down the unevaluable-witness route,
    -- whose open body drops the binding's own density: @f s1 = (s1, draw s2 =
    -- s1 + Normal in (s2, s2 + Normal)); main = draw s1 = Normal in f s1@ at
    -- @(0.0, (0.5, ANY))@ answered phi(0.5) at dim 1 (tasks
    -- aliased-parameter-plus-zero-marginal-loses-dim,
    -- named-callee-binding-not-floored).
    , invReadsAny = if any (computesOnCertainWildcard adtsDecls wild) (neededClauses relevantSortedClauses)
                      then IRConst (VBool True)
                      else readsAnyChain clauses adtsDecls (neededClauses relevantSortedClauses)
    , invCumValue = toLetInBlockWith (\c e -> passWild c (maybe e fst (cumStep c))) clauses adtsDecls relevantSortedClauses
    , invCumGuard = guardChainWith atBound cumStep wild clauses adtsDecls boundGuarded
    , invFree     = freeChain atPoint spine (const Nothing) wild clauses adtsDecls guarded
    , invCumFree  = freeChain atBound spine cumStep wild clauses adtsDecls boundGuarded
    , invDomain   = guardChain atPoint wild clauses adtsDecls boundGuarded
    }, steps)

-- | The chain names of a path whose runtime value may BE a wildcard that the
-- chain itself introduced, with whether it certainly is one.
--
-- 'readsAnyChain' tracks the wildcard a marginal query puts into the seed. A
-- step can also make one up: an inverse that only knows part of its result
-- fills the rest with a hole -- @fst@'s inverse answers @(s, ANY)@, a field
-- accessor's the constructor with every other field @ANY@, @isLeft@'s
-- @Left ANY@. A later step that deconstructs the hole back out hands the
-- next one a bare @ANY@: in @fst (0, h == 1.0)@ the observation says nothing
-- about @h == 1.0@, so @=='s@ inverse got @ANY@ as its condition and its
-- @VAnyExcept@ arm survived into the emitted code (task
-- fuzz-unconsumed-vanyexcept-reaches-codegen), and @fst (0, h + 1.0)@ took a
-- density at @ANY@. Both are an unconstrained witness, not an error: a step
-- whose input is a wildcard recovers a wildcard ('passInjectedWildcard'), and
-- the caller's existing wildcard-witness handling (a sink's body factor, a
-- single-use binding's open body, else a refusal) answers it.
--
-- A value that merely HOLDS a hole (@(s, ANY)@) is read safely by a
-- deconstruction, so only a step reading a possibly-bare wildcard is touched.
-- Where the deconstruction provably extracts the hole itself (@snd (s, ANY)@,
-- folded statically by 'foldHoleAccess'), the next step's result is the hole
-- outright, with no runtime test and no trace of the step's own inverse: the
-- @VAnyExcept@ arm of an @==@ handed a certain wildcard is never emitted, at
-- any optimisation level. Chains that introduce no hole are left exactly as
-- they were.
injectedWildcards :: [ADTDecl] -> [HornClause] -> [(ChainName, Bool)]
injectedWildcards adtsDecls = mapMaybe bare . foldl' step []
  where
    bare (n, WildBare certain) = Just (n, certain)
    bare _ = Nothing
    step st c = case c of
      ParameterHornClause _ -> st
      EquivalenceHornClause [p] conc _ _ | Just w <- lookup p st -> (conc, w) : st
      ExprHornClause pre conc info inv ->
        let ins = mapMaybe (`lookup` st) pre
            decl = case info of
              InjFInfo name -> let FPair fwd invs = lookupFPair adtsDecls name
                                   d = if inv == 0 then fwd else invs !! (inv - 1)
                               in Just (foldr (\(old, new) dd -> renameDecl old new dd) d (zip (inputVars d) pre))
              _ -> Nothing
            hole = inv > 0 && maybe False (holdsWildcardConst . body) decl
            holds = [ (p, sh) | p <- pre, Just (WildHolds sh) <- [lookup p st] ]
            out | WildBare True `elem` ins = Just (WildBare True)
                | WildBare False `elem` ins = Just (WildBare False)
                | not (null holds), Just d <- decl, deconstructing d =
                    case foldHoleAccess adtsDecls (substVars holds (body d)) of
                      [Just x] -> classify st x
                      outs | js@(_:_) <- catMaybes outs, all isHoleConst js -> Just (WildBare True)
                           | otherwise -> Just (WildBare False)
                | not (null holds) = Just (WildHolds (maybe (IRVar conc) (substVars holds . body) decl))
                | hole, Just d <- decl = Just (WildHolds (body d))
                | otherwise = Nothing
        in maybe st (\w -> (conc, w) : st) out
      _ -> st
    -- What a deconstruction of a hole-holding value extracted, statically.
    classify st x
      | isHoleConst x = Just (WildBare True)
      | IRVar n <- x = lookup n st
      | unfolded x = Just (WildBare False)
      | holdsWildcardConst x || any (`elem` map fst st) (irVars x) = Just (WildHolds x)
      | otherwise = Nothing
    unfolded x = case x of
      IRDestruct _ _ -> True
      IRApply _ _ -> True
      _ -> False
    irVars x = case x of
      IRVar n -> [n]
      _ -> concatMap irVars (getIRSubExprs x)
    substVars binds = irMap (\e -> case e of IRVar n | Just v <- lookup n binds -> v; _ -> e)
    holdsWildcardConst e = case e of
      IRConst v -> valueHoldsWildcard v
      _ -> any holdsWildcardConst (getIRSubExprs e)
    valueHoldsWildcard v = case v of
      VAny -> True
      VList AnyList -> True
      VList (ListCont x xs) -> valueHoldsWildcard x || valueHoldsWildcard (VList xs)
      VTuple x y -> valueHoldsWildcard x || valueHoldsWildcard y
      VEither (Left x) -> valueHoldsWildcard x
      VEither (Right y) -> valueHoldsWildcard y
      VADT _ fs -> any valueHoldsWildcard fs
      _ -> False

-- | See 'injectedWildcards': a value holding a hole somewhere, with its
-- static shape, or one that may be a bare hole -- certainly so when True.
data WildState = WildHolds IRExpr | WildBare Bool deriving (Eq)

isHoleConst :: IRExpr -> Bool
isHoleConst (IRConst VAny) = True
isHoleConst (IRConst (VList AnyList)) = True
isHoleConst _ = False

-- | Statically fold a deconstruction of a value whose constructor is known
-- (a tuple, cons cell, @Either@ or ADT constructor application, as an
-- injecting inverse builds it) into the extracted component: one outcome per
-- arm of a value an inverse selects by the observation (@isLeft@'s
-- @if b then Left ANY else Right ANY@), Nothing for an arm the deconstruction
-- is not applicable to (its domain guard zeroes that case, so its value is
-- never read). Anything it does not recognise is left as it is.
foldHoleAccess :: [ADTDecl] -> IRExpr -> [Maybe IRExpr]
foldHoleAccess adtsDecls = go
  where
    go e = case e of
      IRDestruct acc x -> concatMap (maybe [Nothing] (destruct acc)) (go x)
      IRApply (IRVar f) x | isField f -> concatMap (maybe [Nothing] (field f)) (go x)
      IRIf _ a b -> go a ++ go b
      _ -> [Just e]
    destruct AcFst (IRConstruct TgTuple [a, _]) = [Just a]
    destruct AcSnd (IRConstruct TgTuple [_, b]) = [Just b]
    destruct AcFst (IRConst (VTuple a _)) = [Just (IRConst a)]
    destruct AcSnd (IRConst (VTuple _ b)) = [Just (IRConst b)]
    destruct AcHead (IRConstruct TgCons [h, _]) = [Just h]
    destruct AcTail (IRConstruct TgCons [_, t]) = [Just t]
    destruct AcFromLeft (IRConst (VEither (Left v))) = [Just (IRConst v)]
    destruct AcFromRight (IRConst (VEither (Right v))) = [Just (IRConst v)]
    destruct AcFromLeft (IRConst (VEither (Right _))) = [Nothing]
    destruct AcFromRight (IRConst (VEither (Left _))) = [Nothing]
    destruct AcFromLeft (IRConstruct TgLeft [v]) = [Just v]
    destruct AcFromRight (IRConstruct TgRight [v]) = [Just v]
    destruct AcFromLeft (IRConstruct TgRight _) = [Nothing]
    destruct AcFromRight (IRConstruct TgLeft _) = [Nothing]
    destruct acc x = [Just (IRDestruct acc x)]
    ctors = [ c | d <- adtsDecls, c <- constructors d ]
    isField f = any (elem f . map fst . snd) ctors
    field f x = case ctorSpine x [] of
      Just (ctor, args)
        | Just fields <- lookup ctor ctors, length args == length fields ->
            case lookup f (zip (map fst fields) [0 ..]) of
              Just i -> [Just (args !! i)]
              Nothing -> [Nothing]
      _ -> [Just (IRApply (IRVar f) x)]
    ctorSpine (IRApply g a) acc = ctorSpine g (a : acc)
    ctorSpine (IRVar c@(h:_)) acc | isUpper h = Just (c, acc)
    ctorSpine _ _ = Nothing

-- | The test that one of a step's inputs is a chain-introduced wildcard
-- ('injectedWildcards'): Nothing for a step that reads none, @Just Nothing@
-- for one that certainly reads one, else the runtime test. A copy (an
-- equivalence) passes the wildcard on by itself and needs no test.
injectedWildcardTest :: [(ChainName, Bool)] -> HornClause -> Maybe (Maybe IRExpr)
injectedWildcardTest wild c = case c of
  ExprHornClause pre _ _ _ -> case [ (p, certain) | p <- pre, Just certain <- [lookup p wild] ] of
    [] -> Nothing
    ps | any snd ps -> Just Nothing
       | otherwise -> Just (Just (foldr1 (IROp OpOr) [IRUnaryOp OpIsAny (IRVar p) | (p, _) <- ps]))
  _ -> Nothing

-- | A step's value with a chain-introduced wildcard input passed on as a
-- wildcard result: the input is unconstrained, so the recovered value is too.
-- The hole is list-shaped where the step's declared result is a list, as
-- 'anyOfType' places it.
passInjectedWildcard :: [ADTDecl] -> [(ChainName, Bool)] -> HornClause -> IRExpr -> IRExpr
passInjectedWildcard adtsDecls wild c e = case injectedWildcardTest wild c of
  Nothing -> e
  Just Nothing -> IRConst hole
  Just (Just t) -> IRIf t (IRConst hole) e
  where
    hole = case c of
      ExprHornClause _ _ (InjFInfo name) inv ->
        let FPair fwd invs = lookupFPair adtsDecls name
            Forall _ _ sig = contract (if inv == 0 then fwd else invs !! (inv - 1))
        in anyOfType (resultType sig)
      _ -> VAny
    resultType (TArrow _ r) = resultType r
    resultType r = r

-- | The clauses of a sorted path the last one's value depends on. A path may
-- hold steps toward other occurrences ('toValuePath' keeps superfluous
-- clauses for the optimizer to drop), which a test about what the value reads
-- must not count.
neededClauses :: [HornClause] -> [HornClause]
neededClauses [] = []
neededClauses cs = filter ((`Set.member` needed) . conclusion) cs
  where
    needed = foldr step (Set.singleton (conclusion (last cs))) cs
    step c acc
      | conclusion c `Set.member` acc = foldr Set.insert acc (premises c)
      | otherwise = acc

-- | Whether a step COMPUTES with a wildcard the chain certainly made up (an
-- arithmetic inverse, say, as against a deconstruction or an @==@ /
-- constructor-test inverse). Its result passes the wildcard on
-- ('passInjectedWildcard'), but the operation it inverts runs forward in the
-- body, on the witness, wherever the caller evaluates the body at it: @h +
-- 1.0@ at @h = ANY@ is a type error at @-O0@, where nothing folds the unread
-- body away. That is exactly a chain reading a wildcard, so the chain says so
-- ('invReadsAny'), and the caller takes its unevaluable-witness route (a
-- single-use binding's open body, else a refusal). Only the certain case is
-- static; a runtime test would have to re-emit the chain, which
-- 'readsAnyChain' exists to avoid.
computesOnCertainWildcard :: [ADTDecl] -> [(ChainName, Bool)] -> HornClause -> Bool
computesOnCertainWildcard adtsDecls wild c = case c of
  ExprHornClause _ _ (InjFInfo name) inv
    | Just Nothing <- injectedWildcardTest wild c ->
        let FPair fwd invs = lookupFPair adtsDecls name
            d = if inv == 0 then fwd else invs !! (inv - 1)
        in not (deconstructing d) && not (hasAnyExceptExpr (body d))
  _ -> False

-- | A step's applicability at a chain-introduced wildcard input: it holds, as
-- it does for a marginal wildcard ('isConstrGuard'). The domain is the
-- concrete value's to be outside of.
passWildApp :: [(ChainName, Bool)] -> HornClause -> IRExpr -> IRExpr
passWildApp _ _ app@(IRConst (VBool True)) = app
passWildApp wild c app = case injectedWildcardTest wild c of
  Nothing -> app
  Just Nothing -> IRConst (VBool True)
  Just (Just t) -> IRIf t (IRConst (VBool True)) app

-- | The rounded value and applicability of each exact integer-quotient step
-- of a chain, for a cumulative query (task cdf-through-discrete-inverse-wrong).
--
-- A CDF query transports a bound, not a point: @seed <= s@. Each step hands
-- the next a bound on its own result, pointing up or down. An integer step
-- @y * a = t@ given @t <= s@ needs @y <= floor(s/a)@ for @a > 0@ and
-- @y >= ceil(s/a)@ for @a < 0@ ('roundedQuotientInverse'); given @t >= s@ it
-- is the other way round. So the rounding is the floor exactly when the bound
-- coming OUT of the step points down, i.e. when the inverse from the seed
-- through this step is increasing -- the sign of the running product of the
-- step derivatives, the prefix of 'derivativeOfPath' ending here. Each factor
-- refers only to names bound earlier in the chain, so the prefix is in scope
-- where the step is bound. The witnessed variable's bound then points the way
-- the whole product does, which is the sign the caller's CDF flip reads.
cumulativeStep :: [ADTDecl] -> [HornClause] -> [HornClause] -> HornClause -> Maybe (IRExpr, IRExpr)
cumulativeStep adtsDecls path jac c = do
  (floorB, ceilB, app) <- roundedClause
  sign <- lookup (conclusion c) (runningDerivs adtsDecls path jac)
  return (IRIf (IROp OpGreaterThan sign (IRConst (VFloat 0))) floorB ceilB, app)
  where
    roundedClause = case c of
      ExprHornClause preVars _ (InjFInfo name) inv | inv > 0 ->
        let FPair _ invInjF = lookupFPair adtsDecls name
            correctInv = invInjF !! (inv - 1)
        in roundedQuotientInverse (foldr (\(old, new) decl -> renameDecl old new decl) correctInv (zip (inputVars correctInv) preVars))
      _ -> Nothing

-- | The derivative of the chain up to each step, by the step's conclusion: its
-- sign says which way a bound points there. Only spine steps
-- ('jacobianClauses') carry the bound; the others compute side operands and
-- contribute no direction.
runningDerivs :: [ADTDecl] -> [HornClause] -> [HornClause] -> [(ChainName, IRExpr)]
runningDerivs adtsDecls path jac = zip (map conclusion path) (scanl1 times (map stepDeriv path))
  where
    times a b | b == IRConst (VFloat 1) = a
              | a == IRConst (VFloat 1) = b
              | otherwise = IROp OpMult a b
    stepDeriv cl
      | cl `elem` jac = derivativeOfHornClause adtsDecls cl
      | otherwise = IRConst (VFloat 1.0)

-- | The value a step divides by to invert a product, where it may be zero:
-- the product, the other factor and the zero of their type. 'Nothing' for any
-- other step and for a factor statically known not to be zero.
possibleZeroDivisor :: [[HornClause]] -> HornClause -> Maybe (ChainName, ChainName, Value)
possibleZeroDivisor clauses c = case c of
  ExprHornClause pres _ (InjFInfo name) inv
    | inv > 0, Just zero <- lookup name [("mult", VFloat 0), ("multI", VInt 0)]
    , Just observed <- spineParent clauses c, [factor] <- filter (/= observed) pres
    , not (nonZero factor) -> Just (observed, factor, zero)
  _ -> Nothing
  where
    nonZero cn = maybe False (/= 0) (staticFloatIn clauses cn) || or [ n /= 0 | n <- constInt cn ]
    constInt cn = [ n | ExprHornClause [] cn' (ConstantInfo (VInt n)) 0 <- concat clauses, cn' `elem` [cn, untag cn] ]

-- | For a step dividing by a factor that may be zero, whether the observed
-- product can be zero: then the observation holds whatever the other factor
-- is, and not for none.
zeroAtPoint :: [[HornClause]] -> HornClause -> Maybe IRExpr
zeroAtPoint clauses c = (\(observed, _, zero) -> meets (IRVar observed) zero) <$> possibleZeroDivisor clauses c
  where
    meets v zero = case zero of
      VFloat _ -> IROp OpApprox v (IRConst (valueToIR zero))
      _ -> IROp OpEq v (IRConst (valueToIR zero))

-- | 'zeroAtPoint' for a bound: whether a product of zero lies within it.
zeroAtBound :: [[HornClause]] -> [ADTDecl] -> [HornClause] -> [HornClause] -> HornClause -> Maybe IRExpr
zeroAtBound clauses adtsDecls path jac c
  | c `notElem` jac = zeroAtPoint clauses c
  | otherwise = within <$> possibleZeroDivisor clauses c
  where
    within (observed, _, zero) =
      let z = IRConst (valueToIR zero)
          notAbove a b = IRUnaryOp OpNot (IROp OpGreaterThan a b)
          upper = notAbove z (IRVar observed)
      in case lookup observed (runningDerivs adtsDecls path jac) of
           Nothing -> upper
           Just sign -> IRIf (IROp OpGreaterThan sign (IRConst (VFloat 0))) upper (notAbove (IRVar observed) z)

-- | A Bool IRExpr, safe to evaluate unconditionally, that is True iff every step
-- of the chain is within its inverse FDecl's applicability domain -- i.e. the
-- chain's value expression ('toLetInBlockWith') would not crash. Mirrors
-- 'wrapInLetInBlockWith's LetIn nesting so that a later step's applicability test
-- (which may reference an earlier step's bound value) is only evaluated once the
-- earlier step is known to be in-domain; a failing step short-circuits to False
-- without ever forcing the unsafe binding that follows it.
--
-- A step reading a chain-introduced wildcard is within its domain
-- ('passWildApp').
--
-- Where a step divides by a zero factor and the product observed is zero too
-- (@zeroMet@, 'zeroAtPoint'), the step is outside its domain because the
-- observation holds for every value, not because it holds for none. Answering
-- False called points on the support impossible, so it answers an error (task
-- zero-coefficient-of-a-draw-makes-support-points-impossible). A caller that
-- can go on without the value asks 'freeChain' first.
guardChain :: (HornClause -> Maybe IRExpr) -> [(ChainName, Bool)] -> [[HornClause]] -> [ADTDecl] -> [HornClause] -> IRExpr
guardChain zeroMet = guardChainWith zeroMet (const Nothing)

-- | 'guardChain' with some steps' value and applicability replaced (Just), as
-- 'cumulativeStep' replaces the rounded ones.
guardChainWith :: (HornClause -> Maybe IRExpr) -> (HornClause -> Maybe (IRExpr, IRExpr)) -> [(ChainName, Bool)] -> [[HornClause]] -> [ADTDecl] -> [HornClause] -> IRExpr
guardChainWith zeroMet override wild clauses adtsDecls = walkChain override wild clauses adtsDecls outside (IRConst (VBool True))
  where
    outside c = case (possibleZeroDivisor clauses c, zeroMet c) of
      (Just (_, factor, zero), Just met) ->
        IRIf (IRIf (isZeroIR factor zero) met (IRConst (VBool False))) singularError (IRConst (VBool False))
      _ -> IRConst (VBool False)

-- | The refusal of a query whose answer hangs on a value a zero factor leaves
-- undetermined.
singularError :: IRExpr
singularError = IRError ("a value is read through a product with a factor that is 0 here, which leaves it undetermined:"
  ++ " the distribution is degenerate at this factor"
  ++ " (task zero-coefficient-of-a-draw-makes-support-points-impossible)")

-- | A guard ('invGuard') as the plain test it is, with, where it can answer
-- 'singularError', the test that it does. The error itself belongs in the
-- probability, not in a condition: the batched backend renders it as a NaN,
-- which is no Boolean.
splitGuard :: IRExpr -> (IRExpr, Maybe IRExpr)
splitGuard g
  | singularError `notElem` universe g = (g, Nothing)
  | otherwise = (plain g, Just (singular g))
  where
    universe e = e : concatMap universe (getIRSubExprs e)
    true = IRConst (VBool True)
    false = IRConst (VBool False)
    ifIR c a b | a == b = a
               | c == false = b
               | otherwise = IRIf c a b
    plain = irMap (\e -> if e == singularError then false else e)
    singular e
      | e == singularError = true
      | singularError `notElem` universe e = false
      | otherwise = case e of
          IRIf c a b -> ifIR (plain c) (singular a) (ifIR (singular c) true (singular b))
          IRLetIn n v b -> IRLetIn n v (singular b)
          IROp OpAnd a b -> ifIR (plain a) (singular b) (ifIR (singular a) (ifIR (plain b) true (singular b)) false)
          _ -> error "splitGuard: the error of a zero factor outside a chain's guard"

isZeroIR :: ChainName -> Value -> IRExpr
isZeroIR cn zero = IROp OpEq (IRVar cn) (IRConst (valueToIR zero))

-- | A Bool IRExpr, safe to evaluate unconditionally, that is True iff the
-- chain stops at a step of its spine dividing by a zero factor, every step
-- before it being within its domain, and @zeroMet@ holds there: the variable
-- is not constrained by the observation the chain starts from.
freeChain :: (HornClause -> Maybe IRExpr) -> Maybe [HornClause] -> (HornClause -> Maybe (IRExpr, IRExpr)) -> [(ChainName, Bool)] -> [[HornClause]] -> [ADTDecl] -> [HornClause] -> IRExpr
freeChain zeroMet spine override wild clauses adtsDecls path
  | null upToLast = IRConst (VBool False)
  | otherwise = pruneDeadLetIns (walkChain override wild clauses adtsDecls outside (IRConst (VBool False)) upToLast)
  where
    onSpine c = maybe False (c `elem`) spine
    divides c = if onSpine c then possibleZeroDivisor clauses c else Nothing
    upToLast = reverse (dropWhile (isNothing . divides) (reverse path))
    outside c = case (divides c, zeroMet c) of
      (Just (_, factor, zero), Just met) -> IRIf (isZeroIR factor zero) met (IRConst (VBool False))
      _ -> IRConst (VBool False)

-- | A value of a scalar type, for a variable 'invFree' leaves unconstrained.
anyScalar :: [(RType, IRExpr)]
anyScalar = [(TFloat, IRConst (VFloat 0.5)), (TInt, IRConst (VInt 1))]

-- | The steps of a chain bound one inside the other, each only where it is
-- within its domain. @outside@ says what is answered where it is not, @atEnd@
-- what is answered where every step is.
walkChain :: (HornClause -> Maybe (IRExpr, IRExpr)) -> [(ChainName, Bool)] -> [[HornClause]] -> [ADTDecl]
          -> (HornClause -> IRExpr) -> IRExpr -> [HornClause] -> IRExpr
walkChain override wild clauses adtsDecls outside atEnd = go
  where
    go [] = atEnd
    go (ParameterHornClause _ : cs) = go cs
    go (c : cs) =
      let (val0, app0) = fromMaybe (hornClauseToIRExpr clauses adtsDecls c, clauseApplicability adtsDecls c) (override c)
          val = passInjectedWildcard adtsDecls wild c val0
          rest = IRLetIn (conclusion c) val (go cs)
      in case passWildApp wild c app0 of
        IRConst (VBool True) -> rest
        appTest -> IRIf appTest rest (outside c)

-- | A Bool IRExpr, safe to evaluate unconditionally, that is True iff some step
-- of the chain would read a marginal wildcard ('VAny') as an operand. An
-- inverse step's arithmetic and its deconstructions are both undefined there
-- -- @Minus (VAny, 3.0)@, @Fst VAny@ -- and the interpreter and the typed
-- backends answer a raw type error rather than the engine's refusal, so the
-- caller must test this BEFORE evaluating the value expression
-- (task fc-inverse-refuses-on-any-input).
--
-- A query's wildcard only ever enters at the seed and only ever travels along the
-- chain's *deconstructing* steps: an arithmetic step handed one does not
-- produce a wildcard, it dies, and by then this test has already answered True.
-- So the carriers -- the chain names whose runtime value can be a wildcard --
-- are the seed plus what the deconstructions reach from it, and each of them
-- has a direct accessor expression on the seed. That is what keeps this test
-- cheap: it never re-emits the chain's let-in block (which would double the
-- inverse at every nesting level of a let chain), only a handful of @isAny@
-- tests over accessor paths.
--
-- A wildcard a step makes up mid-chain (@fst@'s inverse answering
-- @(s, ANY)@) is not the query's; 'injectedWildcards' tracks those, and
-- 'toValueExpr' folds the certain ones into this test.
--
-- Nested like 'guardChain', for the same reason and with the same shape: a
-- step's premises are only inspected once every earlier step is known to be
-- in-domain, and a step that is out of its domain short-circuits to False
-- rather than True -- such a chain read no wildcard, and zeroing it is
-- 'guardChain's job, not this test's to refuse over.
--
-- What stays False here is a wildcard merely *copied* out of the chain, by an
-- equivalence step or as the final value: that is the *sink* case, decided at
-- the call site by testing the recovered value itself.
readsAnyChain :: [[HornClause]] -> [ADTDecl] -> [HornClause] -> IRExpr
readsAnyChain _ adtsDecls = go []
  where
    go _ [] = IRConst (VBool False)
    go carriers (c:cs) = foldr anyTest (afterTests carriers c cs) (readHits carriers c)
    anyTest e acc = IRIf (IRUnaryOp OpIsAny e) (IRConst (VBool True)) acc
    -- The carrier-valued premises this step computes with, in premise order.
    readHits carriers (ExprHornClause pre _ (InjFInfo _) _) = mapMaybe (`lookup` carriers) pre
    readHits _        _                                     = []
    afterTests carriers c cs = case c of
      -- The seed: the observation itself, which is what a marginal query puts
      -- a wildcard into.
      ParameterHornClause conc -> go ((conc, IRVar conc) : carriers) cs
      -- A copy, not a computation.
      EquivalenceHornClause [p] conc _ _
        | Just e <- lookup p carriers -> go ((conc, e) : carriers) cs
      _ | Just (inVar, bodyE, appE) <- deconstructionDecl adtsDecls c
        , Just src <- lookup inVar carriers ->
            let sub  = irMap (\e -> case e of IRVar n | n == inVar -> src; _ -> e)
                rest = go ((conclusion c, sub bodyE) : carriers) cs
            in case sub appE of
                 IRConst (VBool True) -> rest
                 appTest              -> IRIf appTest rest (IRConst (VBool False))
      _ -> go carriers cs

-- | The single-input FDecl a Horn clause invokes when that FDecl @deconstructing@s
-- its input -- @(input variable, body, applicability)@, all in the clause's own
-- premise names. These are the steps a wildcard survives (see 'readsAnyChain'):
-- @fst@/@snd@, @fromLeft@/@fromRight@, an ADT field accessor. Every other step
-- computes, and is handed the wildcard rather than passing it on.
deconstructionDecl :: [ADTDecl] -> HornClause -> Maybe (ChainName, IRExpr, IRExpr)
deconstructionDecl adtsDecls (ExprHornClause preVars _ (InjFInfo name) inv) =
  let FPair fwd invs = lookupFPair adtsDecls name
      decl           = if inv == 0 then fwd else invs !! (inv - 1)
      renamed        = foldr (\(old, new) d -> renameDecl old new d) decl (zip (inputVars decl) preVars)
  in case (deconstructing decl, inputVars renamed) of
       (True, [inVar]) -> Just (inVar, body renamed, applicability renamed)
       _               -> Nothing
deconstructionDecl _ _ = Nothing

-- | The applicability test of the inverse FDecl a Horn clause invokes (renamed
-- to the clause's own premise variables), or an unconditional True for clauses
-- that carry no domain restriction (constants, equivalences, forward InjF
-- applications, parameters).
clauseApplicability :: [ADTDecl] -> HornClause -> IRExpr
clauseApplicability adtsDecls (ExprHornClause preVars _ (InjFInfo name) inv) | inv > 0 =
  let FPair _ invInjF = lookupFPair adtsDecls name
      correctInv = invInjF !! (inv - 1)
      renamedF = foldr (\(old, new) decl -> renameDecl old new decl) correctInv (zip (inputVars correctInv) preVars)
  in applicability renamedF
clauseApplicability _ _ = IRConst (VBool True)

-- The clause-path core of 'toValueExpr': the topologically sorted, fulfilled
-- clauses up to (and including) the one concluding @startCN@, or Nothing when
-- forward chaining never derives it.
--
-- Partially applied to the clause set and the parameters, it solves and sorts
-- once: a caller asking about several occurrences under one seed maps the
-- partial application over them, rather than re-solving the whole clause set
-- per occurrence.
toValuePath :: [[HornClause]] -> [HornClause] -> ChainName -> Maybe [HornClause]
toValuePath clauses paramClauses = \startCN ->
  case Map.lookup startCN concluding of
    -- Throw away superfluous clauses. Do this by sorting them by requirement
    -- and throwing away clauses after the clause that inferes the bound variable
    -- Also guarantees that the later generated letIns are in the correct order
    -- This may still contain some superflous clauses, but they can easily be detected by an optimizer
    Just concludingClause -> Just (cutList sortedClauses concludingClause)
    Nothing -> Nothing
  where
    augmentedClauseSet = map (:[]) paramClauses ++ clauses
    -- Solve the set of Horn clauses for clauses which are fulfilled
    solvedClauses = solveHCSet augmentedClauseSet
    sortedClauses = topSortDAGKeyed conclusion premises solvedClauses
    -- 'findConcludingHornClause' (the first clause concluding a name),
    -- indexed once for every start the partial application is asked about.
    concluding = Map.fromListWith (\_later earlier -> earlier) [ (conclusion c, c) | c <- solvedClauses ]

-- | Whether the inverse chain seed→occurrence is monotone increasing or
-- decreasing, statically.
data Monotonicity = MonInc | MonDec deriving (Eq, Show)

-- | Like 'toSeededInvExpr', but for transporting an *interval* constraint
-- instead of a point: returns the inverse g (free variable @seedCN@) together
-- with a static monotonicity certificate. g monotone means g maps intervals to
-- intervals, with the endpoints swapped iff 'MonDec' — so
-- @seed ∈ [lo,hi] ⟺ occ ∈ [g lo, g hi]@ (resp. @[g hi, g lo]@). No Jacobian is
-- returned: interval mass needs no change-of-variables correction. Nothing when
-- there is no path or when a step on the value-carrying spine has no statically
-- known direction (e.g. multiplication by a non-literal operand) or is not a
-- scalar monotone float function at all.
--
-- Each spine step's input is first clamped into that step's forward
-- 'injFImage' ('clampToImage'), so an endpoint the forward function can never
-- produce is moved onto the image's boundary before the (partial) inverse
-- sees it, instead of being laundered into NaN and thence a silent zero mass
-- (task set-witness-interval-partial-inverse). Doing it per step, on the
-- step's own input, is what makes nested chains right: in @exp (exp x) > 0.5@
-- the outer step maps the bound to @log 0.5 < 0@, which the inner @exp@ can
-- never produce, so the inner step clamps it to 0 and answers @-inf@.
toSeededMonotoneInvExpr :: FCData -> [ADTDecl] -> ChainName -> ChainName -> Maybe (IRExpr, Monotonicity)
toSeededMonotoneInvExpr fcData adtsDecls seedCN occCN = do
  let clauses = hornClauses fcData
  path <- toValuePath clauses [ParameterHornClause seedCN] occCN
  spine <- chainSpine fcData path seedCN occCN
  dirs <- mapM (stepMonotonicity fcData) spine
  let dir = if odd (length (filter (== MonDec) dirs)) then MonDec else MonInc
  let clampInput c e
        | c `elem` spine
        , ExprHornClause _ _ (InjFInfo name) inv <- c, inv > 0
        , Just parent <- spineParent (hornClauses fcData) c
        = substVar parent (clampToImage (injFImage name) (IRVar parent)) e
        | otherwise = e
  return (toLetInBlockWith clampInput clauses adtsDecls path, dir)
  where
    -- Every occurrence of the step's value-carrying premise inside the step's
    -- own inverse body. Not capture-avoiding: chain names are globally unique
    -- and an inverse FDecl body binds nothing.
    substVar n val = irMap (\e -> case e of { IRVar n' | n' == n -> val; _ -> e })

-- | The image of a monotone spine step's forward function in its
-- value-carrying argument -- the observed values that step can produce at
-- all. 'Nothing' on a side means unbounded there. Read next to
-- 'stepMonotonicity': an entry there whose inverse is partial needs an entry
-- here too, or an interval endpoint outside the image reaches the inverse
-- and comes back NaN.
data Image = Image { imageLo :: Maybe Double, imageHi :: Maybe Double }
  deriving (Eq, Show)

fullImage :: Image
fullImage = Image Nothing Nothing

-- | Per-InjF image table, keyed like 'stepMonotonicity'. Only @exp@ has a
-- proper sub-image today; every other monotone step in that table is onto
-- the reals (@log@ has a partial DOMAIN, not a partial image -- its inverse
-- @exp@ is total). The plan-guided engine's 'planPeelSlice' reads the same
-- table, so the two transports agree.
injFImage :: String -> Image
injFImage "exp" = Image (Just 0) Nothing
injFImage _     = fullImage

-- | Move a bound into the image before handing it to the step's inverse:
-- @max lo (min hi b)@, spelled with 'IRIf' since the IR has no float min/max
-- on every backend. A finite endpoint outside the image lands on the image's
-- boundary, which the inverse maps to the argument's own infinity (for
-- @exp@, @0 |-> log 0 = -inf@) -- exactly the preimage's endpoint; an
-- interval lying wholly outside the image collapses onto that boundary point
-- and so measures zero. Infinite bounds never reach this (the callers pass
-- them through untouched), which is right because the one entry with a
-- proper sub-image, @exp@, is continuous and strictly monotone on the whole
-- real line, so its image is open and its boundary IS the argument's
-- infinity -- an entry that attained its image boundary at a finite argument
-- would need the callers to clamp infinite bounds too. Identity on a full
-- image.
clampToImage :: Image -> IRExpr -> IRExpr
clampToImage (Image lo hi) b = clampLo lo (clampHi hi b)
  where
    clampLo Nothing e  = e
    clampLo (Just l) e = let c = IRConst (VFloat l) in IRIf (IROp OpLessThan e c) c e
    clampHi Nothing e  = e
    clampHi (Just h) e = let c = IRConst (VFloat h) in IRIf (IROp OpGreaterThan e c) c e

-- | The point-transport counterpart of 'clampToImage': Bool guards that hold
-- iff an observed POINT lies inside the image. A point outside it is not
-- moved but impossible (the world carrying it measures zero, and the
-- inverse is never evaluated on it). The tests are strict, which is exact
-- for @exp@'s open image and immaterial at the boundary of a closed one --
-- a single point of a continuous observation carries no mass.
-- Empty on a full image.
imageGuards :: Image -> IRExpr -> [IRExpr]
imageGuards (Image lo hi) b =
     [IROp OpGreaterThan b (IRConst (VFloat l)) | Just l <- [lo]]
  ++ [IROp OpLessThan b (IRConst (VFloat h))    | Just h <- [hi]]

-- The value-carrying spine of an inversion path: walking from the occurrence
-- back towards the seed, at each step the clause concluding the current node
-- and then its "parent" premise — the one holding the observed value flowing
-- down. Side computations (deriving the other operands) are not on the spine
-- and cannot affect monotonicity. Nothing when a spine step's parent cannot be
-- identified.
chainSpine :: FCData -> [HornClause] -> ChainName -> ChainName -> Maybe [HornClause]
chainSpine fcData path seedCN = spineFrom (hornClauses fcData) path [seedCN]

-- | 'chainSpine' over a bare clause set, stopping at any of the given seeds
-- (or at a self-sufficient start: a parameter, an anchor, a premise-free
-- clause such as a constant).
spineFrom :: [[HornClause]] -> [HornClause] -> [ChainName] -> ChainName -> Maybe [HornClause]
spineFrom groups path seeds = go
  where
    go cn
      | cn `elem` seeds = Just []
      | otherwise = case findConcludingHornClause path cn of
          Nothing -> Just []  -- reached a self-sufficient start (parameter/anchor)
          Just (ParameterHornClause _) -> Just []
          Just c | null (premises c) -> Just []
          Just c  -> do
            parent <- spineParent groups c
            rest <- go parent
            return (c : rest)

-- The premise of a clause that carries the observed value. For an equivalence
-- it is the single premise; for an InjF inverse it is the conclusion of the
-- clause group's forward sibling (the node the inverted function computed) —
-- premise ORDER is not a reliable indicator, the forward output sits at
-- different positions in different inverse FDecls.
spineParent :: [[HornClause]] -> HornClause -> Maybe ChainName
spineParent _ (EquivalenceHornClause [p] _ _ _) = Just p
spineParent _ (ExprHornClause [p] _ _ _) = Just p
spineParent groups c@(ExprHornClause pres _ (InjFInfo _) inv) | inv > 0 = do
  grp <- find (c `elem`) groups
  fwd <- find (\cl -> isExprHornClause cl && inversion cl == 0) grp
  let parent = conclusion fwd
  if parent `elem` pres then Just parent else Nothing
spineParent _ _ = Nothing

-- Static monotonicity of one spine step, in its value-carrying argument.
-- Conservative: any InjF without an entry here fails the whole transport.
stepMonotonicity :: FCData -> HornClause -> Maybe Monotonicity
stepMonotonicity _ (EquivalenceHornClause {}) = Just MonInc
stepMonotonicity fcData c@(ExprHornClause pres _ (InjFInfo name) inv) | inv > 0 =
  case name of
    "plus"   -> Just MonInc   -- subtract the other operand
    "double" -> Just MonInc
    "exp"    -> Just MonInc   -- inverse is log
    "log"    -> Just MonInc   -- inverse is exp
    "neg"    -> Just MonDec
    "mult"   -> do
      -- divide by the other operand: direction is the sign of that operand,
      -- known statically only when it is a closed constant expression (a
      -- literal, or @0.0 - 2.0@, or the @recip 2.0@ that @x / 2.0@ parses
      -- to; 'staticFloat'). Task piecewise-nonmonotone-transform-no-cdf.
      parent <- spineParent (hornClauses fcData) c
      case filter (/= parent) pres of
        [other] -> case staticFloat fcData other of
          Just f
            | f > 0 -> Just MonInc
            | f < 0 -> Just MonDec
          _ -> Nothing
        _ -> Nothing
    -- The Int variants of the same steps (see 'resolveInjF'). Not @multI@:
    -- its inverse is exact division, which no interval endpoint survives.
    "plusI"  -> Just MonInc
    "negI"   -> Just MonDec
    _ -> Nothing
stepMonotonicity _ _ = Nothing

-- | The value of a closed constant Float expression, folded through the
-- forward clauses that compute it: a literal, or literals combined by @neg@,
-- @plus@, @mult@ and @recip@ (@0.0 - 2.0@ is @plus 0.0 (neg 2.0)@, @x / c@ is
-- @mult x (recip c)@). Nothing for anything else, including a non-finite
-- result. A tagged chain name (a node of a copied body) is read off its
-- own clauses where the copy has them and off the untagged node's otherwise.
staticFloat :: FCData -> ChainName -> Maybe Double
staticFloat = staticFloatIn . hornClauses

staticFloatIn :: [[HornClause]] -> ChainName -> Maybe Double
staticFloatIn clauses = go (8 :: Int)
  where
    allClauses = concat clauses
    forward cn = find (\hc -> conclusion hc == cn && isExprHornClause hc && inversion hc == 0) allClauses
    go 0 _ = Nothing
    go depth cn = do
      hc <- forward cn <|> forward (untag cn)
      v <- case (exprInfo hc, premises hc) of
        (ConstantInfo (VFloat f), []) -> Just f
        (InjFInfo "neg", [a])         -> negate <$> go (depth - 1) a
        (InjFInfo "recip", [a])       -> recip <$> go (depth - 1) a
        (InjFInfo "plus", [a, b])     -> (+) <$> go (depth - 1) a <*> go (depth - 1) b
        (InjFInfo "mult", [a, b])     -> (*) <$> go (depth - 1) a <*> go (depth - 1) b
        _ -> Nothing
      if isNaN v || isInfinite v then Nothing else Just v

-- Takes a chain name of a point in the AST and finds the lambda, this point is equivalent to.
-- Also return the uniquely identifying tag if the lambda is tagged
findEquivalentExpression :: FCData -> ChainName -> Maybe (ChainName, ExprInfo, String)
findEquivalentExpression fcData startCN = go [startCN] startCN
  where
    go visited cn = case Map.lookup cn (chainNameInfo fcData) of
      Nothing -> error $ "Could not find chainName in FCData " ++ cn
      Just x | isFinalExpr x -> Just (cn, x, "")
      Just _ -> do
        let origClauses = Map.findWithDefault [] cn (fcEquivByConclusion fcData)
        case [hc | hc@EquivalenceHornClause{inversion = 1} <- origClauses] of
          [EquivalenceHornClause [pre] _ _ _] ->
            let next = untag pre in
            if next `elem` visited
              then Nothing  -- cycle detected; no valid lambda found along this chain
              else do
                (resCN, resInfo, _) <- go (next : visited) next
                return (resCN, resInfo, getTag pre)
          _ -> Nothing
    isFinalExpr (ApplyInfo _ _) = False
    isFinalExpr (VarInfo _) = False
    isFinalExpr _ = True

-- | The argument a variable occurrence is bound to, by the equivalence
-- clause an application gave it ('associateVariable'): for the occurrence
-- @cn@ of a parameter (tagged with its invocation where the body was copied
-- per call), the chain name of the argument that invocation passed, itself
-- tagged where the call sits in another copied body. 'Nothing' for a name no
-- application binds (a top-level function, a lambda-in-place parameter not
-- yet related).
boundArgument :: FCData -> ChainName -> Maybe ChainName
boundArgument fcData cn =
  case [ pre | EquivalenceHornClause [pre] _ (VariableEquivalence _) 1
                 <- Map.findWithDefault [] cn (fcEquivByConclusion fcData) ] of
    [pre] -> Just pre
    _ -> Nothing

-- Build the 'lambdaVarOccurrences' map for a whole program: every Lambda node
-- paired with the (shadowing-aware) occurrences of its bound variable in its
-- own body. Empty for a dead binding — the caller decides; 'inversionSetup'
-- answers Nothing there.
progToLambdaVarOccurrences :: Program -> [(ChainName, [ChainName])]
progToLambdaVarOccurrences Program{functions=fs} = concatMap (go . snd) fs
  where
    go e@(Expr TypeInfo{chainName=cn} (Lambda n bodyExpr)) =
      (cn, varOccurrences n bodyExpr) : concatMap go (getSubExprs e)
    go e = concatMap go (getSubExprs e)
    varOccurrences n (Expr TypeInfo{chainName=cn} (Var m)) | m == n = [cn]
    varOccurrences n (Expr _ (Lambda m _)) | m == n = []  -- shadowed; don't descend
    varOccurrences n e = concatMap (varOccurrences n) (getSubExprs e)

-- | Every alias in a program ('fcAliasOccurrences'): the chain name of the
-- value's variable read (seen through @fst@/@snd@ of a literal pair), paired
-- with the occurrences of the alias in the @let@'s body (shadowing-aware, as
-- 'progToLambdaVarOccurrences').
progToAliasOccurrences :: Program -> [(ChainName, [ChainName])]
progToAliasOccurrences prog@Program{functions=fs} = concatMap (go . snd) fs
  where
    occsOf = Map.fromList (progToLambdaVarOccurrences prog)
    go e@(Expr _ (Apply (Expr lamTI (Lambda _ _)) v))
      | Just readCN <- aliasedRead v, not (isArrow (rType (getTypeInfo v))) =
          (readCN, Map.findWithDefault [] (chainName lamTI) occsOf) : concatMap go (getSubExprs e)
    go e = concatMap go (getSubExprs e)
    -- The variable read a value is, also behind projections of a literal
    -- pair (@fst (t, 0.0)@ is @t@, the pair-fst spelling of an alias).
    aliasedRead (Expr ti (Var _)) = Just (chainName ti)
    aliasedRead (Expr _ (InjF (Named "fst") [Expr _ (InjF (Named "TCons") [a, _])])) = aliasedRead a
    aliasedRead (Expr _ (InjF (Named "snd") [Expr _ (InjF (Named "TCons") [_, b])])) = aliasedRead b
    aliasedRead _ = Nothing
    isArrow (TArrow _ _) = True
    isArrow _ = False

-- | The occurrences a variable's point inverse is solved for: its own,
-- with each read that is only the value of an alias (@draw t2 = t in (fst
-- t2, snd t2)@) replaced by the alias's occurrences, transitively. Forward
-- chaining reaches the read through any one of them, and the first path
-- found knows one field (@(s, ANY)@); recovered from every occurrence, the
-- fields merge ('mergeExpr') as they do without the alias (task
-- alias-of-tuple-component-before-helper-call-plus-vany-type-error). An
-- alias that is never read keeps the read itself.
witnessOccurrences :: FCData -> [ChainName] -> [ChainName]
witnessOccurrences fcData = concatMap (expand Set.empty)
  where
    expand seen o = case Map.lookup o (fcAliasOccurrences fcData) of
      Just inner@(_ : _) | not (o `Set.member` seen) -> concatMap (expand (Set.insert o seen)) inner
      _ -> [o]

-- Strip the expression of all wrapping lambdas. Return the chain name of the resulting expression and all names of the bound variables stripped away
unwrapLambdas :: FCData -> ChainName -> (ChainName, [String])
unwrapLambdas fcData cn = case Map.lookup cn (chainNameInfo fcData) of
  Just (LambdaInfo name bodyName) ->
    let (lCN, names) = unwrapLambdas fcData bodyName in (lCN, name:names)
  Just _ -> (cn, [])
  Nothing -> error ("unwrapLambdas: no chain name '" ++ cn ++ "' in FCData")

-- This takes a list of value expressions and merges then such that in tuple constructions a existing value overwrites an ANY.
-- If two paths provide information for the same part of the tuple, we discard the second, because the should be semantically equal and therefor redundant
-- We also assume that the different paths do not have conflicting LetIns
-- The covariance factors are multiplied only in the two disjoint-tuple-slot
-- merges below (each path fills one component, the other ANY). Disjoint
-- components are independent coordinates, so the Jacobian is block-diagonal and
-- its determinant IS that product — the correct Gramian for this shape. Any other
-- merge takes the first path's covariance (semantically-equal values, one
-- Jacobian), never a product. Proven sound by investigation
-- forward-chaining-math-correctness.
-- The first three arguments are purely diagnostic context for the failure case below:
-- the name of the variable being witnessed, the chain name of the lambda being inverted,
-- and the candidate occurrences (chain names) that were attempted and yielded no path.
mergeExpr :: String -> ChainName -> [ChainName] -> [InvChain] -> InvChain
mergeExpr varName lambdaCN candidateCNs [] = error $ unlines
  [ "Forward chaining failed to find a solution: no inversion path could be constructed for variable \"" ++ varName ++ "\""
  , "while inverting the function bound at chain name " ++ lambdaCN ++ "."
  , "Candidate occurrences that were tried and could not be witnessed: " ++ show candidateCNs
  , "This usually means the function is not algebraically invertible in this variable (e.g. it is"
  , "many-to-one, like a count/sum of conditional contributions) and the program shape did not"
  , "qualify for enumeration-based inference instead (the isConditional + toIREnumerate path in the"
  , "IRCompiler). See docs/forward-chaining-recursion-constraint.md for the failure analysis."
  ]
mergeExpr _ _ _ [x] = x
-- A read through a product that may have a zero factor ('invFree') does not
-- give the value there. Another read that never divides by zero does.
mergeExpr _ _ _ (c : cs)
  | invFree c /= IRConst (VBool False), all (knowsAll . chainKnowledge []) (c : cs)
  , sure : _ <- filter (isNothing . snd . splitGuard . invGuard) cs =
      let free = IRIf (invReadsAny c) (IRConst (VBool False)) (invFree c)
          pick field = IRIf free (field sure) (field c)
      in pointChain (pick invValue) (pick invCoV) (derivsByArm (IRIf free) (invDerivs sure) (invDerivs c)) (pick invGuard) (pick invReadsAny) (pick invDomain)
mergeExpr _ _ _ chains
  | not (any (conditional . invValue) chains) = uniteChains True chains
  -- Total reads ('conditional') may know the same, or one of them what another does and
  -- more. A slot the query leaves open then hides nothing the others do not say: the
  -- chains without the one that reads it.
  | otherwise = foldr (\c rest -> choose (invReadsAny c) rest c) (last candidates) (init candidates)
  where
    indexed = zip [0 :: Int ..] (map exposeConstruct chains)
    pairs = [ (i, j, k) | (i, a) <- indexed, (j, b) <- indexed, i < j, invValue a /= invValue b
                        , holdsHole (invValue a), holdsHole (invValue b)
                        , Just (_, _, k) <- [uniteWitnesses [] (invValue a) (invValue b)] ]
    spare = Set.fromList (concat [ case k of { Same -> [i, j]; FirstOnly -> [i]; SecondOnly -> [j]; BothSides -> [] } | (i, j, k) <- pairs ])
    candidates = merged chains : filter (not . hasAnyExceptExpr . invValue) [ merged [ c | (j, c) <- indexed, j /= i ] | i <- Set.toList spare ]
    -- An @ANY@ inside the slot (@Just ANY@) is not seen by 'invReadsAny'. The chains
    -- merged the other way round prefer the last read, which may not hold it.
    merged cs
      | null [ () | (_, _, Same) <- pairs ] || sameValue = forwards
      | otherwise = choose (pruneDeadLetIns (foldr (uncurry IRLetIn) (openAt v) outermostFirst)) backwards forwards
      where forwards | hasAnyExceptExpr (invValue united), not (hasAnyExceptExpr (invValue apart)) = apart
                     | otherwise = united
            united = uniteChains True cs
            -- An "any value but this one" is no point, and a merge that holds one is
            -- declined. Not looking through the @if@s may leave it out.
            apart = uniteChains False cs
            backwards = uniteChains True (reverse cs)
            (outermostFirst, v) = splitPrefix (invValue forwards)
            sameValue = v == snd (splitPrefix (invValue backwards))
    choose c a b = let pick field = IRIf c (field a) (field b)
                   in pointChain (pick invValue) (pick invCoV) (derivsByArm (IRIf c) (invDerivs a) (invDerivs b)) (pick invGuard) (pick invReadsAny) (pick invDomain)

-- | The chains merged pair by pair ('mergeExpr2'), whichever of them a query leaves open.
-- The flag allows looking through the @if@s of a witness ('uniteWitnesses').
uniteChains :: Bool -> [InvChain] -> InvChain
uniteChains uniting = foldr1 (\x rest -> let m = mergeExpr2 uniting id (exposeConstruct x) (exposeConstruct rest)
                                         in pointChain (invValue m) (invCoV m) (invDerivs m) (invGuard m) (invReadsAny m) (invDomain m))

-- | Make a chain's value syntactically the construction it is, so 'mergeExpr2' can
-- merge it field by field. An occurrence read through a wrapper the chain
-- inverts structurally -- @fst (e, 0.0)@ recovers @e@ as the first field of
-- the let-bound @(e', ANY)@ -- ends in a projection of a let-bound tuple, or
-- in a variable bound to one, not in the tuple itself. 'mergeExpr2' then
-- treated it as an opaque whole value and kept it over the sibling path's
-- @(ANY, b)@: the field the sibling constrained went unobserved (task
-- fst-of-pair-wrapper-loses-structured-draw-constraint). The let prefix
-- stays; only the body is resolved, and only to a construction (whose
-- fields are the same let-bound variables, so nothing is recomputed).
exposeConstruct :: InvChain -> InvChain
exposeConstruct c = c{invValue = exposeConstructIR (invValue c)}

-- | 'exposeConstruct' on a bare witness expression: the body under the let
-- prefix, when it resolves to a construction -- through variables the prefix
-- binds, projections ('AcFst', 'AcSnd', 'AcHead', ..) of a
-- matching construction, and an @if@ whose arms both resolve -- becomes that
-- construction, recursively in its fields. A projection selects the field
-- as it is when that field resolves no further. Anything else is left as it
-- is. Also used by IRCompiler's set-witness merge ('mergeWitnessValue').
exposeConstructIR :: IRExpr -> IRExpr
exposeConstructIR = go Map.empty
  where
    go env (IRLetIn n v b) = IRLetIn n v (go (Map.insert n v env) b)
    go env e = fromMaybe e (resolve env e)
    -- Terminates without a depth bound: every step is structural except a
    -- variable's dereference, which drops that name from the environment.
    resolve env e = case e of
      IRConstruct t fs -> Just (IRConstruct t (map (\f -> fromMaybe f (resolve env f)) fs))
      IRIf c a b -> IRIf c <$> arm a <*> arm b
      IRLetIn n v b -> IRLetIn n v <$> resolve (Map.insert n v env) b
      IRVar n -> Map.lookup n env >>= resolve (Map.delete n env)
      IRDestruct AcFst t -> field TgTuple 0 t
      IRDestruct AcSnd t -> field TgTuple 1 t
      IRDestruct AcFromLeft t -> field TgLeft 0 t
      IRDestruct AcFromRight t -> field TgRight 0 t
      IRDestruct AcHead t -> field TgCons 0 t
      IRDestruct AcTail t -> field TgCons 1 t
      IRApply _ _ | Just (build, _, fs) <- constructionIR e -> Just (build (map (\f -> fromMaybe f (resolve env f)) fs))
      _ -> Nothing
      where
        arm x@(IRConst _) = Just x
        arm x | Just (_, _, []) <- constructionIR x = Just x
        arm x = resolve env x
        field tag i t = builtBy (fromMaybe (named env t) (resolve env t))
          where
            builtBy v = case v of
              -- An arm built by another constructor is not read.
              IRIf _ a b -> case (constructionIR a, constructionIR b) of
                (Just _, Just (_, c, _)) | c /= show tag -> builtBy a
                (Just (_, c, _), Just _) | c /= show tag -> builtBy b
                _ -> Nothing
              _ | Just (_, c, fs) <- constructionIR v, c == show tag -> Just (fs !! i)
                | otherwise -> Nothing
        named vars v = case v of
          IRVar n | Just d <- Map.lookup n vars -> named (Map.delete n vars) d
          _ -> v

-- The wildcard test merges by disjunction wherever the guards merge by
-- conjunction: a merged value is built out of both paths, so either path
-- reading a wildcard makes the merged value unevaluable. The flag allows 'uniteWitnesses'.
mergeExpr2 :: Bool -> (IRExpr -> IRExpr) -> InvChain -> InvChain -> InvChain
mergeExpr2 uniting bindings c1@InvChain{invValue = IRLetIn n v bodyExpr1} c2 = mergeExpr2 uniting (bindings . IRLetIn n v) c1{invValue = bodyExpr1} c2
mergeExpr2 uniting bindings c1 c2@InvChain{invValue = IRLetIn n v bodyExpr2} = mergeExpr2 uniting (bindings . IRLetIn n v) c1 c2{invValue = bodyExpr2}
mergeExpr2 _ bindings (InvChain (IRConstruct TgTuple [IRConst VAny, b]) cov1 ds1 g1 ra1 _ _ _ _ dom1) (InvChain (IRConstruct TgTuple [a, IRConst VAny]) cov2 ds2 g2 ra2 _ _ _ _ dom2) = pointChain (bindings $ IRConstruct TgTuple [a, b]) (IROp OpMult cov1 cov2) (joinDerivs ds1 ds2) (IROp OpAnd g1 g2) (IROp OpOr ra1 ra2) (IROp OpAnd dom1 dom2)
mergeExpr2 _ bindings (InvChain (IRConstruct TgTuple [a, IRConst VAny]) cov1 ds1 g1 ra1 _ _ _ _ dom1) (InvChain (IRConstruct TgTuple [IRConst VAny, b]) cov2 ds2 g2 ra2 _ _ _ _ dom2) = pointChain (bindings $ IRConstruct TgTuple [a, b]) (IROp OpMult cov1 cov2) (joinDerivs ds1 ds2) (IROp OpAnd g1 g2) (IROp OpOr ra1 ra2) (IROp OpAnd dom1 dom2)
-- The same, field by field, for a user-ADT constructor: one path knows the
-- constructor only (@isDCons ds@ inverts to @DCons ANY ANY@), another a field
-- of it (@dig ds * 3 == 21@ to @DCons 7 ANY@). Taking the first, as below,
-- dropped the field: the observation was answered as P(DCons), with the
-- digit never constrained (a silent wrong result once that inverse compiled,
-- fuzz-admission-oracle-bugs item 9). Fields a path leaves ANY carry no
-- coordinate, so the Jacobian is the product as for the tuple slots.
mergeExpr2 _ bindings (InvChain e1 cov1 ds1 g1 ra1 _ _ _ _ dom1) (InvChain e2 cov2 ds2 g2 ra2 _ _ _ _ dom2)
  | Just (c1, fs1) <- constructorSpine e1, Just (c2, fs2) <- constructorSpine e2
  , c1 == c2, length fs1 == length fs2
  , and (zipWith (\a b -> isAnyConst a || isAnyConst b) fs1 fs2)
  , any (not . isAnyConst) fs2
  = pointChain (bindings $ foldl IRApply (IRVar c1) (zipWith (\a b -> if isAnyConst a then b else a) fs1 fs2))
             (IROp OpMult cov1 cov2) (joinDerivs ds1 ds2) (IROp OpAnd g1 g2) (IROp OpOr ra1 ra2) (IROp OpAnd dom1 dom2)
  where
    isAnyConst (IRConst VAny) = True
    isAnyConst _ = False
-- Expressions are not compatible. Assume they are semantically equal. Then just
-- take the first -- unless only the second is a whole value. A constructor
-- test's inverse knows the constructor and nothing else (@Face ANY ANY@, or
-- the @VAnyExcept@ "anything but" on False); in @(isFace h, h)@ it came first,
-- the slot holding @h@ itself was dropped, and every field went unconstrained:
-- 1.0 at every point (task tuple-ctor-test-of-shared-draw-wrong-result), with
-- @isFace@ of the sentinel crashing at a False first slot. Taking the whole
-- value loses nothing: the consistency of every slot with the witness is
-- checked for the query as a whole.
--
-- The path not taken leaves its let prefix in @bindings@, dead, so it is
-- pruned: a constructor test's prefix binds its 'VAnyExcept' sentinel, and
-- 'toInvExprMaybeWith' declines every chain whose value holds one. With the
-- prefix kept, @(isFace h, fst (h, h))@ lost its point inverse to an engine
-- that answered 1.0 at every True first slot where @(isFace h, h)@ answers
-- the fields' product.
mergeExpr2 uniting bindings c1 c2
  | uniting, holdsHole (invValue c1), holdsHole (invValue c2)
  , Just (value, consistent, knows) <- uniteWitnesses (fst (splitPrefix (bindings (IRConst VUnit)))) (invValue c1) (invValue c2)
  = case knows of
      Same -> c1{invValue = pruneDeadLetIns (bindings (invValue c1))}
      FirstOnly -> c1{invValue = pruneDeadLetIns (bindings (invValue c1))}
      SecondOnly -> c2{invValue = pruneDeadLetIns (bindings (invValue c2))}
      BothSides -> pointChain (pruneDeadLetIns (bindings value))
        (IROp OpMult (invCoV c1) (invCoV c2))
        (joinDerivs (invDerivs c1) (invDerivs c2))
        (IRIf (IROp OpAnd (invGuard c1) (invGuard c2)) (pruneDeadLetIns (bindings consistent)) (IRConst (VBool False)))
        (IROp OpOr (invReadsAny c1) (invReadsAny c2))
        (IRIf (IROp OpAnd (invDomain c1) (invDomain c2)) (pruneDeadLetIns (bindings consistent)) (IRConst (VBool False)))
  | holdsHole (invValue c1), not (holdsHole (invValue c2)) = c2{invValue = pruneDeadLetIns (bindings (invValue c2))}
  | otherwise = c1{invValue = pruneDeadLetIns (bindings (invValue c1))}

-- | Which of two witnesses knows a field the other leaves open.
data Knows = Same | FirstOnly | SecondOnly | BothSides

-- | Two witnesses of one value that hold holes in different places, also where a witness
-- is an @if@ over constructions, as the total reads' are: @head xs@ recovers @xs@ as @h :
-- ANY@ where it answered @Just h@, and as @[]@ where @Nothing@. Answers the value that
-- knows what either does, a test that the two can be of one value (a list is not empty for
-- one read and a cell for the other), and which of them contributed. 'Nothing' where that
-- cannot be read off: a part that is neither a construction nor a hole on both sides, with
-- each of them knowing something the other does not, has no one Jacobian. The let prefix,
-- outermost first, binds the variables of both.
uniteWitnesses :: [(String, IRExpr)] -> IRExpr -> IRExpr -> Maybe (IRExpr, IRExpr, Knows)
uniteWitnesses prefix w1 w2 = do
  (value, consistent, (only1, only2, both)) <- unite (reverse prefix) w1 w2
  -- Never consistent: no value to give, and the guard says so.
  knows <- case (only1, only2, both) of
    (False, False, _) -> Just Same
    (_, False, _) -> Just FirstOnly
    (False, _, _) -> Just SecondOnly
    (_, _, False) -> Just BothSides
    _ -> Nothing
  Just (fromMaybe w1 value, consistent, knows)
  where
    yes = IRConst (VBool True)
    no = IRConst (VBool False)
    clash = Just (Nothing, no, (False, False, False))
    unite _ a b
      | isHoleConst a = Just (Just b, yes, (False, not (holeOnly b), False))
      | isHoleConst b = Just (Just a, yes, (not (holeOnly a), False, False))
    unite env (IRLetIn n v b) w = under n v <$> unite ((n, v) : env) b w
    unite env w (IRLetIn n v b) = under n v <$> unite ((n, v) : env) w b
    unite env (IRIf c a b) w = branch c <$> unite env a w <*> unite env b w
    unite env w (IRIf c a b) = branch c <$> unite env w a <*> unite env w b
    unite env a b = case (constructionIR a, constructionIR b) of
      (Just (build, c, as), Just (_, c', bs))
        | c == c', length as == length bs -> do
            parts <- zipWithM (unite env) as bs
            let vs = [ v | (v, _, _) <- parts ]
                oks = foldr (\(_, g, _) acc -> IRIf g acc no) yes parts
            Just (build <$> sequence vs, oks, foldr (both3 . (\(_, _, k) -> k)) (False, False, False) parts)
        | otherwise -> clash
      -- A whole value, or the same field twice.
      (Nothing, Nothing) | whole env a, whole env b -> Just (Just a, yes, (False, False, True))
      _ -> Nothing
    under n v (value, consistent, k) = (IRLetIn n v <$> value, IRLetIn n v consistent, k)
    branch c (v1, g1, k1) (v2, g2, k2) =
      (case (v1, v2) of
         (Just x, Just y) | x == y -> Just x
                          | otherwise -> Just (IRIf c x y)
         (Just x, Nothing) -> Just x
         (Nothing, y) -> y
      , if g1 == g2 then g1 else IRIf c g1 g2, both3 k1 k2)
    both3 (a, b, c) (a', b', c') = (a || a', b || b', c || c')
    holeOnly e = isHoleConst e || (case e of { IRLetIn _ _ b -> holeOnly b; _ -> False }) || maybe False (\(_, _, fs) -> all holeOnly fs) (constructionIR e)
    whole env e = not (holdsHole e) && knowsAll (knowledgeOf [] (reverse env) e)

-- | Whether a witness holds an @ANY@ at run time that the query put there, not an inverse.
openAt :: IRExpr -> IRExpr
openAt e = case e of
  IRLetIn n v b -> IRLetIn n v (openAt b)
  IRIf c a b -> let (oa, ob) = (openAt a, openAt b) in if oa == ob then oa else IRIf c oa ob
  _ | isHoleConst e -> no
    | Just (_, _, fs) <- constructionIR e -> foldr (\f acc -> let o = openAt f in if o == no then acc else IRIf o (IRConst (VBool True)) acc) no fs
    | otherwise -> IRUnaryOp OpIsAny e
  where no = IRConst (VBool False)

-- | A construction: how to build it, its name and its fields.
constructionIR :: IRExpr -> Maybe ([IRExpr] -> IRExpr, String, [IRExpr])
constructionIR e = case e of
  IRConstruct t fs -> Just (IRConstruct t, show t, fs)
  IRConst (VTuple x y) -> Just (IRConstruct TgTuple, show TgTuple, map IRConst [x, y])
  IRConst (VEither (Left x)) -> Just (IRConstruct TgLeft, show TgLeft, [IRConst x])
  IRConst (VEither (Right x)) -> Just (IRConstruct TgRight, show TgRight, [IRConst x])
  IRConst (VList EmptyList) -> Just (const e, "[]", [])
  IRConst (VList (ListCont x xs)) -> Just (IRConstruct TgCons, show TgCons, [IRConst x, IRConst (VList xs)])
  IRConst (VADT c fs) -> Just (foldl IRApply (IRVar c), c, map IRConst fs)
  _ -> spine e []
  where
    spine (IRApply f x) acc = spine f (x : acc)
    spine (IRVar c@(h : _)) acc | isUpper h = Just (foldl IRApply (IRVar c), c, acc)
    spine _ _ = Nothing

-- Takes a list of Horn clauses and converts them to nested letIn expressions.
-- We do this by declaring a new variable named after the conclusion of the clause
-- The value of this letIn depends on the type of Horn clause, but is in general either the forward path or an inversion of the expression used to create the clause
-- Each clause's expression passes through a hook before it is bound (or,
-- for the last clause, returned): 'toSeededMonotoneInvExpr' uses it to clamp
-- a spine step's input into the step's image, 'toValueExpr' to pass a
-- chain-introduced wildcard on ('passInjectedWildcard').
toLetInBlockWith :: (HornClause -> IRExpr -> IRExpr) -> [[HornClause]] -> [ADTDecl] -> [HornClause] -> IRExpr
toLetInBlockWith _ _ _ [] = error "Cannot convert empty clause set to LetIn block"
toLetInBlockWith post clauses adtsDecls cs = wrapInLetInBlockWith post clauses adtsDecls (init cs) (post (last cs) (hornClauseToIRExpr clauses adtsDecls (last cs)))

wrapInLetInBlockWith :: (HornClause -> IRExpr -> IRExpr) -> [[HornClause]] -> [ADTDecl] -> [HornClause] -> IRExpr -> IRExpr
wrapInLetInBlockWith post clauses adtsDecls (ParameterHornClause _:cs) inner = wrapInLetInBlockWith post clauses adtsDecls cs inner
wrapInLetInBlockWith post clauses adtsDecls (c:cs) inner = IRLetIn (conclusion c) (post c (hornClauseToIRExpr clauses adtsDecls c)) (wrapInLetInBlockWith post clauses adtsDecls cs inner)
wrapInLetInBlockWith _ _ _ [] inner = inner

-- Generates IRExpr from Horn clauses
hornClauseToIRExpr :: [[HornClause]] -> [ADTDecl] -> HornClause -> IRExpr
hornClauseToIRExpr _ adtsDecls clause =
  case clause of
    -- Constants are always their value
    ExprHornClause _ _ (ConstantInfo v) 0 -> IRConst (valueToIR v)
    -- Get the correct names of the parameters from the horn clause and instantiate the InjF
    ExprHornClause preVars _ (InjFInfo name) inv | inv == 0 ->
        let FPair fwdInjF _ = lookupFPair adtsDecls name
            renamedF = foldr (\(old, new) decl -> renameDecl old new decl) fwdInjF (zip (inputVars fwdInjF) preVars) in
              body renamedF
    -- Similar to the forward InjF, but additionally find the correct inversion first
    -- Inversions are always in the correct order in globalFEnv, because the inversion number is created from this order
    ExprHornClause preVars _ (InjFInfo name) inv -> do
      let FPair _ invInjF = lookupFPair adtsDecls name
      let correctInv = invInjF !! (inv - 1)
      let renamedF = foldr (\(old, new) decl -> renameDecl old new decl) correctInv (zip (inputVars correctInv) preVars)
      body renamedF
    ParameterHornClause conc -> IRVar conc
    EquivalenceHornClause [p] _ _ _ -> IRVar p
    _ -> error $ "Cannot convert clause to IRExpr: " ++ show clause

-- Finds the first horn clause in a list that has a given conclusion
findConcludingHornClause :: [HornClause] -> ChainName -> Maybe HornClause
findConcludingHornClause hcs cn =
  case filter ((== cn) . conclusion) hcs of
    [] -> Nothing
    res -> Just $ head res

-- The witnessed variable flows from the seed to the occurrence along the
-- path's spine ('chainSpine'), a linear chain of single-input invertible
-- steps, exactly once (a step with two un-witnessed random inputs has no
-- inversion clause and never enters a path). So the product of the spine's
-- per-step inverse derivatives IS the chain rule d/dx g(h(x)) = g'(h(x))·h'(x)
-- -- proven sound under that structural constraint by investigation
-- forward-chaining-math-correctness. The callers pass the spine
-- ('jacobianClauses'), not the whole path: the path also holds the side
-- computations recovering OTHER latents, and their derivatives are those
-- latents' own diagonal entries of the triangular Jacobian, which their own
-- witnesses already carry (task
-- forwardchaining-path-derivative-includes-other-latents-jacobian).
derivativeOfPath :: [ADTDecl] -> [HornClause] -> IRExpr
derivativeOfPath _ [] = IRConst (VFloat 1.0)
derivativeOfPath adtsDecls clauses = foldr1 (IROp OpMult) derivs
  where derivs = map (derivativeOfHornClause adtsDecls) clauses

-- | The clauses of a path whose derivatives make up its change of variables:
-- the spine from the start back to a seed, in path order. Where the spine
-- cannot be traced (a step whose value-carrying premise is not identifiable),
-- every clause the start needs, the conservative superset.
jacobianClauses :: [[HornClause]] -> [ChainName] -> [HornClause] -> ChainName -> [HornClause]
jacobianClauses groups seeds path startCN = case spineFrom groups path seeds startCN of
  Just spine -> filter (`elem` spine) path
  Nothing -> neededClauses path

derivativeOfHornClause :: [ADTDecl] -> HornClause -> IRExpr
derivativeOfHornClause adtsDecls (ExprHornClause pre _ (InjFInfo name) inv) | inv > 0 = do
  let FPair injFFwdDecl injFInvDecls = lookupFPair adtsDecls name
  let correctDecl = injFInvDecls !! (inv - 1)
  -- The premises of the of the HornClause are the input of the inverse InjF
  let FDecl {derivatives=stepDerivs} = foldr (\(old, new) decl -> renameDecl old new decl) correctDecl (zip (inputVars correctDecl) pre)
  -- We need to find out which variable is the output of the forward InjF. For this take the fwd InjF and do the same renaming as for the inverse
  let invVar = soleOutputVar (foldr (\(old, new) decl -> renameDecl old new decl) injFFwdDecl (zip (inputVars correctDecl) pre))
  fromJust $ lookup invVar stepDerivs
derivativeOfHornClause _ _ = IRConst (VFloat 1.0)

-- | Build the forward-chaining certificate for a whole program. The 'Set'
-- argument is the determinism field's known-anchor set (chain names whose value
-- is known without observing the sample); it seeds extra self-sufficient anchors
-- beyond the structural @Constant@-only approximation (modality-determinism-pass,
-- consumed here per modality-split-forwardchaining).
progToFCData :: Set ChainName -> Program -> FCData
progToFCData anchors prog =
  FCData { hornClauses = anchorClauses ++ baseClauses
         , chainNameInfo = firstWins cnInfo
         , fcAnchors = anchorInstances
         , lambdaVarOccurrences = firstWins (progToLambdaVarOccurrences prog)
         , fcAliasOccurrences = firstWins (progToAliasOccurrences prog)
         , fcSiblingReads = Map.fromList [ (o, os) | (_, os) <- progToLambdaVarOccurrences prog, o <- os ]
         , fcValueReads = valueReads (adts prog) baseClauses
         , fcIfConds = Map.unions [ ifConds e | (_, e) <- functions prog ]
         , fcLetSteps = Map.unions [ letSteps e | (_, e) <- functions prog ]
         , fcEquivByConclusion = Map.fromListWith (flip (++))
             [ (conclusion hc, [hc]) | g <- anchorClauses ++ baseClauses, hc <- g, isEquivalenceHornClause hc ] }
  where
    cnInfo = progToChainNameInfo prog
    -- 'lookup' on the association lists these were found the first entry.
    firstWins :: [(ChainName, a)] -> Map.Map ChainName a
    firstWins = Map.fromListWith (\_later earlier -> earlier)
    baseClauses = progToHornClauses prog cnInfo
    -- Each known anchor is a self-sufficient (empty-premise) starting point for
    -- forward chaining, mirroring how @Constant@ already self-derives. This
    -- replaces FC's structural @Constant@-only under-approximation with the real
    -- determinism field, so ThetaI/Subtree/derived-deterministic operands become
    -- invertible-through.
    --
    -- Anchors are computed on the untagged program, but FC tags chain names per
    -- function invocation (e.g. @ast5_t0@) when it duplicates a helper-function
    -- body. So we anchor every chain name in the clause graph whose /untagged/
    -- form is a known anchor — otherwise a @theta@ inside an inverted helper
    -- (the @inner z = z + theta_0@ shape) would never match. The corresponding
    -- values are materialised in codegen (IRCompiler) for non-constant anchors.
    anchorInstances = Set.fromList
      [ cn | cn <- allClauseChainNames baseClauses, Set.member (untag cn) anchors ]
    anchorClauses = [ [ParameterHornClause cn] | cn <- Set.toList anchorInstances ]

    ifConds e = Map.unions (here e : map ifConds (getSubExprs e))
    here e@(Expr _ (IfThenElse c t f)) = Map.singleton (getChainName e) IfCond
      { icCond = getChainName c, icThen = getChainName t, icElse = getChainName f
      , icCondNodes = subtreeChainNames c, icThenNodes = subtreeChainNames t
      , icElseNodes = subtreeChainNames f, icCondRandom = hasRandomLeaf c }
    here _ = Map.empty

    letSteps e = Map.unions (letHere e : map letSteps (getSubExprs e))
    letHere e@(Expr _ (Apply (Expr _ (Lambda y b)) v)) = Map.singleton (getChainName e) LetStep
      { lsBody = getChainName b, lsValue = getChainName v, lsValueNodes = subtreeChainNames v
      , lsValueRandom = hasRandomLeaf v
      , lsDead = y `Set.notMember` freeVarsExpr b }
    letHere _ = Map.empty

-- Every chain name appearing as a premise or conclusion anywhere in a clause set.
allClauseChainNames :: [[HornClause]] -> [ChainName]
allClauseChainNames = nubOrd . concatMap (concatMap (\c -> conclusion c : premises c))


progToChainNameInfo :: Program -> [(ChainName, ExprInfo)]
progToChainNameInfo Program{functions=fs} = concatMap (exprToChainNameInfo . snd) fs

exprToChainNameInfo :: Expr -> [(ChainName, ExprInfo)]
exprToChainNameInfo (Expr TypeInfo{chainName=cn} (Lambda n b)) = (cn, LambdaInfo n (getChainName b)):exprToChainNameInfo b
exprToChainNameInfo (Expr TypeInfo{chainName=cn} (Constant v)) = [(cn, ConstantInfo v)]
exprToChainNameInfo (Expr TypeInfo{chainName=cn} (Var n)) = [(cn, VarInfo n)]
exprToChainNameInfo (Expr TypeInfo{chainName=cn} (Apply l v)) = (cn, ApplyInfo (getChainName l) (getChainName v)):exprToChainNameInfo l ++ exprToChainNameInfo v
exprToChainNameInfo (Expr TypeInfo{chainName=cn} (IfThenElse c t e)) = (cn, IfInfo (getChainName c) (getChainName t) (getChainName e)): exprToChainNameInfo c ++ exprToChainNameInfo t ++ exprToChainNameInfo e
exprToChainNameInfo e = (getChainName e, StubInfo (toStub e)):concatMap exprToChainNameInfo (getSubExprs e)

-- Convert a Program to a set of groups of Horn clauses
progToHornClauses :: Program -> [(ChainName, ExprInfo)] -> [[HornClause]]
-- Duplicate groups are dropped keyed on their rendering: 'HornClause' has no
-- 'Ord', and the 'nub' this used to be was quadratic in the group count.
progToHornClauses Program{functions=fs, adts=adtsDecls} _ = nubOrdOn show $ initialRun ++ topEquivClauses ++ equivClauses
  where
    -- We need two runs for this: first run is every expression converted into a group of Horn clauses
    initialRun = concatMap (exprToHornClauses adtsDecls . snd) fs
    lets = equivalencePartners (letEquivalenceClauses (map snd fs))
    topEquivClauses = constructTopLevelEquivalenceClauses lets initialRun fs
    equivClauses = lambdasToHornClauses lets (initialRun ++ topEquivClauses) fs

-- Converts an expression with all its subexpressions into Horn clauses
exprToHornClauses :: [ADTDecl] -> Expr -> [[HornClause]]
exprToHornClauses adtsDecls e = case e of
  Expr _ (Constant v) -> [[ExprHornClause [] (getChainName e) (ConstantInfo v) 0]]
  -- Field constructors (Cons/TCons/user-ADT constructors) emit only their
  -- inverse clauses, each in its own group because the fields can be solved
  -- independently. The forward clause is omitted deliberately: constructing the
  -- container from its fields could create cycles in the chaining graph. This is
  -- safe (not merely defensive): container construction inference is handled
  -- out-of-band by IRCompiler's field-constructor path, so no program needs the
  -- forward clause (investigation forward-chaining-math-correctness, Q3).
  Expr _ (InjF (Named name) params)
    | isFieldConstructor adtsDecls name ->
        map (: []) (tail (injFtoHornClause adtsDecls e)) ++ concatMap (exprToHornClauses adtsDecls) params
  -- A higher-order InjF ('map') emits its forward clause only. Its inverse
  -- reads the function argument's inverse (@f^-1@), which only the
  -- higher-order clause of the IR compiler builds ('createHOInverse'); a
  -- chain through it here left @f^-1@ unbound wherever the function argument
  -- is a known anchor (a partial application @scale 2.0@ of a top-level
  -- function), a hard IR type error (task
  -- map-closure-over-local-random-list-refused).
  Expr _ (InjF (Named name) params)
    | isHigherOrder adtsDecls name ->
        take 1 (injFtoHornClause adtsDecls e) : concatMap (exprToHornClauses adtsDecls) params
  Expr _ (InjF _ params) -> injFtoHornClause adtsDecls e: concatMap (exprToHornClauses adtsDecls) params
  -- Some expressions are not invertable and therefor do not produce Horn clauses
  _ -> concatMap (exprToHornClauses adtsDecls) (getSubExprs e)

-- Converts an instance of a InjF into a Horn clause with corresponding variables in the premises and conclusion
injFtoHornClause :: [ADTDecl] -> Expr -> [HornClause]
injFtoHornClause adtsDecls e = case e of
  -- Forward Horn clause: Inverse Horn clauses with corresponding inversion number
  Expr TypeInfo{rType=rt} (InjF (Named name0) _) -> (constructInjFHornClause subst eCN name eFwd 0): zipWith (constructInjFHornClause subst eCN name) eInv [1..]
    where
      -- The Int variant where the node is Int-typed, as IRCompiler dispatches it.
      name = resolveInjF rt name0
      -- Create a substitution, that maps the variables in the declaration of the InjF
      -- to the ChainNames in the instantiation
      subst = (outV, eCN):zip inV (getInputChainNames e)
      eCN = chainName $ getTypeInfo e
      inV = inputVars eFwd
      outV = soleOutputVar eFwd
      FPair eFwd eInv = lookupFPair adtsDecls name
  _ -> error "Cannot get horn clause of non-predefined function"

-- Creates a Horn clause of an FDecl and substitutes the variables with a substition
constructInjFHornClause :: [(String, ChainName)] -> ChainName -> String -> FDecl -> Int -> HornClause
constructInjFHornClause subst _ name decl inv = ExprHornClause (map lookupSubst inV) (lookupSubst outV) (InjFInfo name) inv
  where
    inV = inputVars decl
    outV = soleOutputVar decl
    lookupSubst v = fromJust (lookup v subst)

-- The chain name a given chain name is equivalent to, 'Nothing' where it has
-- none (a value with no single equivalence -- e.g. an if-selected mixture of
-- closures, which has no ONE body an equivalence clause could name). Errors
-- on more than one candidate -- that is a genuine invariant violation
-- elsewhere, not a shape a caller is meant to tolerate.
--
-- Partially applied to the clause set, it indexes the equivalences once.
getEquivCNMaybe :: [[HornClause]] -> ChainName -> Maybe ChainName
getEquivCNMaybe clauses = \cn -> case Map.findWithDefault [] cn index of
  [back] -> Just back
  []     -> Nothing
  _ -> error $ "Found multiple equivalent chain name to: " ++ cn
  where
    index = Map.fromListWith (flip (++))
      [ (pre, [back]) | EquivalenceHornClause [pre] back _ _ <- map head clauses ]

-- Applies create two different types of quivalences in a program.
-- 1. Bound variables are equivalent to the value of their binding apply
-- 2. An Apply is equivalent to the body of the lambda it applies
-- This function creates HornCLauses for these equivalences
lambdasToHornClauses :: LetEquivalences -> [[HornClause]] -> [FnDecl] -> [[HornClause]]
lambdasToHornClauses lets clauses fns = fixpointLoop fExprs clauses
  where
    fExprs = map snd fns
    fixpointLoop exprs cs = let extension = concatMap (constructEquivalenceClauses lets cs fExprs) exprs in if null extension then cs else fixpointLoop exprs (extension ++ cs)

-- Top level functions act like an apply binding their body to their name
constructTopLevelEquivalenceClauses :: LetEquivalences -> [[HornClause]] -> [FnDecl] -> [[HornClause]]
constructTopLevelEquivalenceClauses lets clauses decls =
  concatMap (constructTopLevelEquivalenceClauses' lets clauses drawing (map snd decls)) decls
    ++ declarationCopies lets clauses drawing decls
  where drawing = drawingDecls decls

-- | The clauses of the references to random nullary declarations. Every
-- reference is a draw of its own, so each is tied to a tagged copy of the body's
-- clauses, as an invocation of a function is: tied to the one body, a witness of
-- one reference would count for the others. The parts of a body that draw nothing
-- are the same value in every copy, and are tied to the original, where all that
-- is known of them is known (@n = (Normal, f 2.0)@). A reference inside a copied
-- body has a copy of its own, down to a recursion and up to 'maxCopiedGroups';
-- one without a copy only knows less.
declarationCopies :: LetEquivalences -> [[HornClause]] -> Set String -> [FnDecl] -> [[HornClause]]
declarationCopies lets clauses drawing decls =
  concat (go maxCopiedGroups [ (Set.empty, "", r) | (_, e) <- decls, r <- references e ] 0)
  where
    go :: Int -> [(Set String, String, (String, ChainName))] -> Int -> [[[HornClause]]]
    go _ [] _ = []
    go budget ((path, outer, (name, cn)) : rest) num
      | Just (root, groups, inner) <- Map.lookup name bodies
      , not (null groups && null inner), name `Set.notMember` path, size groups <= budget
      = let tag = tagPrefix ++ show num
            tie = createEquivHornClauseGroup (VariableEquivalence name) (cn ++ outer) (root ++ tag)
        in (tie : map (copied tag) groups)
             : go (budget - size groups) (rest ++ [ (Set.insert name path, tag, r) | r <- inner ]) (num + 1)
      | otherwise = go budget rest num
    size groups = length groups + 1
    copied tag (Left c) = createEquivHornClauseGroup AppliedEquivalence (c ++ tag) c
    copied tag (Right g) = map (tagHornClause tag) g
    bodies = Map.fromList [ (f, copiedBody b) | (f, b) <- decls, f `Set.member` drawing, not (isArrow b) ]
    dependentGroups = bodyDependentGroups lets clauses
    copiedBody b =
      let known = knownParts b
          inKnown = Set.unions (map subtreeChainNames known)
      in ( getChainName b
         , map (Left . getChainName) known ++ [ Right g | g <- dependentGroups b, all (`Set.notMember` inKnown) (owner g) ]
         , references b )
    -- The node a group belongs to: the one it computes, or takes apart.
    owner g
      | hasForwardClause g, fc <- getForwardClauseOfGroup g = if isEquivalenceHornClause fc then premises fc else [conclusion fc]
      | otherwise = concatMap premises (take 1 g)
    -- The largest parts that draw nothing and read no local of the body.
    knownParts e
      | Expr _ (Constant _) <- e = []
      | drawsNothing e = [e]
      | otherwise = concatMap knownParts (getSubExprs e)
    drawsNothing e = not (hasRandomLeaf e) && not (isArrow e)
      && all (\v -> v `Set.member` topLevel && v `Set.notMember` drawing) (freeVarsExpr e)
    topLevel = Set.fromList (map fst decls)
    references = refs Set.empty
    refs bound (Expr ti (Var n)) = [ (n, chainName ti) | n `Map.member` bodies, n `Set.notMember` bound ]
    refs bound (Expr _ (Lambda x b)) = refs (Set.insert x bound) b
    refs bound e = concatMap (refs bound) (getSubExprs e)
    isArrow e = case rType (getTypeInfo e) of { TArrow _ _ -> True; _ -> False }

-- | How many clause groups 'declarationCopies' makes in all: references to
-- declarations that refer to others multiply along every path.
maxCopiedGroups :: Int
maxCopiedGroups = 500

constructTopLevelEquivalenceClauses' :: LetEquivalences -> [[HornClause]] -> Set String -> [Expr] -> FnDecl -> [[HornClause]]
constructTopLevelEquivalenceClauses' lets clauses drawing exprs (name, expr) = case rType (getTypeInfo expr) of
  -- A function-typed declaration whose body is not one lambda -- e.g.
  -- @pick = if c then (\\x -> ..) else (\\x -> ..)@, a randomly selected
  -- closure -- has no single body to tag per-invocation copies against, the
  -- same shape the bound-value branch of 'constructEquivalenceClauses' skips
  -- (task forward-chaining-named-function-returns-selected-lambda). Its uses
  -- get no equivalence to it, rather than crash: an application of such a
  -- value is then not in the clause set, and is compiled by the mixture's
  -- own path, which never consults these certificates.
  TArrow _ _ | not (isLambdaDecl expr) -> []
  TArrow _ _ ->
   let (_, bodyExpr) = asLambda "constructTopLevelEquivalenceClauses'" expr
       dependent = bodyDependentGroups lets clauses bodyExpr
   in concat $ evalSupply $ mapM (\otherExpr -> do
    (varClauses, applyCnt) <- associateFunctionVariable name (getChainName expr) "" otherExpr
    let taggedDependents = concatMap (\tag -> map (tagGroup tag) dependent) [0..applyCnt - 1]
    return $ varClauses ++ taggedDependents) exprs
  -- 'declarationCopies'
  _ | name `Set.member` drawing -> []
  _ -> concatMap (associateVariable name (getChainName expr) "") exprs
  where
    isLambdaDecl (Expr _ Lambda{}) = True
    isLambdaDecl _ = False

-- | The equivalences of every @let@ (a lambda in place applied to a
-- non-function value) in the program: the application is its lambda's body,
-- and each occurrence of the bound variable is the value. They are
-- syntactic, so every per-invocation copy of a function's body follows them
-- ('getDependentGroups'), whether or not 'lambdasToHornClauses'' fixpoint has
-- added them to the clause set yet. It adds them one nesting level per
-- iteration, the same iteration that copies a callee's body per invocation,
-- and a copy made before they existed did not follow a @draw@ inside the
-- callee and lost every clause behind it: @f x = draw z = x * Normal in
-- (x, z)@ called as @f Uniform@ had an empty copy, so @x@ was not witnessed
-- from the call's observation, and the call typed 'Bottom' where its
-- in-place twin compiles (task named-callee-binding-not-floored).
letEquivalenceClauses :: [Expr] -> [[HornClause]]
letEquivalenceClauses = concatMap lets
  where
    lets e@(Expr TypeInfo{chainName = exCn} (Apply (Expr _ (Lambda x b)) v))
      | not (isArrowType (rType (getTypeInfo v))) =
          createEquivHornClauseGroup AppliedEquivalence exCn (getChainName b)
            : associateVariable x (getChainName v) "" b ++ concatMap lets (getSubExprs e)
    lets e = concatMap lets (getSubExprs e)
    isArrowType (TArrow _ _) = True
    isArrowType _ = False

-- Construct horn clauses for equivalences induced by Applies. See lambdasToHornClauses for more info
constructEquivalenceClauses :: LetEquivalences -> [[HornClause]] -> [Expr] -> Expr -> [[HornClause]]
-- Partially applied to the clause set, the lookups below index it once and
-- every Apply of the walk shares them: a scan per Apply was quadratic in the
-- program (task noisy-operator-fold-compile-time-wall).
constructEquivalenceClauses lets clauses exprs = go
  where
    inClauseSet = isInClauseSet clauses
    equivCNMaybe = getEquivCNMaybe clauses
    dependentGroups = bodyDependentGroups lets clauses
    exprWithCN = indexExprsByCN exprs
    go (Expr TypeInfo{chainName=exCn} (Apply l v))
      | not (inClauseSet exCn) && (isLambdaExpr l || inClauseSet (getChainName l))
      , Just (lTag, lVar, lBody) <- appliedLambda l = do
        let lBodyCn = getChainName lBody ++ lTag
        -- The Apply is equivalent to the body of the lambda it is applying
        let appliedGroup = createEquivHornClauseGroup AppliedEquivalence exCn lBodyCn
        -- The Var expressions are equivalent to the value bound to them
        -- The following depends on whether the applied value is a function or a plain value
        case rType (getTypeInfo v) of
          -- If it is a function we have the problems if the function is invoked multiple times, because different invokations may have differrnt return values.
          -- This is not possible, because we identify values by their chainName, which is the same for different invokations
          -- Solve this by duplicating the sub-AST of the function and tagging each chainName with a tag unique for each invokation
          TArrow _ _ ->
            -- Find the lambda bound. A value that does not resolve to exactly one
            -- lambda body -- e.g. an if-selected mixture of two different closures
            -- (task arrow-lifted-mixture-for-function-values) -- has no single body
            -- to tag per-invocation copies against: there is nothing to make the
            -- multiple-invocation distinction FOR here, since there is no one
            -- lambda whose sub-AST could be duplicated and tagged. Skip the
            -- tagging (this Apply's own equivalence-to-its-body clause still
            -- stands) rather than crash building a certificate that a mixture's
            -- OWN compilation path (the pointwise-lifted mixture combinator in
            -- IRCompiler) never consults anyway.
            case resolveVLambdaCn of
              Nothing -> [appliedGroup]
              Just vLambdaCn -> do
                let (_, vBody) = asLambda "constructEquivalenceClauses" (exprWithCN vLambdaCn)
                -- Get all horn clauses, which corresspond to expressions in the sub-AST of the lambda
                let dependent = dependentGroups vBody
                -- Supply each invokation with a unique tag and create the corresponding clauses
                let (varClauses, applyCnt) = evalSupply $ associateFunctionVariable lVar vLambdaCn lTag lBody
                -- Create a tagged copy of the dependent Hron clauses
                let taggedDependents = freshCopies (concatMap (\tag -> map (tagGroup tag) dependent) [0..applyCnt - 1])
                appliedGroup:varClauses ++ taggedDependents
            where
              resolveVLambdaCn = case v of
                Expr TypeInfo{chainName = vlCn} (Lambda _ _) -> Just vlCn
                _ -> do
                  cn <- equivCNMaybe (getChainName v)
                  case exprWithCN cn of
                    Expr _ Lambda{} -> Just cn
                    _               -> Nothing
          -- Easy if the applied value is no function, because it is constant across the program.
          _ ->
            -- We still need to create a tagged group if our original lambda was tagged
            let taggedGroups = if null lTag then [] else freshCopies (map (map (tagHornClause lTag)) (dependentGroups lBody)) in
            appliedGroup:taggedGroups ++ associateVariable lVar (getChainName v) lTag lBody
      where
        isLambdaExpr (Expr _ Lambda{}) = True
        isLambdaExpr _ = False
    go ex = concatMap go (getSubExprs ex)
    -- The lambda on the left of an Apply, with the invocation tag of the copy
    -- it was reached in: the lambda itself, or the one its equivalences lead
    -- to. That chain can pass through further applications and variables
    -- before it reaches a lambda: an application whose callee returns a
    -- function from inside a @let@ (@(\x -> draw x2 = x in \y -> ..) 2.0@)
    -- is equivalent to the let, and the let to the inner lambda (task
    -- alias-in-lambda-passed-to-nested-lambda-application-crashes-constructEquivalenceClauses).
    -- 'Nothing' while a link of the chain has no equivalence yet; a later
    -- round of the fixpoint retries.
    appliedLambda (Expr _ (Lambda n bodyExpr)) = Just ("", n, bodyExpr)
    appliedLambda l = equivCNMaybe (getChainName l) >>= follow [getChainName l]
    follow visited cn
      | cn `elem` visited = Nothing
      | otherwise = case exprWithCN (untag cn) of
          Expr _ (Lambda n bodyExpr) -> Just (getTag cn, n, bodyExpr)
          Expr _ Apply{} -> equivCNMaybe cn >>= follow (cn : visited)
          Expr _ Var{}   -> equivCNMaybe cn >>= follow (cn : visited)
          _ -> Nothing
    -- The groups of a tagged copy, less each equivalence the clause set or an
    -- earlier group of the copy already holds. A body is copied under one tag
    -- both where a function value is bound and where the copy is applied, and
    -- 'getDependentGroups' reaches a @let@'s equivalence from both of its
    -- ends: kept twice, the chain name has two equivalences, which
    -- 'getEquivCNMaybe' rejects once an application is followed through it
    -- ('appliedLambda').
    freshCopies = go' Set.empty
      where
        go' _ [] = []
        go' seen (g : gs) = case equivPremise g of
          Just cn | inClauseSet cn || cn `Set.member` seen -> go' seen gs
                  | otherwise -> g : go' (Set.insert cn seen) gs
          Nothing -> g : go' seen gs
        equivPremise g = case g of
          EquivalenceHornClause{} : _ | [cn] <- premises (getForwardClauseOfGroup g) -> Just cn
          _ -> Nothing


-- | The chain names of every node of an expression.
subtreeChainNames :: Expr -> Set ChainName
subtreeChainNames e = Set.insert (getChainName e) (Set.unions (map subtreeChainNames (getSubExprs e)))

--
-- Partially applied to the clause set, it indexes it once.
isInClauseSet :: [[HornClause]] -> ChainName -> Bool
isInClauseSet clauses = (`Set.member` index)
  where
    index = Set.fromList [ cn | cs <- clauses, isEquivalenceHornClause (head cs)
                              , [cn] <- [premises (getForwardClauseOfGroup cs)] ]

-- Creates Horn clauses implying an equivalence between a given chainName and all occurances of a given variable in an expression
associateVariable :: String -> ChainName -> String -> Expr -> [[HornClause]]
associateVariable varName chainTo tag (Expr TypeInfo{chainName=cn} (Var n)) | n == varName = [createEquivHornClauseGroup (VariableEquivalence varName) (cn ++ tag) chainTo]
associateVariable varName chainTo tag ex = concatMap (associateVariable varName chainTo tag) (getSubExprs ex)

-- Creates Horn clauses implying an equivalence between a given chainName and all occurances of a given variable in an expression
-- Gives each variable a unique tag. The number of tags created is returned
associateFunctionVariable :: String -> ChainName -> String -> Expr -> Supply ([[HornClause]], Int)
associateFunctionVariable varName chainTo tag (Expr TypeInfo{chainName=cn} (Var n)) | n == varName = demandUniqueNumber <&> \num -> ([createEquivHornClauseGroup (VariableEquivalence varName) (cn ++ tag) (chainTo ++ tagPrefix ++ show num)], 1)
associateFunctionVariable varName _ _ (Expr _ (Lambda n _)) | n == varName = return ([], 0)  -- Variable is shadowed. Don't search in this branch
associateFunctionVariable varName chainTo tag ex = do
  a <- mapM (associateFunctionVariable varName chainTo tag) (getSubExprs ex)
  return (concatMap fst a, sum (map snd a))

-- Creates a Horn clause group implying equivalence between two chain names
createEquivHornClauseGroup :: EquivalenceType -> ChainName -> ChainName -> [HornClause]
createEquivHornClauseGroup ty cn1 cn2 = [EquivalenceHornClause [cn1] cn2 ty 0, EquivalenceHornClause [cn2] cn1 ty 1]

findExprWithCN :: [Expr] -> ChainName -> Expr
findExprWithCN exprs cn = case mapMaybe (findExprWithCN' cn) exprs of
  [e] -> e
  [] -> error $ "Expression with given chain name not found " ++ cn
  _ -> error $ "Multiple expressions with the same chain name" ++ cn

-- | 'findExprWithCN' for many lookups: partially applied to the expressions,
-- it indexes every node by chain name once.
indexExprsByCN :: [Expr] -> ChainName -> Expr
indexExprsByCN exprs = \cn -> case Map.findWithDefault [] cn index of
  [e] -> e
  [] -> error $ "Expression with given chain name not found " ++ cn
  _ -> error $ "Multiple expressions with the same chain name" ++ cn
  where
    index = Map.fromListWith (flip (++)) [ (getChainName e, [e]) | e <- concatMap nodes exprs ]
    nodes e = e : concatMap nodes (getSubExprs e)

findExprWithCN' :: ChainName -> Expr -> Maybe Expr
findExprWithCN' cn expr | getChainName expr == cn = Just expr
findExprWithCN' cn expr = msum $ map (findExprWithCN' cn) (getSubExprs expr)

-- A tag is a suffix to a chain name. It consists of this prefix with a number appended
tagPrefix :: String
tagPrefix = "_t"

-- Remove a tag from a chain name
untag :: ChainName -> ChainName
untag = fst . splitByString tagPrefix

getTag :: ChainName -> String
getTag = snd . splitByString tagPrefix

tagGroup :: Int -> [HornClause] -> [HornClause]
tagGroup tagNum group = do
  let tag = tagPrefix ++ show tagNum
  map (tagHornClause tag) group

-- Tag all clauses in a group
tagHornClause :: String -> HornClause -> HornClause
tagHornClause tag (ExprHornClause pre conc info inv) = ExprHornClause (map (++ tag) pre) (conc ++ tag) info inv
tagHornClause tag (EquivalenceHornClause pre conc info inv) = EquivalenceHornClause (map (++ tag) pre) (conc ++ tag) info inv
tagHornClause tag (ParameterHornClause conc) = ParameterHornClause (conc ++ tag)


-- | The clause groups of a function body that a per-invocation copy takes
-- ('getDependentGroups'), from the body's root.
--
-- Partially applied to the clause set, it indexes it once ('dependencyIndex')
-- and shares the index across every body it is then asked about.
bodyDependentGroups :: LetEquivalences -> [[HornClause]] -> Expr -> [[HornClause]]
bodyDependentGroups lets clauses = let idx = dependencyIndex clauses in \fnBody ->
  let scope = subtreeChainNames fnBody
      ifKids = ifChildren fnBody
      reached = getDependentGroups idx lets scope ifKids (getChainName fnBody)
      seen = Set.fromList (map show reached)
      -- each captured equivalence, and what the value it names depends on
      captured = concat [ g : getDependentGroups idx lets scope ifKids other
                        | (g, other) <- capturedLetGroups lets scope fnBody ]
      inner = nubOrdOn show [ g | g <- captured, show g `Set.notMember` seen ]
  in reached ++ inner

-- | The equivalences of the @let@s of a body that a lambda nested in it reads
-- from outside: @\x -> draw x2 = x in \y -> x2 * y@, where @x2@'s occurrence
-- sits in the inner lambda and its value in the outer body. The walk of
-- 'getDependentGroups' does not enter a lambda (its body is copied where it
-- is applied), and that later copy stops at its own body, so neither copy
-- held the equivalence under the outer copy's tag. The inner application then
-- had nothing tying @x2@ to the argument @x@ was bound to (task
-- alias-in-lambda-passed-to-nested-lambda-application-crashes-constructEquivalenceClauses).
capturedLetGroups :: LetEquivalences -> Set ChainName -> Expr -> [([HornClause], ChainName)]
capturedLetGroups lets scope = snd . go
  where
    -- Bottom-up: the chain names of a subtree, and the let ends in it whose
    -- partner no lambda has been found to separate them from yet. A lambda
    -- emits each such end whose partner lies outside it but inside the body.
    go e =
      let kids = map go (getSubExprs e)
          inside = Set.insert (getChainName e) (Set.unions (map (fst . fst) kids))
          here = [ (g, other) | (g, other) <- Map.findWithDefault [] (getChainName e) lets, other `Set.member` scope ]
          pending = here ++ concatMap (snd . fst) kids
          emitted = concatMap snd kids
      in case e of
           Expr _ Lambda{} ->
             let (out, keep) = partition ((`Set.notMember` inside) . snd) pending
             in ((inside, keep), emitted ++ out)
           _ -> ((inside, pending), emitted)

-- | The arms of every if-then-else node of an expression whose condition
-- draws no fresh randomness, by the node's chain name. An @if@ emits no
-- clauses of its own, so the copy steps into those arms structurally: without
-- them, a parameter whose occurrences all sit in the arms of an @if@ had no
-- clauses in the copy at all, and the point inverse through a deterministic
-- condition ('toInvExprMaybeWith') had nothing to chain through (task
-- witness-through-deterministic-if-over-list-arms). Only what that inverse
-- can use is copied: the condition itself is bound by its caller, not
-- chained, and an @if@ on fresh randomness is never split by it. Copying
-- every arm of every @if@ made a recursive body's per-call copies whole, 5x
-- the compile time of the Markov branch-chain family (TestInternals
-- markovBranchRandomRateCompilePolynomial).
ifChildren :: Expr -> Map.Map ChainName [ChainName]
ifChildren e = Map.unions (here : map ifChildren (getSubExprs e))
  where
    here = case e of
      Expr _ (IfThenElse c t f) | not (hasRandomLeaf c) -> Map.singleton (getChainName e) (map getChainName [t, f])
      _ -> Map.empty

-- | The two lookups 'getDependentGroups' makes per visited chain name,
-- indexed once over a clause set, each keeping the clause set's group order:
-- the groups that depend on a chain name (their forward clause concludes it,
-- or, for an inverse-only group, one of its inverses reads it alone), and
-- the variable or application equivalences it is one end of, each with the
-- other end. Scanning the clause set per visited name instead made every
-- per-invocation copy cost the whole program (task
-- noisy-operator-fold-compile-time-wall).
data DependencyIndex = DependencyIndex
  { diDependents   :: Map.Map ChainName [[HornClause]]
  , diEquivalences :: Map.Map ChainName [([HornClause], ChainName)]
  }

dependencyIndex :: [[HornClause]] -> DependencyIndex
dependencyIndex clauses = DependencyIndex
  { diDependents = Map.fromListWith (flip (++)) [ (c, [g]) | g <- clauses, c <- dependedOn g ]
  , diEquivalences = Map.fromListWith (flip (++))
      [ (c, [(g, other)]) | g <- clauses, not (null g), all isEquivalenceHornClause g
                          , (c, other) <- partners g ]
  }
  where
    dependedOn g
      | hasForwardClause g = [conclusion (getForwardClauseOfGroup g)]
      -- Inverse-only (field constructor) group: it belongs to the container it
      -- deconstructs. Skipping these used to drop every field of a list/tuple/ADT
      -- constructor from a named function's per-invocation tagged copy, so its
      -- parameter could not be recovered from e.g. the head of the returned list
      -- (task named-function-list-head-witness-not-recovered).
      | otherwise = nubOrd [ c | cl <- g, isExprHornClause cl, [c] <- [premises cl] ]

-- | Each end of the two-ended equivalence group, with its other end.
partners :: [HornClause] -> [(ChainName, ChainName)]
partners g = case [ hc | hc@(EquivalenceHornClause [_] _ _ 0) <- g ] of
  [EquivalenceHornClause [a] b _ _]
    | a == b -> [(a, b)]
    | otherwise -> [(a, b), (b, a)]
  _ -> []

-- | The equivalences of every @let@ in the program ('letEquivalenceClauses'),
-- by each end, as 'diEquivalences' holds a clause set's: indexed once per
-- compile and read by every per-invocation copy ('getDependentGroups').
type LetEquivalences = Map.Map ChainName [([HornClause], ChainName)]

equivalencePartners :: [[HornClause]] -> LetEquivalences
equivalencePartners gs = Map.fromListWith (flip (++)) [ (c, [(g, other)]) | g <- gs, (c, other) <- partners g ]

hasForwardClause :: [HornClause] -> Bool
hasForwardClause = any ((== 0) . inversion)

getDependentGroups :: DependencyIndex -> LetEquivalences -> Set ChainName -> Map.Map ChainName [ChainName] -> ChainName -> [[HornClause]]
getDependentGroups idx lets scope ifKids cn0 = fst (go Set.empty cn0)
  where
    go seen c
      | c `Set.member` seen = ([], seen)
      | otherwise =
          let direct = Map.findWithDefault [] c (diDependents idx)
              -- An equivalence between two nodes of the copied body -- a
              -- @draw@'s value and its variable's occurrences, the
              -- application and the lambda body it reduces to -- is part of
              -- the body, so the copy follows it (task
              -- binding-resolver-one-application-rule). One that leaves the
              -- body (a parameter bound at the call site, a call into another
              -- function) is not: that is the copy's own boundary.
              -- A @let@'s are taken from 'LetEquivalences' where the clause
              -- set does not hold them yet ('letEquivalenceClauses').
              held = Map.findWithDefault [] c (diEquivalences idx)
              local = [ (g, other) | c `Set.member` scope
                                   , (g, other) <- held ++ [ e | e@(_, o) <- Map.findWithDefault [] c lets
                                                               , o `notElem` map snd held ]
                                   , other `Set.member` scope ]
              nexts = concatMap forwardPremises direct ++ map snd local
                      ++ Map.findWithDefault [] c ifKids
              step (acc, sn) n = let (gs, sn') = go sn n in (acc ++ gs, sn')
              (rest, seen') = foldl step ([], Set.insert c seen) nexts
          in (direct ++ map fst local ++ rest, seen')
    -- We want to include the equivalence clauses in the dependent clauses, but don't want to follow their jumps
    forwardPremises cs
      | hasForwardClause cs = let fc = getForwardClauseOfGroup cs in if isEquivalenceHornClause fc then [] else premises fc
      -- A field constructor's group carries only its inverse clauses (see
      -- exprToHornClauses), each deconstructing the container into one field:
      -- the fields are that group's sub-expressions.
      | otherwise = map conclusion cs

-- Some clause groups, like TCons, may not have a forward clause. You need to make sure this is not the case when incokink this function
getForwardClauseOfGroup :: [HornClause] -> HornClause
getForwardClauseOfGroup clauses = case filter (\c -> (isExprHornClause c || isEquivalenceHornClause c) && inversion c == 0) clauses of
  [x] -> x
  [] -> error $ "Found no forward clause in clause group: " ++ show clauses
  _ -> error $ "Found multiple forward clauses in clause group: " ++ show clauses

-- Chain name of subexpressions
getInputChainNames :: Expr -> [ChainName]
getInputChainNames e = map getChainName (getSubExprs e)

-- Annotates a Program with chain names for every expression
annotateProg :: Program -> Program
annotateProg p@Program {functions=fs} = p{functions=annotFs}
  where
    annotFs = evalSupply (mapM (\(n, f) -> annotateExpr f <&> \x -> (n, x)) fs)


-- Annotate an expression and all of its subexpressions
annotateExpr :: Expr -> Supply Expr
annotateExpr = tMapM (\ex -> demandUniqueNumber <&> ("ast" ++) . show <&> setChainName (getTypeInfo ex))

-- Returns all recursively fulfilled clauses, in reverse discovery order (most
-- recently fulfilled first), matching the legacy accumulation order downstream
-- code (findConcludingHornClause / topSortDAG) relies on.
--
-- Each clause group contributes at most one fulfilled clause: the first whose
-- premises are all already known AND whose conclusion is not already derived.
--
-- The conclusion test is what keeps the fulfilled set ACYCLIC, and it is
-- load-bearing rather than an optimisation. A chain name reachable by two
-- routes (an over-determined observation: @(x, (x+y+3, x+y+2))@, where both
-- tuple slots recover @y@ and hence @x@) used to fulfil both routes -- the
-- second one only after the cycle had already closed the long way round --
-- yielding two clauses concluding the same name, one of them with a premise
-- that no earlier clause binds. 'topSortDAG' cannot order a cycle, so codegen
-- emitted a shadowing @let ast18 = ast14@ over an unbound @ast14@ and the query
-- died at run time with "Variable ast14 not declared" (task
-- multi-path-recovery-unmaterialized-crash). Since forward chaining's premise
-- is that two routes to a name are semantically equal, the second derivation
-- carries no information; dropping it loses nothing, and the redundancy is
-- still paid for where it belongs -- in the deterministic-slot consistency
-- indicator IRCompiler emits for the observation as a whole.
--
-- Each step fires the lowest (group, position) clause that is eligible, without
-- rescanning every group per step: each clause keeps a count of its
-- distinct premises not yet derived, a newly derived name decrements the
-- clauses waiting on it, and a clause whose count reaches zero enters an
-- ordered ready set. Eligibility is monotone apart from the two exclusions
-- (group used, conclusion derived), which never lapse, so a popped clause
-- that has become excluded is dropped for good, and the clause fired is the
-- one a rescan from the first group would pick. The rescan this replaced was
-- quadratic in the clause count (task noisy-operator-fold-compile-time-wall).
solveHCSet :: [[HornClause]] -> [HornClause]
solveHCSet hcs = go initReady initPending Set.empty Set.empty []
  where
    keyed = [ ((i, j), c) | (i, g) <- zip [0 :: Int ..] hcs, (j, c) <- zip [0 :: Int ..] g ]
    clauseAt = Map.fromList keyed
    distinctPremises c = Set.toList (Set.fromList (premises c))
    initPending = Map.fromList [ (k, length (distinctPremises c)) | (k, c) <- keyed ]
    initReady = Set.fromList [ k | (k, c) <- keyed, null (premises c) ]
    waiting = Map.fromListWith (flip (++)) [ (p, [k]) | (k, c) <- keyed, p <- distinctPremises c ]
    go ready pending usedGroups detVars fulfilled =
      case Set.minView ready of
        Nothing -> fulfilled
        Just (k@(i, _), ready')
          | i `Set.member` usedGroups || conclusion c `Set.member` detVars ->
              go ready' pending usedGroups detVars fulfilled
          | otherwise ->
              let (ready'', pending') = foldl' release (ready', pending)
                                          (Map.findWithDefault [] (conclusion c) waiting)
              in go ready'' pending' (Set.insert i usedGroups) (Set.insert (conclusion c) detVars) (c : fulfilled)
          where c = clauseAt Map.! k
    release (r, pend) k' =
      let n = pend Map.! k' - 1
      in (if n == 0 then Set.insert k' r else r, Map.insert k' n pend)

-- Returns all elements that come before a given parameter in a list
cutList :: Eq a => [a] -> a -> [a]
cutList [] _ = []
cutList (x:xs) stop
  | x == stop = [x]
  | otherwise = x : cutList xs stop


-- Define a DAG Edge that corresponds to dependancy. A is less than B if B depends on A 
instance DAGEdge HornClause where
  -- A <= B iff B depends on A
  edge :: HornClause -> HornClause -> Bool
  c1 `edge` c2 = conclusion c1 `elem` premises c2




-- Pretty printing / Debugging functions for horn clause sets
showClause :: HornClause -> [Char]
showClause (ExprHornClause pre conc info inv) = show pre ++ " -> " ++ conc ++ " (Inv " ++ show inv ++ ", Expression) " ++ show info
showClause (EquivalenceHornClause [pre] conc info inv) = pre ++ " -> " ++ conc ++ " (Inv " ++ show inv ++ ", Equivalence) " ++ show info
showClause (EquivalenceHornClause pre conc info inv) = show pre ++ " -> " ++ conc ++ " (Inv " ++ show inv ++ ", Equivalence) " ++ show info
showClause (ParameterHornClause param) = "Parameter " ++ param

showClauseGroup :: [HornClause] -> String
showClauseGroup cs = intercalate "\n" (map showClause cs)

showClauseGroups :: [[HornClause]] -> String
showClauseGroups groups = intercalate "\n\n" (map showClauseGroup groups)

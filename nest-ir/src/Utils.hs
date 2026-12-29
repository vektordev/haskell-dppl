{-# LANGUAGE ConstraintKinds #-}
{-# LANGUAGE FlexibleContexts #-}

module Utils
  ( splitByString
  , mapTup3
  , mapToTup
  , mapAppendTup
  , mapAppendTup3
  , uncurry4
  , concatMapM
  , replaceAt
  , fixpoint
  , reflexiveEq
  , Supply
  , MonadSupply
  , demandUniqueNumber
  , evalSupply
  , DAGEdge(..)
  , topSortDAG
  , topSortDAGKeyed
  ) where

import Control.Monad.State
import Data.Graph
import qualified Data.Sequence as Seq
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.List (isPrefixOf)
import Data.Functor ((<&>))

-- | Split at the __first__ occurrence of the delimiter, which is kept at the
-- head of the second half: @splitByString "|" "a|b|c" == ("a", "|b|c")@.
--
-- Nothing is ever dropped -- the two halves always concatenate back to the
-- input. In particular, when the delimiter does not occur the whole input
-- comes back in the first half and the second is empty
-- (@splitByString "|" "abc" == ("abc", "")@). The @("", "")@ produced by the
-- @[]@ clause below is only the recursion's base case, reached with an empty
-- remainder; the prefix consumed on the way down is rebuilt on the way out by
-- @(c:x, y)@. (Reading that clause as the no-match result is what prompted
-- task @utils-splitbystring-drops-input-without-delimiter@; the contract is
-- pinned by @Utils.splitByString@ in test/TestInternals.hs.)
splitByString :: String -> String -> (String, String)
splitByString split orig | split `isPrefixOf` orig = ("", orig)
splitByString split (c:orig) = let (x, y) = splitByString split orig in (c:x, y)
splitByString _ [] = ("", "")

mapTup3 :: (a -> b) -> (a, a, a) -> (b, b, b)
mapTup3 f (a, b, c) = (f a, f b, f c)

mapToTup :: (a -> b) -> [a] -> [(a, b)]
mapToTup f = map (\x -> (x, f x))

mapAppendTup :: [(a, b)] -> [c] -> [(a, b, c)]
mapAppendTup = zipWith (curry (\((x, y), z) -> (x, y, z)))

mapAppendTup3 :: [(a, b, c)] -> [d] -> [(a, b, c, d)]
mapAppendTup3 = zipWith (curry (\((x, y, z), a) -> (x, y, z, a)))

uncurry4 :: (a -> b -> c -> d -> e) -> (a, b, c, d) -> e
uncurry4 f (a, b, c, d) = f a b c d

concatMapM :: Monad m => (a -> m [b]) -> [a] -> m [b]
concatMapM f l = mapM f l <&> concat

replaceAt :: [a] -> Int -> a -> [a]
replaceAt _ n _ | n < 0 = error "No negative indices allowed"
replaceAt (_:lst) 0 x = x:lst
replaceAt (l:lst) n x = l:replaceAt lst (n-1) x
replaceAt [] n _ = error ("replaceAt: index " ++ show n ++ " is past the end of the list")

-- | Iterate @f@ from @x@ until the result stops changing, as decided by
-- 'reflexiveEq'.
fixpoint :: (Eq a, Show a) => (a -> a) -> a -> a
fixpoint f x = if reflexiveEq fx x then x else fixpoint f fx
  where fx = f x

-- | Equality that is reflexive on values containing a NaN, for convergence
-- tests. @(==)@ on a structure holding @NaN@ is never 'True', since
-- @NaN /= NaN@, so a fixpoint iteration whose state carries a NaN (a constant
-- that folds to @0/0@, say) would never stop (docs-repo task
-- nan-constant-hangs-enum-annotation-fixpoint). When @(==)@ says the two
-- differ and the value holds a NaN (it is not equal to itself), the 'Show'
-- forms decide: a derived 'Show' prints every field, and
-- 'show' on a 'Double' round-trips, so equal renderings mean equal structures
-- up to the NaN fields. Without a NaN nothing is rendered: a step that really
-- changed something costs one more walk of the value.
reflexiveEq :: (Eq a, Show a) => a -> a -> Bool
reflexiveEq a b = a == b || (a /= a && show a == show b)

-- ======== SUPPLY MONAD ========

type Supply = State Int
type MonadSupply a = MonadState Int a

demandUniqueNumber :: MonadSupply m => m Int
demandUniqueNumber = do
  old <- get
  put (old + 1)
  return old

evalSupply :: Supply a -> a
evalSupply f = evalState f 0

-- ======== DAG SORTING ========

class DAGEdge a where
  edge :: a -> a -> Bool

topSortDAG :: DAGEdge a => [a] -> [a]
topSortDAG lst = sortedLst
  where
    zippedIndices = zip [0..] lst
    edgeList = [(i,j) | (i,x) <- zippedIndices, (j,y) <- zippedIndices, edge x y]
    graph = buildG (0, length lst - 1) edgeList
    sorted = topSort graph
    sortedLst = map (lst !!) sorted

-- | 'topSortDAG' for an edge relation given by keys: @x@ precedes @y@ iff
-- @key x@ is among @deps y@. The answer is 'topSortDAG''s for that relation,
-- element for element, but the edges come from an index of who depends on
-- each key rather than a test of every pair, and the elements from a sequence,
-- so a sort costs about linearly in the edges instead of quadratically in
-- the elements.
topSortDAGKeyed :: Ord k => (a -> k) -> (a -> [k]) -> [a] -> [a]
topSortDAGKeyed key deps lst = map (Seq.index arr) (topSort graph)
  where
    n = length lst
    arr = Seq.fromList lst
    zippedIndices = zip [0..] lst
    dependents = Map.fromListWith (flip (++))
      [ (k, [j]) | (j, y) <- zippedIndices, k <- Set.toList (Set.fromList (deps y)) ]
    edgeList = [ (i, j) | (i, x) <- zippedIndices, j <- Map.findWithDefault [] (key x) dependents ]
    graph = buildG (0, n - 1) edgeList

-- | Does a compile keep the IR contract ("SPLL.IRTypeCheck") before and after the
-- optimizer? Shared by the corpus sweep @IRContract@ (@TestIRContract@, whose
-- header has the background) and check 11 of the @sanity-check@ command
-- ("SPLL.SanityCheck").
module SPLL.SanityCheck.Contract
  ( ContractCheck
  , contractChecks
  , passViolation
  ) where

import Data.List (isInfixOf)

import MockNN (programMockOracle)
import SPLL.IntermediateRepresentation (IREnv)
import SPLL.IR.Neural (oracleSignatures)
import SPLL.IRTypeCheck (checkIREnvWith, showIRTypeError)
import SPLL.Lang.Types (CompilerError, Program)
import SPLL.Prelude (StageSnapshot(..), StageValue(..))

-- | One check: at which stage, and the checker's message if it rejected the
-- environment.
type ContractCheck = (String, Maybe String)

-- | The checks on a compile's stages ('SPLL.Prelude.compileStages'). None if the
-- compile refused the program, unless it refused its own IR. Lazy: a pass that
-- breaks the contract raises when the result is forced ('passViolation').
contractChecks :: Program -> ([StageSnapshot], Either CompilerError IREnv) -> [ContractCheck]
contractChecks p stages = case stages of
  (snaps, Right final) ->
    [ ("pre-optimizer", verdictOf e) | StageSnapshot "After Select Pass" (StageIR e) <- snaps ]
    ++ [ ("final", verdictOf final) ]
  -- 'SPLL.Prelude.compile' checks the IR once it has been compiled and the
  -- per-value bodies installed; a rejection there is a compile error.
  (_, Left err) -> [ ("handover", Just err) | violation err ]
  where
    externals = oracleSignatures (programMockOracle p)
    verdictOf e = either (Just . showIRTypeError) (const Nothing) (checkIREnvWith externals e)

violation :: String -> Bool
violation = isInfixOf "violates the IR contract"

-- | Is this the exception of a pass that broke the contract
-- ('SPLL.IRTypeCheck.passOver')? Its message, if so.
passViolation :: String -> Maybe String
passViolation e | violation e = Just (takeWhile (/= '\n') e)
                | otherwise = Nothing

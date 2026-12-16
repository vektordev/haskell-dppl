-- | The probability-arithmetic core of the IR compiler: the 'Semiring'
-- algebra over 'IRExpr', the 'PResult' combinators and the compiler monad
-- they run in. Defined in "SPLL.IR.Semiring" (package @nest-ir@), because the
-- IR fuzzer generates 'PResult' bodies with them and must not import the
-- frontend (task ir-self-contained-test-suite-s1-semiring-algebra). This
-- module re-exports it unchanged, so the compiler's rules ("Semiring.refuse",
-- "use the Semiring") still name this module.
module SPLL.Semiring (module SPLL.IR.Semiring) where

import SPLL.IR.Semiring

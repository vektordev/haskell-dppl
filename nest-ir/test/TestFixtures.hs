-- | The fixture sweep (design ir-self-contained-test-suite, S5): the
-- compiler's IR for corpus programs, checked in under @test/fixtures/@, on
-- every backend against the interpreter's recorded answers
-- ("SPLL.TestKit.Fixtures"). The fixtures are written by the frontend's
-- @scripts/export-ir-fixtures.sh@.
module TestFixtures (fixtureTests) where

import Test.Tasty (TestTree)

import SPLL.TestKit.Fixtures (fixtureSweepTests)

fixtureTests :: TestTree
fixtureTests = fixtureSweepTests "Fixtures" ("test" ++ "/fixtures")

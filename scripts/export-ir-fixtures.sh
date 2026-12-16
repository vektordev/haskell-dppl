#!/usr/bin/env bash
# Write the IR suite's fixtures (design ir-self-contained-test-suite, S5) into
# nest-ir/test/fixtures: one per corpus program that has none yet, and a
# rewrite of every one that no longer parses (rerun this after changing the IR
# types). NEST_EXPORT_IR_FIXTURES_REWRITE=1 rewrites them all.
set -euo pipefail
cd "$(dirname "$0")/.."
NEST_EXPORT_IR_FIXTURES="$PWD/nest-ir/test/fixtures" \
  stack test haskell-dppl:test:haskell-dppl-test --ta '-p /Export.IRFixtures/' "$@"

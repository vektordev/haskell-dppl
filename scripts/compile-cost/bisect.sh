#!/usr/bin/env bash
# One compile-cost ledger figure against a threshold, as a `git bisect run`
# script (design compile-cost-ledger; docs/testing.md, "Compile-cost ledger").
#
#   scripts/compile-cost/bisect.sh <program> <O2|b0> <ir|alloc> <threshold>
#
# <program> is a corpus program's name or a .ppl path; <threshold> takes the
# ledger's suffixes (240M, 3.5K). Builds the compiler, compiles the program
# with scripts/compile-cost/Measure.hs (the figure the ledger sweep records)
# and exits 0 when the figure is at most the threshold ("good"), 1 when it is
# above it or the compile runs into the 2 GB cap ("bad"), and 125 ("skip")
# when the commit does not build or predates what Measure.hs needs
# (SPLL.IRUtil.irEnvNodeCount). Both figures are deterministic, so a bisect
# is reliable on a busy machine.
#
#   git bisect start <bad> <good>
#   git bisect run scripts/compile-cost/bisect.sh drawBoundSceneIntermediate b0 alloc 240M
#
# The script is read from the commit under test, so copy it (and Measure.hs)
# outside the tree first when bisecting into commits that predate it:
#   cp -r scripts/compile-cost /tmp/cc && git bisect run /tmp/cc/bisect.sh ...
set -u

if [ $# -ne 4 ]; then
  echo "usage: $0 <program|file.ppl> <O2|b0> <ir|alloc> <threshold>" >&2
  exit 2
fi
prog=$1 config=$2 figure=$3 threshold=$4
here=$(cd "$(dirname "$0")" && pwd)
root=$(git rev-parse --show-toplevel) || exit 2
cd "$root" || exit 2

case $config in O2|b0) ;; *) echo "config must be O2 or b0" >&2; exit 2 ;; esac
case $figure in ir|alloc) ;; *) echo "figure must be ir or alloc" >&2; exit 2 ;; esac

to_number() {
  awk -v q="$1" 'BEGIN {
    n = q; m = 1; u = substr(q, length(q), 1)
    if (u == "K") m = 1e3; else if (u == "M") m = 1e6; else if (u == "G") m = 1e9; else if (u == "T") m = 1e12
    if (m != 1) n = substr(q, 1, length(q) - 1)
    if (n !~ /^[0-9.]+$/) exit 1
    printf "%.0f\n", n * m }'
}
limit=$(to_number "$threshold") || { echo "bad threshold: $threshold" >&2; exit 2; }

if [ -f "$prog" ]; then
  ppl=$prog
else
  ppl=$(find test/cases -name "$prog.ppl" | head -n 1)
  [ -n "$ppl" ] || { echo "no corpus program named $prog at $(git rev-parse --short HEAD)" >&2; exit 125; }
fi

stack build --no-run-tests >&2 || exit 125
out=.stack-work/compile-cost
mkdir -p "$out"
packages=(-package haskell-dppl)
[ -d nest-ir ] && packages+=(-package nest-ir)
stack exec -- ghc -O1 "${packages[@]}" -outputdir "$out" -o "$out/measure" "$here/Measure.hs" >&2 || exit 125

line=$("$out/measure" "$config" "$ppl") || exit 125
echo "$(git rev-parse --short HEAD): $line" >&2
set -- $line
case ${2:-} in
  capped) exit 1 ;;
  refused|crashed|"") exit 125 ;;
esac
if [ "$figure" = ir ]; then value=$2; else value=$3; fi
if [ "$value" -le "$limit" ]; then exit 0; else exit 1; fi

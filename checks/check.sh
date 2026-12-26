#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
: "${OSG_LEAN_WORK:?Set OSG_LEAN_WORK to the compiled project directory}"
: "${MATHLIB_LEAN_PATH:?Set MATHLIB_LEAN_PATH to the Lean dependencies}"
export LEAN_PATH="$OSG_LEAN_WORK:$MATHLIB_LEAN_PATH"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
export OSG_DEP_GRAPH="$d/dep-graph.tsv"
lean -j2 -DwarningAsError=true checks/DependencyGraph.lean
python3 checks/compare.py
lean -j2 -DwarningAsError=true checks/CombinedCheck.lean > "$d/combined.txt"
cmp "$d/combined.txt" evidence/combined.txt
cat "$d/combined.txt"

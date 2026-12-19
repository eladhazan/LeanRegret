#!/usr/bin/env bash
# Run after scripts/check.sh. The temporary checkout is detached. An optional
# argument points to an already built, pinned LeanOptML checkout.
set -euo pipefail
cd "$(dirname "$0")/.."
ml_rev=88bf80d32d344e49b7076d846c4a4b2f2a22b6e6
oco_rev=47fa365237039ab40067498dd7e553219a6cb71f
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
if [[ $# == 0 ]]; then
  ml="$work/LeanOptML"
  git init -q "$ml"
  git -C "$ml" fetch -q --depth 1 https://github.com/eladhazan/LeanOptML.git "$ml_rev"
  git -C "$ml" checkout -q --detach FETCH_HEAD
  (cd "$ml" && lake env true)
else
  ml=$(realpath "$1")
fi
oco="$ml/.lake/packages/LeanOCO"
lemmata="$ml/.lake/packages/lemmata/lean"
test "$(git -C "$lemmata" rev-parse HEAD)" = f6a79862b77d3a62cd086e99bfae23c05e3fbed8
test "$(git -C "$ml" rev-parse HEAD)" = "$ml_rev"
test "$(git -C "$oco" rev-parse HEAD)" = "$oco_rev"
python3 scripts/audit_sources.py "$oco" "$ml" > "$work/inventory.json"
diff -u docs/audit-snapshot.json "$work/inventory.json"
# Lean resolves the whole Mathlib namespace in a single package directory.
# Populate that directory with all the book dependencies used in this test.
tests=(
  tests/Books.lean tests/Regularization.lean tests/Adaptive.lean tests/OnlineToBatch.lean
  tests/OnlineNewton.lean tests/LocalNewton.lean tests/FrankWolfe.lean
  tests/Acceleration.lean tests/VarianceReduction.lean
)
python3 scripts/book_imports.py "$oco" "$ml" "$lemmata" "${tests[@]}" > "$work/modules"
mapfile -t targets < <(grep '^Lean' "$work/modules")
mapfile -t imports < <(grep '^Mathlib\.' "$work/modules")
lake exe cache get "${imports[@]}"
if [[ $# == 0 ]]; then
  (
    cd "$ml"
    lake exe cache get "${imports[@]}"
    lake build "${targets[@]}"
  )
fi
# Only the integration tests see the books. Lake resolves Mathlib in the library.
export LEAN_PATH="$ml/.lake/build/lib/lean:$oco/.lake/build/lib/lean:$lemmata/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
for test in "${tests[@]}"; do
  lake env lean -DwarningAsError=true "$test"
done

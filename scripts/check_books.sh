#!/usr/bin/env bash
# Compare a built LeanRegret checkout against the two historical repositories.
# An optional argument selects an existing pinned, fully built OptML checkout.
set -euo pipefail
# Lake must resolve each set of imports independently.
unset LEAN_PATH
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
elif [[ $# == 1 ]]; then
  ml=$(realpath "$1")
else
  echo "Usage: bash scripts/check_books.sh [built-legacy-OptML-checkout]" >&2
  exit 2
fi
oco="$ml/.lake/packages/LeanOCO"
test "$(git -C "$ml" rev-parse HEAD)" = "$ml_rev"
test "$(git -C "$oco" rev-parse HEAD)" = "$oco_rev"
python3 scripts/audit_sources.py "$oco" "$ml" > "$work/inventory.json"
diff -u docs/audit-snapshot.json "$work/inventory.json"
if [[ $# == 0 ]]; then
  modules=$(python3 scripts/book_imports.py)
  mapfile -t roots <<< "$modules"
  (cd "$ml" && lake exe cache get "${roots[@]}" && lake build LeanOCO LeanOptML)
fi
# Each side imports both roots in its own process, with its own Lake environment.
python3 scripts/compare_api.py both "$ml" .

# Compare original values directly, using the kernel for shared definitions.
checker="$PWD/scripts/BookDefinitions.lean"
(cd "$ml" && lake env lean --run "$checker" export "$work/original.olean")
lake env lean --run "$checker" check "$work/original.olean"

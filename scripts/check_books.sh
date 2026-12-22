#!/usr/bin/env bash
# Compare a built LeanRegret checkout against the two historical repositories.
set -euo pipefail
# Lake must resolve each set of imports independently.
unset LEAN_PATH
cd "$(dirname "$0")/.."
ml_rev=88bf80d32d344e49b7076d846c4a4b2f2a22b6e6
oco_rev=47fa365237039ab40067498dd7e553219a6cb71f
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
fetch_book() {
  git init -q "$work/$1"
  git -C "$work/$1" fetch -q --depth 1 "https://github.com/eladhazan/$1.git" "$2"
  git -C "$work/$1" checkout -q --detach FETCH_HEAD
}

if [[ $# == 0 ]]; then
  fetch_book LeanOptML "$ml_rev"
  fetch_book LeanOCO "$oco_rev"
  ml=$work/LeanOptML
  oco=$work/LeanOCO
elif [[ $# == 1 || ( $# == 2 && $1 == --rebuild ) ]]; then
  ml=$(realpath "${!#}")
  oco="$ml/.lake/packages/LeanOCO"
else
  echo "Usage: bash scripts/check_books.sh [[--rebuild] legacy-OptML-checkout]" >&2
  exit 2
fi
test "$(git -C "$ml" rev-parse HEAD)" = "$ml_rev"
test "$(git -C "$oco" rev-parse HEAD)" = "$oco_rev"
python3 scripts/audit_sources.py "$oco" "$ml" > "$work/inventory.json"
diff -u docs/audit-snapshot.json "$work/inventory.json"

# Compile the original sources in isolation with the candidate's dependencies.
# Only dependencies are shared. Never import the candidate's compiled books here.
if [[ $# != 1 ]]; then
  ref=$work/reference
  mkdir -p "$ref/.lake"
  cp -R "$ml"/LeanOptML{,.lean} "$oco"/LeanOCO{,.lean} "$ref/"
  cp lean-toolchain lakefile.toml lake-manifest.json "$ref/"
  ln -s "$PWD/.lake/packages" "$ref/.lake/packages"
  (cd "$ref" && lake build LeanOCO LeanOptML)
else
  ref=$ml
  PYTHONPATH=scripts python3 - "$ref" <<'PYTHON'
from pathlib import Path
import sys
from check_books import pins

if pins(Path(".")) != pins(Path(sys.argv[1])):
    raise SystemExit("Lean or Mathlib pin mismatch. Use --rebuild to recompile the original books.")
PYTHON
fi

# A temporary .olean must never cross compiler versions.
if [[ "$(lake env lean --version)" != "$(cd "$ref" && lake env lean --version)" ]]; then
  echo "Compiler mismatch. Use --rebuild to recompile the original books." >&2
  exit 1
fi
checker="$PWD/scripts/BookDefinitions.lean"
(cd "$ref" && lake env lean --run "$checker" export "$work/original.olean")
lake env lean --run "$checker" check "$work/original.olean"

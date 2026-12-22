#!/usr/bin/env bash
# Run the full package from a single checkout. --cached skips only the Mathlib download.
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ $# == 0 ]]; then
  lake env true
  modules=$(python3 scripts/book_imports.py)
  mapfile -t roots <<< "$modules"
  lake exe cache get "${roots[@]}"
elif [[ $# != 1 || "$1" != --cached ]]; then
  echo "Usage: bash scripts/check.sh [--cached]" >&2
  exit 2
fi
lake build
for test in Audit.lean examples/*.lean tests/*.lean; do
  echo "Checking $test"
  lake env lean -DwarningAsError=true "$test"
done
python3 scripts/oco_exercises.py --check
python3 scripts/optml_exercises.py --check
python3 scripts/check_links.py
PYTHONPATH=scripts python3 tests/test_baselines.py
lake env lean -DwarningAsError=true --run scripts/BookDefinitions.lean self-test
python3 scripts/check_books.py
# A tag verifies the historical sources under the release compiler.
if [[ "${GITHUB_REF_TYPE:-}" == tag ]]; then
  bash scripts/check_books.sh
fi
# Replay all eight module families. The OCO root alone omits the MAX-CUT import.
lake env python3 scripts/replay.py

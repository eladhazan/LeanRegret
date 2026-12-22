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
# Check the new control modules first on the review branch.
lake build LeanOptimization.OnlineControl.LiftMaps LeanOptimization.OnlineControl.LiftStability LeanOptimization.OnlineControl.PartialObservation LeanOptimization.OnlineControl.Covering LeanOptimization.OnlineControl.ObserverExercises LeanOptimization.OnlineControl.PredictionExercises LeanOptimization.OnlineControl.Separation LeanOptimization.OnlineControl.DynamicResponse LeanOptimization.OnlineControl.MemoryExample
lake build
for test in Audit.lean examples/DependentNoise.lean tests/*.lean; do
  echo "Checking $test"
  lake env lean -DwarningAsError=true "$test"
done
python3 scripts/oco_exercises.py --check
python3 scripts/optml_exercises.py --check
python3 scripts/check_links.py
python3 scripts/check_books.py
# Replay all six module families. The OCO root alone omits the MAX-CUT import.
lake env python3 scripts/replay.py

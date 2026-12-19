#!/usr/bin/env bash
# Check the standalone library on the pinned toolchain.
set -euo pipefail
cd "$(dirname "$0")/.."
mapfile -t imports < <(awk '/^(public )?import Mathlib[.]/ {print $NF}' \
  LeanOptimization.lean LeanOptimization/*/*.lean | sort -u)
lake exe cache get "${imports[@]}"
lake build
lake env lean -DwarningAsError=true Audit.lean
LEAN_NUM_THREADS=2 lake env leanchecker -v LeanOptimization
lake env lean -DwarningAsError=true examples/DependentNoise.lean

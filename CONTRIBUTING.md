# Contributing to LeanRegret

Start from a mathematical statement. Include a reference, describe the
hypotheses and give an example of how the result will be used. For a correction,
a counterexample to the previous claim is useful when available.

## Where a change belongs

* Put reusable results under `LeanOptimization/`. Import the smallest useful
  module and keep this layer independent of all three textbooks. Export a new
  public module through [the core index](LeanOptimization.lean).
* Put a specialization in the corresponding chapter under `LeanOCO/`,
  `LeanOptML/` or `LeanControl/`. Preserve the numbered statement and make the translation
  from the book's notation explicit.
* Add a pointer in the relevant [OCO](docs/LeanOCO/Book.md),
  [OptML](docs/LeanOptML/Book.md) or [Control](docs/OnlineControl.md) index. A proof that specializes a shared
  result should help the reader find that result.
* For a new stochastic argument, spell out which values are known before
  sampling and which expectations exist. For algorithms with an oracle,
  state the oracle guarantee and any external assumptions.

## Before proposing a change

Run `bash scripts/check.sh` from the project root. Add a test under
`tests/` for any claim of equivalence, stronger constants or reuse.
Keep [the original book signatures](tests/baseline.tsv) and
[the v1.1.0 exercise baseline](tests/exercise-baseline.tsv) tied to their
published sources. If a check fails, preserve the released statement and its
underlying definitions. Give a new result a separate name. For the exercise
index, run `python3 scripts/oco_exercises.py` after moving a declaration.
When moving a proof, update every current index link. The [historical PDF map](docs/proof-links/README.md)
stays fixed. Check published declaration names on every build and their original
line numbers only against v1.0.0. For an intentional definition migration,
supply a Lean proof of the original equation or logical equivalence and review
the changed definitions without rewriting the published baselines.

In your pull request, list the changed theorems, identify any extra hypotheses
and describe the checks you ran. Credit the sources and state any assumptions
you used from other work.

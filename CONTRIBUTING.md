# Contributing to LeanRegret

Start from a mathematical statement. Include a reference, describe the
hypotheses and give an example of how the result will be used. For a correction,
a counterexample to the previous claim is useful when available.

## Where a change belongs

* Put reusable results under `LeanOptimization/`. Import the smallest useful
  module and keep this layer independent of both textbooks. Export a new
  public module through [the core index](LeanOptimization.lean).
* Put a specialization in the corresponding chapter under `LeanOCO/` or
  `LeanOptML/`. Preserve the numbered statement and make the translation
  from the book's notation explicit.
* Add a pointer in the relevant [OCO](docs/LeanOCO/Book.md) or
  [OptML](docs/LeanOptML/Book.md) index. A proof that specializes a shared
  result should help the reader find that result.
* For a new stochastic argument, spell out which values are known before
  sampling and which expectations exist. For algorithms with an oracle,
  state the oracle guarantee and any external assumptions.

## Before proposing a change

Run `bash scripts/check.sh` from the project root. Add a test under
`tests/` for any claim of equivalence, stronger constants or reuse.
The original type inventory records the two editions. Avoid regenerating it
from a modified checkout to silence a compatibility failure. If a proof moves,
update the index and the [PDF map](docs/proof-links/README.md) together.

In your pull request, list the changed theorems, identify any extra hypotheses
and describe the checks you ran. Credit the sources and state any assumptions
you used from other work.

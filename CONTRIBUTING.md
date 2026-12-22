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
When moving a proof, update every current index link. The
[historical PDF map](docs/proof-links/README.md)
stays fixed. Check published declaration names on every build and their original
line numbers only against v1.0.0. For an intentional definition migration,
supply a Lean proof of the original equation or logical equivalence and review
the changed definitions without rewriting the published baselines.

In your pull request, list the changed theorems, identify any extra hypotheses
and describe the checks you ran. Credit the sources and state any assumptions
you used from other work.

## Before a release

After the regular build, run `bash scripts/check_books.sh`. The command
checks the historical OCO and OptML declarations with the release compiler.
It checks argument names and binder modes separately because the kernel can
accept a change that breaks a named or positional call. The tag build repeats
this check. See [compatibility checks](docs/Verification.md#compatibility-checks-on-main).

## Upgrading Lean or Mathlib

Keep the published baselines. For a new Lean version or Mathlib revision,
use a separate change for the toolchain upgrade so the comparison is easy
to review.

1. Pin the dependencies, update the manifest and build with `lake build`.
   Run `bash scripts/check_books.sh` to rebuild both original books under
   these pins. Investigate any compile failure or changed declaration.
2. Run `python3 scripts/check_books.py --propose-baseline`. This writes
   a new TSV under `build/` and leaves the test data untouched. Its name
   includes the Lean version and full Mathlib revision. Each row records
   the collection, declaration name, original digest and candidate digest.
3. Review the changes against the kernel comparison. Check the OCO exercise
   statements and their supporting definitions separately. The historical
   book comparison does not cover the exercise collection. If the upgraded
   compiler changes the historical sources needed for comparison, document
   and review the port before accepting a new baseline.
4. Add the reviewed TSV to `tests/baselines/` under the same filename and
   run `bash scripts/check.sh`. Include the comparison output and an explanation
   of the changed signatures in the pull request.

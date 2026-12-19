# Shared optimization proofs in LeanOCO and LeanOptML

**Source audit · 19 December 2026.** Both books use Lean 4.35.0. [LeanOptML at 88bf80d][ml] pins [LeanOCO at 47fa365][oco]. The [common projected gradient estimate](../LeanOptimization/FirstOrder/Weighted.lean) retains each observed squared gradient until the final step of the argument.

## Reuse at the pinned revisions

| Source repository | Modules | Explicit `theorem` declarations | `def` declarations | Structures |
|---|---:|---:|---:|---:|
| LeanOCO | 167 | 1,294 | 378 | 35 |
| LeanOptML | 36 | 246 | 81 | 8 |

The two root imports reach 203 distinct project modules. Eleven LeanOptML files directly import 14 LeanOCO modules through 18 imports. Both roots reach 30 of the same modules after following dependencies. The [OptML book index][index] links 15 of 68 entries directly to LeanOCO.

**One dependency is easy to miss.** [OptML Chapter 1][cut] imports `LeanOCO.Chapter14.MaxCut`. The [LeanOCO root][root] reaches 166 modules and omits this file. Any migration must build both consumers, including that import, even while the OCO release covers 13 chapters.

These counts include private declarations and each root file. The inventory follows project imports from both roots and excludes third-party sources and standalone audit programs. It counts source declarations before Lean generates additional theorems. No uses of the scanned markers, including `sorry`, `admit`, `axiom` and `native_decide`, appeared outside comments and strings. This is a lexical check. The [OCO][ocheck] and [OptML][mcheck] checks separately audit axiom dependencies and replay compiled modules.

## What the kernel checked

Both pinned projects built with Lean 4.35.0. The [combined axiom
audit](../tests/BookAudit.lean) checked 2,662 public declarations in the
two namespaces. All their axiom dependencies fall within `propext`,
`Classical.choice` and `Quot.sound`.

| Source of the declaration | Public Lean theorem declarations |
|---|---:|
| LeanOCO root | 1,494 |
| Additional MAX-CUT module imported by LeanOptML | 28 |
| LeanOptML | 356 |
| **Distinct total** | **1,878** |

These counts include Lean-generated lemmas such as equations for definitions.
The six shared results that LeanOptML audits separately already occur in
LeanOCO. Each is counted once. An axiom audit establishes what the formal
proofs rely on. Checking agreement with the books requires reading their
statements and assumptions.

## Compatibility with the pinned books

Each test uses Lean’s `type_of%` to read the original type, including the
universe parameters and hypotheses. The proof is then checked against it.

| Test | Exact types | Additional checks |
|---|---:|---|
| [Projected methods](../tests/Books.lean) | 10 | Two trajectory equivalences and a supporting-vector lemma |
| [Mirror descent and regularized leaders](../tests/Regularization.lean) | 29 | Equivalence of the two leader and lazy trajectory specifications |
| [Adaptive metrics](../tests/Adaptive.lean) | 23 | Diagonal and full trajectory equivalences |
| [Online to batch](../tests/OnlineToBatch.lean) | 8 | Martingale, sampling and expected-risk reductions |
| [Online Newton](../tests/OnlineNewton.lean) | 36 | Recursion and trajectory equivalence |
| [Local Newton](../tests/LocalNewton.lean) | 14 | Damping and preconditioner comparisons |
| [Frank–Wolfe](../tests/FrankWolfe.lean) | 13 | Unit schedule and Lemmata iterates |
| [Acceleration](../tests/Acceleration.lean) | 8 | Phase and restart recursions |
| [Variance reduction](../tests/VarianceReduction.lean) | 6 | Finite sampling and constrained epochs |
| **Total** | **147** | **Checked against the original revisions** |

The [axiom audit](../Audit.lean) checks the public library for unexpected
axioms. It also follows 42 proof dependencies. In particular the two
stochastic AdaGrad bounds must use both the common changing-metric
inequality and the same expectation argument. The library itself has
no dependency on either book.

## What the shared proof preserves

| Source statements | Reuse and mathematical test |
|---|---|
| [Projection][projection] and [OGD][ogd] | Accept an actual closest point on a convex set. Require closedness and completeness only when constructing the projection. Check a fixed comparator before passing to an infimum. |
| [OCO 3.1][ordinary] and [OptML 4.2][ordinaryml] | Keep the OCO coefficient $3/2$ for the horizon-free schedule. OptML weakens it to $3$. Keep the subgradient condition local to each play. |
| [OCO 3.3][strong] and [OptML 4.4][strongml] | Keep the intermediate bound $\sum_{t=1}^T \lVert g_t\rVert^2/(2\alpha t)$. Introduce a uniform gradient bound only for the logarithmic corollary. Neither step needs a diameter. |
| [OCO 2.10][average] and [OCO 3.4][sgd] | Combine weights proportional to $t$ and steps $2/(\alpha(t+1))$ with the stochastic proof. For an $\alpha$-strongly convex objective, the new proof gives the expected gap bound $2G^2/(\alpha(T+1))$ under a second-moment bound and centered, integrable error pairings. Average pre-update plays. |
| [OptML supporting vectors][support] and [quadratic mirror descent][mirror] | Check the strong lower model at a boundary point. Compare the *trajectories* of fixed-step quadratic mirror descent and projected gradient descent using the same initialization. |

The table uses one-based rounds. In both Lean trajectories the first play is `x 0`. The stochastic proof combines two arguments from the books. The [noise example](../examples/DependentNoise.lean) shows why a zero unconditional mean error would be insufficient.

## Where the hypotheses differ

* **Mirror descent.** The [forward estimate](../LeanOptimization/Regularization/Mirror.lean)
  uses curvature at the earlier play, giving a coefficient of $\eta/2$ on the
  sum of squared dual bounds. The reverse estimate checks nonnegativity in
  the other orientation and gives $2\eta$. Existence of the lazy dual
  trajectory in the [leader equivalence](../LeanOptimization/Regularization/Leader.lean)
  requires attainability of the relevant dual vectors.
* **Fixed metrics.** The [benchmark proof](../LeanOptimization/Adaptive/Benchmark.lean)
  compares solving for the root matrix to solving for each gradient. The
  range conditions remain explicit. The all-zero case is allowed.
* **Confidence.** The two sampling gaps can be dependent. The
  [weighted bound](../LeanOptimization/Reductions/Bounded.lean) controls their
  difference in one step and recovers Theorem 9.5 with a smaller logarithm.
  The weights here are deterministic. The separate [oracle argument](../LeanOptimization/Reductions/Oracle.lean)
  allows random weights of fixed total mass and accounts for weighted bias.

## Limits and migration checks

1. **Noise at the actual query.** The [measure-theoretic condition][noise] tests the oracle error against continuous functions of the current play. Projected SGD uses the displacement to a comparator. [Smooth SGD][smooth] uses the gradient at the play. Preserve the needed pairing and integrability conditions when proving a common reduction. For random history-dependent weights, check centering of the weighted error separately.
2. **Singular metrics.** [Full-matrix AdaGrad][full] allows multiple solutions and projections. Its pathwise bound holds for any valid choice. A stochastic implementation on general sample spaces still needs a measurable, causal selection or explicit hypotheses on the run. The compact-set existence proof makes noncomputable choices.
3. **External assumptions.** Keep the [MAX-CUT complexity premise][hardness] and the [random restricted-isometry input][rip] visible in the public statements. They are hypotheses of reductions. A successful axiom audit alone cannot establish them.

For a migration, build each book in independent baseline and candidate
checkouts, including the OptML import of OCO’s MAX-CUT module. Compare the
public declarations loaded by the two book roots with the following commands.

```sh
python3 scripts/compare_api.py LeanOCO /path/to/original/LeanOCO /path/to/pilot/LeanOCO
python3 scripts/compare_api.py LeanOptML /path/to/original/LeanOptML /path/to/pilot/LeanOptML
# Build the entire OCO dependency in both OptML checkouts first.
python3 scripts/compare_api.py both /path/to/original/LeanOptML /path/to/pilot/LeanOptML
```

The check reports additions and fails on removals or changes to the
elaborated types and universe parameters. It compares syntax and can flag
even mathematically equivalent changes. It does not check definition bodies,
proof links or text. Run each book’s proof checks and verify its index separately.
Pin both dependencies to exact commits before testing the combined build.
Run `lake build LeanOCO LeanOptML` in each OptML checkout so that both
roots can be imported. From the pilot, `lake env lean /path/to/LeanOptimization/tests/BookUsage.lean`
counts the public book theorems that depend directly or transitively on
the library. This traversal includes dependencies of types and proofs.
The [combined audit](../tests/BookAudit.lean) checks axiom dependencies
in that same environment.

## Reproduce the inventory

Run from this repository with Python 3.10 or newer. The commands below use temporary, detached checkouts.

```sh
work=$(mktemp -d)
git clone --quiet --no-checkout https://github.com/eladhazan/LeanOCO.git "$work/oco"
git -C "$work/oco" checkout --quiet --detach 47fa365237039ab40067498dd7e553219a6cb71f
git clone --quiet --no-checkout https://github.com/eladhazan/LeanOptML.git "$work/optml"
git -C "$work/optml" checkout --quiet --detach 88bf80d32d344e49b7076d846c4a4b2f2a22b6e6
python3 scripts/audit_sources.py "$work/oco" "$work/optml" > "$work/inventory.json"
diff -u docs/audit-snapshot.json "$work/inventory.json"
```

For the optional full axiom audit, build both root modules inside the
pinned OptML environment. This uses its locked LeanOCO dependency. The
following commands continue from the previous block.

```sh
audit="$PWD/tests/BookAudit.lean"
(
  cd "$work/optml"
  lake exe cache get
  lake build LeanOCO LeanOptML
  lake env lean "$audit"
)
```

The regular CI job only builds the subset needed by the first-order tests.
Add `--modules` to the [script](../scripts/audit_sources.py) to list imports and declaration counts per module. The [snapshot](audit-snapshot.json) records counts and hashes of sorted module names and source digests. Text is normalized to LF with trailing whitespace at end of file removed.

[ml]: https://github.com/eladhazan/LeanOptML/blob/88bf80d32d344e49b7076d846c4a4b2f2a22b6e6/lakefile.toml
[oco]: https://github.com/eladhazan/LeanOCO/blob/47fa365237039ab40067498dd7e553219a6cb71f/lakefile.toml
[index]: https://github.com/eladhazan/LeanOptML/blob/88bf80d32d344e49b7076d846c4a4b2f2a22b6e6/docs/Book.md
[cut]: https://github.com/eladhazan/LeanOptML/blob/88bf80d32d344e49b7076d846c4a4b2f2a22b6e6/LeanOptML/Chapter01.lean#L3
[root]: https://github.com/eladhazan/LeanOCO/blob/47fa365237039ab40067498dd7e553219a6cb71f/LeanOCO.lean
[ocheck]: https://github.com/eladhazan/LeanOCO/blob/47fa365237039ab40067498dd7e553219a6cb71f/scripts/check.sh
[mcheck]: https://github.com/eladhazan/LeanOptML/blob/88bf80d32d344e49b7076d846c4a4b2f2a22b6e6/scripts/check.sh
[projection]: https://github.com/eladhazan/LeanOCO/blob/47fa365237039ab40067498dd7e553219a6cb71f/LeanOCO/Chapter02/Projection.lean#L28-L55
[ogd]: https://github.com/eladhazan/LeanOCO/blob/47fa365237039ab40067498dd7e553219a6cb71f/LeanOCO/Chapter03/OGD.lean#L32-L77
[ordinary]: https://github.com/eladhazan/LeanOCO/blob/47fa365237039ab40067498dd7e553219a6cb71f/LeanOCO/Chapter03/OGD.lean#L101
[ordinaryml]: https://github.com/eladhazan/LeanOptML/blob/88bf80d32d344e49b7076d846c4a4b2f2a22b6e6/LeanOptML/Chapter04.lean#L104-L111
[strong]: https://github.com/eladhazan/LeanOCO/blob/47fa365237039ab40067498dd7e553219a6cb71f/LeanOCO/Chapter03/OGD.lean#L167
[strongml]: https://github.com/eladhazan/LeanOptML/blob/88bf80d32d344e49b7076d846c4a4b2f2a22b6e6/LeanOptML/Chapter04.lean#L120-L127
[average]: https://github.com/eladhazan/LeanOCO/blob/47fa365237039ab40067498dd7e553219a6cb71f/LeanOCO/Chapter02/Averaging.lean#L83-L87
[sgd]: https://github.com/eladhazan/LeanOCO/blob/47fa365237039ab40067498dd7e553219a6cb71f/LeanOCO/Chapter03/MeasureSGD.lean#L28
[support]: https://github.com/eladhazan/LeanOptML/blob/88bf80d32d344e49b7076d846c4a4b2f2a22b6e6/LeanOptML/StrongConvexity.lean#L25
[mirror]: https://github.com/eladhazan/LeanOCO/blob/47fa365237039ab40067498dd7e553219a6cb71f/LeanOCO/Chapter05/Euclidean.lean#L92
[noise]: https://github.com/eladhazan/LeanOCO/blob/47fa365237039ab40067498dd7e553219a6cb71f/LeanOCO/Chapter06/Bandit.lean#L41-L47
[smooth]: https://github.com/eladhazan/LeanOptML/blob/88bf80d32d344e49b7076d846c4a4b2f2a22b6e6/LeanOptML/Chapter03.lean#L119-L132
[full]: https://github.com/eladhazan/LeanOCO/blob/47fa365237039ab40067498dd7e553219a6cb71f/LeanOCO/Chapter05/Full.lean#L61-L93
[hardness]: https://github.com/eladhazan/LeanOptML/blob/88bf80d32d344e49b7076d846c4a4b2f2a22b6e6/LeanOptML/MaxCut.lean#L209
[rip]: https://github.com/eladhazan/LeanOptML/blob/88bf80d32d344e49b7076d846c4a4b2f2a22b6e6/LeanOptML/Recovery.lean#L26-L38

# Verification of the unified checkout

## v1.4.0

The build covers 425 production modules. The [core audit](../Audit.lean) checks
1,344 theorem declarations and 80 proof dependencies. The [least-squares example](../examples/LeastSquares.lean)
derives adaptedness from the oracle step and checks the final risk bound.
The Chapter 8 proofs share a finite-horizon estimate for a bounded initial
state and a common sample bound evaluated at half the target accuracy
for the perturbed probe.

### Control exercises

The [exercise index](ControlSolutions.md) covers 67 numbered exercises in
Chapters 2–15 of the illustrated edition. The [exercise audit](../tests/ControlSolutions.lean)
resolves each entry in the index and checks its transitive axioms. It also
checks public supporting theorems in `ControlSolutions`. The full build includes
23 exercise modules and their root import in the kernel replay.

The index records how formal statements correspond to the solutions. For example,
[8.2](ControlSolutions.md#ex-8.2) lists separate bounds for the inherited state,
estimation error and summation over epochs. The written solution applies those
bounds conditionally and explains the last partial epoch.

## v1.3.0

The [core audit](../Audit.lean) checks that OGD, AdaGrad, online Newton and
both square-loss proofs all use [one potential estimate](Potential.md).
It also checks that the [conditional SGD theorem](../LeanOptimization/FirstOrder/Conditional.lean)
uses both conditional centering and the existing uniform-average theorem.
The [least-squares example](../examples/LeastSquares.lean) checks the sampling law,
oracle, projection and expected risk bound for every positive horizon.

The [Control library](OnlineControl.md) has its own import. Its mathematical
namespace is unchanged. The [compatibility test](../tests/ControlLegacy.lean)
checks the old umbrella import and names for the results that moved to the core.

The build covers 397 production modules. The audit checks 1,319 core and
Control theorem declarations and 73 required proof dependencies. The
[book dependency test](../tests/BookUsage.lean) finds 438 OCO and 85 OptML
theorem declarations using the shared library, directly or transitively.
These counts include generated lemmas.

## v1.2.0

This release adds [Online Control](OnlineControl.md), including the
contractive model in Chapter 13. It includes all fourteen OCO chapters,
the eleven OptML chapters and both exercise collections.
Run `bash scripts/check.sh` at the release tag to build and audit them.

## Compatibility after v1.2.0

The original book and exercise baselines stay unchanged. Shared projections,
AdaGrad trajectories and Newton trajectories have one implementation. The
chapter abbreviations retain their original constructors and fields through
[kernel-checked aliases](../LeanOCO/BookAliases.lean). For an explicit
unfolding in downstream proofs, use the chapter's `.eq_1` equation or unfold
the shared definition too.

For the original toolchain, the [interface comparison](../scripts/compare_api.py)
restores compiler-generated
binder scopes for the [moved declarations](../tests/book-binder-scopes.tsv)
and the generated proof that the real numeral 2 has the required instance in
three equations. It then checks the original digests, including the types,
binder names, implicit arguments and universe parameters.

Eight exercise definitions now call shared definitions. A ninth definition
has a renamed proof for the numeral 2. [Their fingerprints](../tests/shared-definitions.tsv)
include the old and new versions and the twelve new dependencies.
Lean also checks the original [first-order](../tests/FirstOrderCompatibility.lean)
and [adaptive](../tests/AdaptiveCompatibility.lean) formulae by reduction.
These migrations do not change any indexed exercise statement.

## Earlier releases

LeanRegret v1.0.0 covers *Introduction to Online Convex Optimization*
version 3.0, Chapters 1–13, and *Optimization for Machine Learning* version
1.0, Chapters 1–11. It retains the existing Lean namespaces. The new Lake
package imports both collections from this checkout. The original repositories
are needed only for the optional historical comparison.

The current OCO book import includes [Chapter 14](LeanOCO/OracleRegret.md).
Its [chapter audit](../tests/OracleRegret.lean) checks the oracle lower bound,
the shared FTL–BTL proof, the comparison with Hedge and the four exercises.
The [exercise index](OCOSolutions/README.md) now covers 79 exercises, including
74 mathematical exercises and five experiments. The v1.0.0 and v1.1.0
counts below refer to the earlier releases.

## OptML exercises on main

The [exercise audit](../tests/OptMLSolutions.lean) checks every theorem reference
for 26 numbered exercises and two in-text proofs and audits transitive axioms.
The [index](OptMLSolutions/README.md) links to the shared proofs where applicable.
For MovieLens, numerical errors and timings are empirical. Regenerate the index
with `python3 scripts/optml_exercises.py` after moving declarations.

## OCO exercises in v1.1.0

The [Lean audit](../tests/OCOSolutions.lean) checks every reference for all 75 exercises in v1.1.0
and all 79 on main, checks the axiom dependencies
of every public theorem in `OCOSolutions`, and checks required dependencies on
shared results. On main, the checks also require both proofs of Exercise 6.2
to use the same averaging step and require the entropy proof to establish its
own bound on the arm weight. Exercise 7.2 uses the shared Gram trace and
nuclear norm identities. The production replay includes the entire collection.

On main, [the exercise check](../scripts/check_books.py) compares the built
library with [a separate baseline](../tests/exercise-baseline.tsv) from
[v1.1.0](https://github.com/eladhazan/LeanRegret/tree/af14359d87ad36057126c04cc75591bba935b433).
It preserves the exercise numbers, declaration kinds, universe parameters and
types of 246 theorems and two definitions. [Lean](../scripts/ExerciseAPI.lean)
also follows the statements through 313 supporting definitions in this package,
including the auxiliary functions generated for recursion. The check covers
definition bodies so that a change to the loss or regret in 6.2 or the scheduled
gap in 6.5 cannot pass just because the theorem still has the same type.
Theorem proofs can change. A dash in the exercise column marks a supporting
definition. To compare two built checkouts directly, run
`python3 scripts/compare_api.py OCOSolutions path/to/v1.1.0 .`.

[The index generator](../scripts/oco_exercises.py) checks exercise numbering,
the five experiment labels and links to named declarations. After editing
[the proof map](OCOSolutions/exercises.tsv) or moving a declaration, run
`python3 scripts/oco_exercises.py`. The formal statements specify the precise
hypotheses and conclusions. For five computational exercises, the Lean checks
cover the mathematical steps listed in the index. The numerical results in the
[solutions PDF](https://www.ehazan.com/oco/solutions/OCO-Solutions.pdf)
were reproduced separately in Python.

## What was checked for v1.0.0

| Check | Result for this consolidation |
| --- | --- |
| [Core audit](../Audit.lean) | 409 theorem declarations, 42 required proof dependencies |
| [Book audit](../tests/BookAudit.lean) | 2,673 public declarations including 1,889 theorem declarations |
| [Interface comparison](../scripts/compare_api.py) | All 2,662 earlier names, universe parameters and types retained, 11 additions |
| [Definition comparison](../scripts/BookDefinitions.lean) | 646 original definition bodies unchanged |
| [Compatibility proofs](Audit.md#compatibility-with-the-pinned-books) | 147 book statements re-proved with the shared results |
| [Shared dependencies](../tests/BookUsage.lean) | 223 OCO and 54 OptML theorem declarations use the core directly or transitively |
| [OCO](LeanOCO/Book.md) and [OptML](LeanOptML/Book.md) indexes | 209 indexed entries, 782 local links including 404 Lean anchors |
| [PDF source links](proof-links/README.md) | 197 OCO and 68 OptML source annotations resolved, including 82 whose line numbers moved |

Declaration counts include generated lemmas. An index entry can be a result,
definition, example or algorithm. The OCO public root still covers 13 chapters.
The [MAX-CUT reduction](../LeanOCO/Chapter14/MaxCut.lean) retains its historical
path because OptML Chapter 1 uses it. The combined audit includes this module.

## Running the checks

For v1.4.0, use Lean 4.35.0 and the committed Lake manifest.

```sh
git clone --branch v1.4.0 https://github.com/eladhazan/LeanRegret.git
cd LeanRegret
bash scripts/check.sh
```

### Historical verification

The [v1.0.0 release check](https://github.com/eladhazan/LeanRegret/actions/runs/50482862795)
used [Lean 4.35.0](https://github.com/eladhazan/LeanRegret/blob/e6463ff5932a7c42832d342bf65a8833d6583802/lean-toolchain)
and [Mathlib `56a005855e`](https://github.com/eladhazan/LeanRegret/blob/e6463ff5932a7c42832d342bf65a8833d6583802/lake-manifest.json#L22-L25).
The book audit checks transitive axiom dependencies. A proof that depends on
`sorry` fails the audit even if the placeholder occurs in another lemma.

To reproduce the release check, run

```sh
git clone https://github.com/eladhazan/LeanRegret.git
cd LeanRegret
git checkout --detach e6463ff5932a7c42832d342bf65a8833d6583802
bash scripts/check.sh
```

With the pinned dependencies and
Mathlib cache already present, `bash scripts/check.sh --cached` skips the
download. [The replay script](../scripts/replay.py) enumerates all production
sources. It invokes Lean 4.35.0's [per-module kernel check](../scripts/Replay.lean)
in batches of up to 12 modules, verifying that each module completed. It runs
two batches at a time by default. On a smaller machine, use
`LEANREGRET_WORKERS=1 bash scripts/check.sh`. The
audit allows only `propext`, `Classical.choice` and `Quot.sound` in the checked
declarations. The v1.0.0 release contains 37 core modules, 167 OCO modules
including the MAX-CUT import, 36 OptML modules and two entry points.

## Compatibility checks on main

The following checks were added after v1.4.0. They cover the two original
book interfaces. The audits for Control and the exercise collections are
described above.

**On each change**, the [interface check](../scripts/check_books.py) compares
the built library against the [published signatures](../tests/baseline.tsv).
Each digest includes ordered universe parameters and Lean's representation
of the type. This catches changes between releases under the same pins.
The [upgrade procedure](../CONTRIBUTING.md#upgrading-lean-or-mathlib)
isolates compiler-dependent differences in a reviewed file for each new
Lean and Mathlib pair. The original baselines remain intact.

**Before tagging**, run `bash scripts/check_books.sh` after the regular build.
The tag workflow runs the same check. It fetches the [pinned sources](Audit.md),
checks the source inventory, and builds an isolated copy with the candidate
toolchain and dependencies. The [Lean checker](../scripts/BookDefinitions.lean)
compares the resulting declarations in two processes using the same compiler.
The temporary module data file is discarded after the comparison.

- The kernel checks all 2,662 original types, including 1,878 theorem types,
  for definitional equality. The checker also preserves declaration names,
  ordered universe parameters, and the names and modes of outer arguments.
  It ignores changes of generated macro scope. A switch from `(t : ℕ)` to
  `{t : ℕ}` fails even though Lean regards the types as definitionally equal.
- All 646 original definition bodies are checked. At v1.4.0, 600 matched
  directly and 46 matched by reduction. The checker inlines the original ONS
  recursion helper and three generated numeral proofs. It redirects kernel
  projections for five structures shared with the core. The fifteen projection
  theorems that became aliases must point directly to the corresponding fields.

To reuse a built reference, pass its LeanOptML directory as the only argument.
The original LeanOCO checkout must be under its Lake packages directory.
Use `bash scripts/check_books.sh --rebuild /path/to/LeanOptML` to recompile
those sources under the current toolchain without fetching the repositories.

## Reading the scope of the proofs

* OCO Theorem 7.1 has both a [domain-only argument](../LeanOCO/Chapter07/Offline.lean#L58)
  and a version with global hypotheses. The proof guide points to the domain-only form.
* OptML §10.4.2 discusses a general conditional sampling model. The
  [full sampled Newton run](../LeanOptML/Sampled.lean#L94) uses independent,
  uniform draws from finite populations at the successive points. That proof
  covers the finite-average example. General distributions require additional work.
* MAX-CUT hardness and a random restricted-isometry estimate are external
  premises in the respective reductions. The [OptML notes](LeanOptML/Book.md#reading-the-statements)
  identify the hypotheses and the scope of the additional deterministic proofs.
* Formal verification checks the Lean statements. Selected statements in both
  books were also compared to the PDFs. This does not certify every sentence,
  exercise, citation or computational cost claim.

The [link map](proof-links/proofs.tsv) records destinations for the original PDFs.
The two archived repositories preserve those earlier links. The rebuilt PDFs link
directly to LeanRegret v1.0.0. The [migration notes](proof-links/README.md)
explain the choice of proof for OCO Theorem 7.1.

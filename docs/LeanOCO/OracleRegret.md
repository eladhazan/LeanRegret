# Regret minimization with an oracle

Forthcoming Chapter 14 of *Introduction to Online Convex Optimization*. The
[Version 3.0 index](Book.md) covers Chapters 1–13. On the current branch,
import [this chapter](../../LeanOCO/OracleRegret.lean) separately or use
the combined import `LeanRegret.All`.

```lean
import LeanOCO.OracleRegret
open LeanOCO.OracleRegret

#check hazan_koren
#check gaussian_stability
#check oracle_ftpl
#check oracle_cube
```

| Book item | Declaration | Guarantee |
| --- | --- | --- |
| Theorem 14.1 | [Hazan–Koren lower bound](../../LeanOCO/OracleRegret/Probes.lean#L273) | Some fixed instance requires expected time greater than $\sqrt N/40$ for expected average regret below $1/2$. |
| Algorithm 40 | [Play](../../LeanOCO/OracleRegret/FTPL.lean#L42) and [oracle specification](../../LeanOCO/OracleRegret/Comparison.lean#L26) | One approximate minimization of the perturbed past sum per round. |
| Theorem 14.2 | [Gaussian FTPL](../../LeanOCO/OracleRegret/FTPL.lean#L156) | Expected regret at most $2GD\sqrt{dT}+\sum_t\varepsilon_t$. |
| Lemma 14.3 | [Stability](../../LeanOCO/OracleRegret/Stability.lean#L113) | The expected cost difference from the exact leader through round $t$ is at most $4G^2W/\sigma+\varepsilon_t$. |
| Corollary 14.4 | [Binary experts](../../LeanOCO/OracleRegret/FTPL.lean#L175) | An exact oracle gives expected average regret at most $2d/\sqrt T$ on $2^d$ experts. |

## What the learner can observe

The [two-expert example](../../LeanOCO/OracleRegret/Examples.lean#L64)
gives regret $T/2$ for even $T$. The harder instance has one hidden mark
in each of $\lfloor\sqrt N\rfloor$ blocks. The [last mark](../../LeanOCO/OracleRegret/Matrix.lean#L114)
pays zero on every round. The [weighted oracle](../../LeanOCO/OracleRegret/Matrix.lean#L169)
returns the least minimizing index for every choice of positive weights
on the query support.

A [run](../../LeanOCO/OracleRegret/Probes.lean#L40) records the writes,
predictions and previously revealed columns for a fixed random seed. Each
index written costs time, including during preprocessing. The learner can
reuse lists and even see the marked bit of each written index. Changing
an unseen mark [preserves the next write](../../LeanOCO/OracleRegret/Probes.lean#L63)
when all previous observations agree. Counting the possible locations of
that mark bounds the chance of an early hit. The theorem allows any seed
distribution with integrable cost and running time on each instance.

Why does a linear perturbation help? With zero-based indices the
[bit weights](../../LeanOCO/OracleRegret/Cube.lean#L71) give exactly $i/N$.
Subtracting this quantity from the first loss [identifies the perfect expert](../../LeanOCO/OracleRegret/Matrix.lean#L234).

## From one round to regret

The costs are fixed in advance and Lipschitz on a nonempty compact subset
of a finite-dimensional real inner product space. The oracle is measurable
in its perturbation. Its error is measured against the **global** minimum.
Convexity is unnecessary.

The proof uses the [FTL–BTL lemma from Chapter 5](../../LeanOptimization/Regularization/Leader.lean#L22)
with initial cost $-\langle z,u\rangle$. For each [fixed perturbation](../../LeanOCO/OracleRegret/FTPL.lean#L53),
compare the predictions with exact leaders that have seen the current cost.
Breaking ties by the smallest current cost makes the
[leader's cost measurable](../../LeanOCO/OracleRegret/LeaderCost.lean#L22).
In expectation the [leaders pay at most](../../LeanOCO/OracleRegret/FTPL.lean#L84)
the best fixed cost plus $\sigma W$, where $W$ is the
[Gaussian width](../../LeanOCO/OracleRegret/Potential.lean#L154).

For [stability](../../LeanOCO/OracleRegret/Stability.lean#L113), evaluate the two
successive perturbed objectives at the prediction and the exact leader,
then [interchange the points](../../LeanOCO/OracleRegret/Stability.lean#L24).
An auxiliary independent Gaussian appears only in this proof.
[Adding the bounds](../../LeanOCO/OracleRegret/FTPL.lean#L104) gives expected regret at most
$(\sigma + 4G^2T/\sigma)W+\sum_t \varepsilon_t$.
For fixed costs and fixed oracle maps, the expected bound also holds
[with one Gaussian draw reused across rounds](../../LeanOCO/OracleRegret/FTPL.lean#L192).

The [work estimate](../../LeanOCO/OracleRegret/FTPL.lean#L203) counts Gaussian draws,
scalings, copies of past column indices, oracle calls and predictions as unit
operations. The cost of solving a global optimization problem is external.

## Training with a fixed perturbation

Averaging [stochastic gradients](../../LeanOCO/OracleRegret/Training.lean#L30)
over the training example gives the gradient of the perturbed average.
An error of $\delta$ on the average of $m$ examples
[becomes](../../LeanOCO/OracleRegret/Training.lean#L45) $m\delta$ on the sum.
The [tolerance budget](../../LeanOCO/OracleRegret/Training.lean#L56)
for $\varepsilon_t=1/\sqrt t$ is at most $2\sqrt T$.
The [endpoint example](../../LeanOCO/OracleRegret/Examples.lean#L92)
exhibits a strict local minimum with global gap $2z$.

Run `bash scripts/check.sh` from the repository root to build, audit and
replay the proofs. The [chapter audit](../../tests/OracleRegret.lean)
checks the new namespace separately. The exercises are outside this index.

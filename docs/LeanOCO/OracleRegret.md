# Regret minimization with an oracle

[Chapter 14 · Version 3.0 PDF](https://www.ehazan.com/oco/OCO-v3.0.pdf#page=239) · [Lean sources](../../LeanOCO/OracleRegret) · [Exercise proofs](../OCOSolutions/README.md#chapter-14)

The [book import](../../LeanOCO.lean) includes this chapter. To work on it separately, use

```lean
import LeanOCO.OracleRegret
open LeanOCO.OracleRegret

#check hazan_koren_le
#check gaussian_stability
#check oracle_ftpl_exact
#check oracle_ftpl
#check ball_lower
#check lipschitz_lower
#check oracle_cube
#check oracle_cube_half
```

| Book item | Declaration | Guarantee |
| --- | --- | --- |
| Theorem 14.1 | [Hazan–Koren lower bound](../../LeanOCO/OracleRegret/Probes.lean#L283) | Some fixed instance requires expected time greater than $\sqrt N/40$ for expected average regret at most $1/2$. |
| Algorithm 40 | [Play](../../LeanOCO/OracleRegret/FTPL.lean#L42) and [oracle specification](../../LeanOCO/OracleRegret/Comparison.lean#L26) | One exact minimization of the perturbed past sum per round. |
| Theorem 14.2 | [Exact Gaussian FTPL](../../LeanOCO/OracleRegret/Exact.lean#L24) | Expected regret at most $2GD\sqrt{dT}$. |
| Remark | [Approximate oracle](../../LeanOCO/OracleRegret/FTPL.lean#L156) | Expected regret at most $2GD\sqrt{dT}+\sum_t\varepsilon_t$. |
| Lemma 14.3 | [Stability](../../LeanOCO/OracleRegret/Stability.lean#L113) | The expected cost difference from the exact leader through round $t$ is at most $4G^2W/\sigma+\varepsilon_t$. |
| Corollary 14.4 | [Cube vertices](../../LeanOCO/OracleRegret/FTPL.lean#L175) | An exact oracle gives expected average regret at most $2d/\sqrt T$ on $2^d$ experts. |
| Theorem 14.5 | [Euclidean ball](../../LeanOCO/OracleRegret/Minimax.lean#L153) and [finite packing](../../LeanOCO/OracleRegret/Minimax.lean#L124) | Some fixed sequence forces expected regret at least $GD\min\{T,\sqrt{dT}\}/20$. |

## What the learner can observe

In the introduction, [uniform concentration](../../LeanOCO/Chapter09/MeasureERM.lean#L49)
and [empirical risk minimization](../../LeanOCO/Chapter09/MeasureERM.lean#L84)
give the statistical guarantee with failure probability at most $0.01$.
[Repeating one cost](../../LeanOCO/OracleRegret/Examples.lean#L114)
bounds the best iterate's suboptimality by the average regret.

The [two-expert example](../../LeanOCO/OracleRegret/Examples.lean#L64)
gives regret $T/2$ for even $T$. The harder instance has one hidden mark
in each of $\lfloor\sqrt N\rfloor$ blocks. The [last mark](../../LeanOCO/OracleRegret/Matrix.lean#L114)
pays zero on every round. [Figure 14.1](../../LeanOCO/OracleRegret/Matrix.lean#L267)
shows when each marked expert starts paying one. The [weighted oracle](../../LeanOCO/OracleRegret/Matrix.lean#L169)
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

Each expert corresponds to [one vertex](../../LeanOCO/OracleRegret/Cube.lean#L50)
of the unit cube. With zero-based indices the
[bit weights](../../LeanOCO/OracleRegret/Cube.lean#L71) give exactly $i/N$.
Subtracting this quantity from the first loss [identifies the perfect expert](../../LeanOCO/OracleRegret/Matrix.lean#L234).

## From one round to regret

The costs are fixed in advance and Lipschitz on a nonempty compact subset
of a finite-dimensional real inner product space. The oracle is measurable
in its perturbation. Its error is measured against the **global** minimum.
Convexity is unnecessary. The [two-vertex example](../../LeanOCO/OracleRegret/Examples.lean#L126)
shows that adding a linear term can reverse a strict preference shared by
every mixture of the original columns.

The proof uses the [FTL–BTL lemma from Chapter 5](../../LeanOptimization/Regularization/Leader.lean#L24)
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

## Comparing the two oracles at the same accuracy

[Opposite vertices](../../LeanOCO/OracleRegret/Cube.lean#L112) are $\sqrt d$ apart.
[Distinct vertices](../../LeanOCO/OracleRegret/Cube.lean#L119) are at least one
unit apart, so every cost in $[0,1]$ is [1-Lipschitz](../../LeanOCO/OracleRegret/Cube.lean#L129).
For $d\ge 1$ and $T=16d^2$, the [upper bound](../../LeanOCO/OracleRegret/Cube.lean#L152)
equals $1/2$. The [perturbed oracle](../../LeanOCO/OracleRegret/FTPL.lean#L218)
therefore achieves the same target as in Theorem 14.1. For the original oracle,
the [regret and time inequality](../../LeanOCO/OracleRegret/Probes.lean#L239)
still gives the lower bound when the expected average regret equals $1/2$.

The [work estimate](../../LeanOCO/OracleRegret/FTPL.lean#L203) counts Gaussian draws,
scalings, copies of past column indices, oracle calls and predictions as unit
operations. At $T=16d^2$ this takes [at most $544d^4$ operations](../../LeanOCO/OracleRegret/ExpertWork.lean#L49).
With full information, [Hedge](../../LeanOCO/OracleRegret/ExpertWork.lean#L16)
at learning rate $1/4$ achieves the same target in $16d$ rounds, with
[$16d\,2^d$ weight updates](../../LeanOCO/OracleRegret/ExpertWork.lean#L44)
in the usual implementation. Solving the global optimization problem
inside the oracle is outside the unit-cost accounting.

## Worst-case optimality

For an exact oracle, setting $\sigma=2G\sqrt T$ gives the
[width bound](../../LeanOCO/OracleRegret/Exact.lean#L34) $4GW\sqrt T$.
The [per-round bound](../../LeanOCO/OracleRegret/Exact.lean#L50) of $GD$
also gives the right order for $T<d$.

A [Euclidean packing](../../LeanOCO/OracleRegret/Packing.lean#L72)
provides $2^d$ decisions at pairwise distance at least $D/4$.
[Independent sign blocks](../../LeanOCO/OracleRegret/SignBlocks.lean#L76)
reuse the Chapter 3 random walk. A [sign-preserving extension](../../LeanOCO/OracleRegret/Extension.lean#L49)
averages a Lipschitz extension and the negative of the extension of the
negated values. This makes the two losses cancel at every point of the
ball. The [same argument](../../LeanOCO/OracleRegret/Minimax.lean#L54)
works on any compact metric space containing the packing.

The learner sees every previous loss
and may use a single random seed throughout. The sequence is fixed
before the seed is drawn. The worst-case rate is sharp even on
a convex decision set. An individual domain can be easier.

## Exercises

1. [Coordinate examples](../../LeanOCO/OracleRegret/Coordinates.lean#L47) implement
   a linear perturbation with at most $d$ extra examples in at most one query.
2. The [first half of the coordinates](../../LeanOCO/OracleRegret/BlockPerturbation.lean#L18)
   encode the block. The [sharp tolerance](../../LeanOCO/OracleRegret/BlockPerturbation.lean#L67)
   is $\varepsilon<1/n$.
3. The [Gaussian width of a finite set](../../LeanOCO/OracleRegret/FiniteWidth.lean#L94)
   gives a [regret bound](../../LeanOCO/OracleRegret/FiniteWidth.lean#L113) of
   $4GD\sqrt{T\ln N}$ for $N$ weight vectors.

4. [The value of a zero-sum game](../../LeanOCO/OracleRegret/HiddenGame.lean#L332). The last mark
   gives a [pure saddle](../../LeanOCO/OracleRegret/HiddenGame.lean#L58). The same [best response](../../LeanOCO/OracleRegret/HiddenGame.lean#L106)
   works for both players. The model counts written indices and calls, allows
   reuse of lists and grants a free mark after each step. Until a lucky guess,
   all [oracle replies](../../LeanOCO/OracleRegret/HiddenGame.lean#L174) agree for both bits.
   Coupling the two runs gives [expected time at least $n/60$](../../LeanOCO/OracleRegret/HiddenGame.lean#L297)
   on a fixed zero-bit instance, where $n$ is the integer square root of $N$.

## Supplementary results on training with a fixed perturbation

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
checks the chapter and all four exercises together.

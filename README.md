# LeanRegret

**Optimization, online learning and control in Lean 4**

LeanRegret is a library of machine-checked proofs of regret and convergence bounds.
It includes formal statements, proofs and exercise solutions for three textbooks.

[Search the proofs](https://www.ehazan.com/LeanRegret/) · [Verify the results](docs/Verification.md) · [Contribute](CONTRIBUTING.md)

| Read | Proof index | Lean import |
| --- | --- | --- |
| [*Introduction to Online Convex Optimization*, Version 3.0 (PDF)](https://arxiv.org/pdf/1909.05207v4) · [arXiv v4](https://arxiv.org/abs/1909.05207v4) · [Hosted PDF](https://www.ehazan.com/oco/OCO-v3.0.pdf) | [Chapters 1–14](docs/LeanOCO/Book.md) | `import LeanOCO` |
| [OCO exercise solutions (PDF)](https://www.ehazan.com/oco/solutions/OCO-Solutions.pdf) | [All 79 exercises](docs/OCOSolutions/README.md) | `import OCOSolutions` |
| [*Optimization for Machine Learning*, Version 1.0 (PDF)](https://www.ehazan.com/optml/OptML-v1.0.pdf) | [Chapters 1–11](docs/LeanOptML/Book.md) | `import LeanOptML` |
| [OptML exercise solutions (PDF)](https://www.ehazan.com/optml/solutions/OptML-Solutions.pdf) | [26 exercises and two in-text proofs](docs/OptMLSolutions/README.md) | `import OptMLSolutions` |
| [*Introduction to Online Control*, Version 1.3 (PDF)](https://www.ehazan.com/control/Online-Control-v1.3.pdf) | [Chapters 1–15 and Appendix A](docs/OnlineControl.md) | `import LeanControl` |
| [Control exercise solutions (PDF)](https://www.ehazan.com/control/solutions/Control-Solutions.pdf) | [All 67 exercises](docs/ControlSolutions.md) | `import ControlSolutions` |
| Shared mathematics | [Examples from all three books](docs/LeanOCO/Index.md#shared-proofs) | `import LeanRegret` |
| Entire project | [Verification and scope](docs/Verification.md) | `import LeanRegret.All` |

All three books use the [same proof](LeanOptimization/FirstOrder/Convex.lean#L100)
of the projected gradient descent bound. [OCO Theorem 3.1](LeanOCO/Chapter03/OGD.lean#L119)
gives the coefficient $3/2$, which implies the coefficient $3$ in
[OptML Theorem 4.2](LeanOptML/Chapter04.lean#L69).
[Control Theorem 6.1](LeanControl/ChapterSix.lean#L27) takes the supremum over
admissible loss sequences and keeps the coefficient $3/2$.

[OCO Chapter 14](docs/LeanOCO/OracleRegret.md) compares two optimization oracles
on the same set of experts. It uses the [FTL–BTL lemma](LeanOptimization/Regularization/Leader.lean#L24)
from Chapter 5 and includes [all four exercises](docs/OCOSolutions/README.md#chapter-14).

The [OCO exercise index](docs/OCOSolutions/README.md) links each solution to
its exact Lean statements. It includes both proofs of the
[mixed-feedback lower bound](docs/OCOSolutions/MixedFeedback.md) in 6.2
and the [log-free one-query bound](docs/OCOSolutions/OneQuery.md) in 6.5.
For the five experiments, the PDF reports the numerical results and Lean
verifies the listed mathematical steps.

[Selected OptML exercise results](docs/LeanOptML/Exercises.md) include projected
descent with unknown diameter and gradient bound, Moore–Penrose inverses for
singular AdaGrad metrics, rectangular nuclear norm identities and Frobenius
projections onto rank constraints and nuclear norm balls.

[Ball smoothing](docs/LeanOCO/Chapter06.md#varying-the-radius-and-centering-the-estimator)
now covers derivatives in the center and radius, a two-radius comparison
for bounded convex losses and variance bounds for centered sphere estimates.
Import `LeanOCO` to use these results.

## New in v1.4.0

The [control exercise index](docs/ControlSolutions.md) pairs each written solution
with its formal results and assumptions. For example, [Exercise 6.2](docs/ControlSolutions.md#ex-6.2)
derives the $2T+1$ affine pieces of a scalar control law. In higher dimensions
it gives an upper bound of $3^T$ and an example attaining it. [Exercise 15.2](docs/ControlSolutions.md#ex-15.2)
connects Gaussian filtering with finite-horizon optimal control.

The book and Exercises 8.1–8.2 share a [finite-horizon regret bound](LeanControl/Unknown.lean#L126)
for a common initial state of norm at most $J$. The original zero-start
statement follows by setting $J=0$.

For adaptive stochastic gradients, [`IsProjectedRun.stronglyMeasurable_of_step`](LeanOptimization/FirstOrder/Conditional.lean#L51)
lets the oracle use measurability of the current iterate. The
[least-squares example](examples/LeastSquares.lean#L155) now only needs to check the fresh response
at each step. The original `IsProjectedRun.stronglyMeasurable` remains available.

## Previously in v1.3.0

[One potential estimate](docs/Potential.md) now underlies weighted OGD,
AdaGrad, online Newton and two square-loss bounds. The shared library includes
[fixed-step OGD](LeanOptimization/FirstOrder/Fixed.lean) and
[matrix Azuma](LeanOptimization/Matrix/MartingaleAzuma.lean).

[Projected SGD](LeanOptimization/FirstOrder/Conditional.lean) accepts a
filtration, conditional unbiasedness and a second-moment bound. The
[least-squares example](examples/LeastSquares.lean) proves the entire bound
$9/\sqrt{T}$ for independent binary responses on the interval $[-1,1]$.

Use `import LeanControl` for the third book. The old umbrella import remains
available. See the [module changes](docs/OnlineControl.md) and
[compatibility checks](docs/Verification.md#compatibility-after-v120).
The [v1.2.0 release](https://github.com/eladhazan/LeanRegret/releases/tag/v1.2.0)
preserves the three books before this reorganization.

## Use LeanRegret

With Lean 4.35.0, add the following dependency to `lakefile.toml`, run
`lake update LeanRegret` and import the collection you need.

```toml
[[require]]
name = "LeanRegret"
git = "https://github.com/eladhazan/LeanRegret.git"
rev = "v1.4.0"
```

For the 67 control exercises, use `import ControlSolutions`. For all three
books and their exercise collections, use `import LeanRegret.All`.
To import the shared mathematics alone, use `import LeanRegret`.

For ongoing work use `rev = "main"` and commit the resulting
`lake-manifest.json` to pin the exact source revision.
The v1.1.0 tag preserves the first 75 OCO exercise proofs and an earlier
version of Chapter 14. Use `rev = "v1.0.0"` to reproduce the original two-book release.

## Build and check

Use [elan](https://lean-lang.org/install/), Git, Bash 4 or later, and Python 3.10+.
From the checkout root run

```sh
bash scripts/check.sh
```

The default target compiles all three books, all three exercise collections and the shared library. The script also
checks the declaration types against the original editions, audits axioms,
tests the proof links and replays the compiled proofs with Lean's kernel.
See the [verification guide](docs/Verification.md) for the scope of these checks.

For just the shared mathematics, run `lake build LeanRegret`. Existing
`LeanOptimization` imports continue to work. The shared library uses Mathlib.
The books also use [Lemmata](https://github.com/ZIB-IOL/lemmata) for
Frank–Wolfe. The [manifest](lake-manifest.json) pins the external dependencies.

```lean
import LeanRegret
open LeanOptimization

#check IsProjectedRun.convex_regret
#check IsProjectedRun.fixed_regret
#check uniformAverage_conditional_bound
#check Sampling.ControlRun.gap
#check OnlineNewton.Run.regret_logdet
```

## Shared results

| Topic | What the proofs share | Start here |
|---|---|---|
| Projected descent | One weighted inequality for regret, deterministic descent and SGD | [Weighted](LeanOptimization/FirstOrder/Weighted.lean) |
| Simplex projection | Thresholded coordinates, arbitrary total mass and a squared-distance certificate | [Simplex](LeanOptimization/FirstOrder/Simplex.lean) |
| Mirror descent | One projection step, with separate bounds for the two orientations of the Bregman divergence | [Mirror](LeanOptimization/Regularization/Mirror.lean) |
| Follow the regularized leader | Prefix minimization, stability, and the precise equivalence with lazy mirror descent | [Leader](LeanOptimization/Regularization/Leader.lean) |
| AdaGrad | One changing-metric inequality for diagonal and full matrices, including singular cases | [Metric](LeanOptimization/Adaptive/Metric.lean) · [Fixed benchmarks](LeanOptimization/Adaptive/Benchmark.lean) |
| Trace constraints | Any positive trace budget, including singular metrics with the range condition. The minimizer is unique for nonzero input. | [Positive definite](LeanOptimization/Adaptive/TraceBudget.lean) · [Moore–Penrose](LeanOptimization/Adaptive/Pseudoinverse.lean#L121) |
| Adaptive observations | Compare forecasts through one common reference transition | [Squared forecasts](LeanOptimization/Sampling/AdaptiveComparison.lean) |
| Regret to convergence | Weighted averages, random iterates, random regret bounds and biased oracle errors | [Online to batch](LeanOptimization/Reductions/OnlineToBatch.lean) · [Oracle](LeanOptimization/Reductions/Oracle.lean) |
| High probability | Weighted concentration for two dependent sampling gaps on one filtration | [Bounded noise](LeanOptimization/Reductions/Bounded.lean) |
| Online Newton | Positive definite initial metrics, leverage costs and exp-concave losses | [Potential](LeanOptimization/SecondOrder/OnlineRun.lean) · [Regret](LeanOptimization/SecondOrder/OnlineNewton.lean) |
| Local Newton | Two damping policies, inexact directions and changing preconditioners | [Local](LeanOptimization/SecondOrder/Local.lean) · [Preconditioned](LeanOptimization/SecondOrder/Preconditioned.lean) |
| Conditional gradients | Clipped schedules with approximate or delayed oracles | [Frank–Wolfe](LeanOptimization/FrankWolfe/ConditionalGradient.lean) |
| Acceleration | Coupled updates, last iterates, stochastic directions and restarts | [Fast](LeanOptimization/Acceleration/Fast.lean) · [Restart](LeanOptimization/Acceleration/Restart.lean) |
| Variance reduction | Exact component variance, projected epochs and geometric contraction | [Estimator](LeanOptimization/VarianceReduction/Estimator.lean) · [SVRG](LeanOptimization/VarianceReduction/SVRG.lean) |

## Combining acceleration and variance reduction

For a finite sum with mean gradient $g$, sample a fresh uniform component $i$
and use $d=g_i(x)-g_i(c)+g(c)$. The query $x$ and anchor $c$ may depend on
earlier samples. Define

$$
V(c,x)=\mathbb E_i\lVert g_i(x)-g_i(c)\rVert^2-\lVert g(x)-g(c)\rVert^2.
$$

For the [coupled update](LeanOptimization/Acceleration/Fast.lean) with fixed
initialization, a global supporting model and smoothness at most $L/2$,
the [finite-sum theorem](LeanOptimization/Sampling/Accelerated.lean) gives

$$
(T+1)^2\,\mathbb E[f(y_T)-f(u)]
\le 2L\lVert z_0-u\rVert^2+
\frac{1}{L}\sum_{t=0}^{T-1}(t+2)^2\,\mathbb E[V(c_t,x_t)].
$$

Here $u$ is a minimizer, $T>0$ and $L>0$. [Resampling one letter](LeanOptimization/Sampling/Fresh.lean)
proves centering against the dual iterate. Only the anchor rule requires
an explicit timing assumption. The update itself implies that the query
and dual point are chosen before the current sample. Constant offsets
$g_i(x)=g(x)+b_i$ cancel exactly. In general, the accumulated weighted
variance determines whether the bound gives acceleration.

## What changes with the schedule

* [Online Newton](LeanOptimization/SecondOrder/OnlineRun.lean) keeps the
  terminal metric distance and half the sum of squared leverage scores
  on the left of the log-determinant inequality.
* [Frank–Wolfe](LeanOptimization/FrankWolfe/Schedule.lean) with
  $\sigma_t=\min(1,2H/(t+1))$ admits $H>1/2$. The recurrence coefficient
  $4H^2/(2H-1)$ improves on $4H$ for $H>1$.
* [Restarted acceleration](LeanOptimization/Acceleration/Restart.lean) with
  phase lengths $8\cdot 2^r$ gives $32LD^2/(N+8)^2$ at completed phases,
  where $D$ is initial distance and $N$ counts gradients. Here $L$ is the
  usual smoothness constant. The leading coefficient is minimal under the
  two sufficient conditions of this restart proof.
* [SVRG](LeanOptimization/VarianceReduction/SVRG.lean) with a uniform
  pre-update next anchor halves the expected gap per epoch of length
  $T\ge 64L/\alpha$ under quadratic growth, stationarity, support toward
  the optimum and expected smoothness.

## Stochastic AdaGrad from regret

The [two convergence proofs](LeanOptimization/Reductions/Adaptive.lean)
combine the same stochastic reduction with different pathwise regret bounds.
Let $S_T$ be the positive semidefinite square root of the sum of the observed
gradient outer products. For the diagonal variant take the square root after
discarding off-diagonal entries. With step $D/\sqrt{2}$ and $T>0$,

$$
\mathbb E[f(\bar x_T)]-f(u)
\le \frac{\sqrt{2}D}{T}\,\mathbb E[\operatorname{tr}(S_T)].
$$

Here $D$ bounds the Euclidean diameter for the full metric and the
coordinatewise diameter for the diagonal one. The objective is convex.
The oracle error paired with $x_t-u$ must have mean zero at every round.
The proof requires integrability of these pairings, the output loss and
the terminal trace. It retains the realized trace through integration.
[Existence on compact sets](LeanOptimization/Adaptive/Benchmark.lean)
is pathwise. A stochastic application must supply a valid random run.

## A weighted confidence bound

Write $W=\sum_t w_t>0$ and $V=\sum_t w_t^2$ for deterministic nonnegative
weights. Suppose the weighted observed regret against $u$ is bounded by
$B(\omega)$. If the population-minus-observed losses for both decisions
and comparator are conditionally centered and bounded in absolute value
by one, the weighted average has convex population risk at most

$$
L(u)+\frac{B(\omega)}{W}+\frac{\sqrt{8V\log(1/\delta)}}{W}
$$

except on a set of probability at most $\delta$, for $0<\delta\le1$.
The proof controls the difference of the two gaps directly. They may use
the same observation. With equal weights this gives $\sqrt{8\log(1/\delta)/T}$
and implies the bound in OCO Theorem 9.5.

## Projected descent

The table uses one-based rounds. In Lean, `x 0` is the first decision, `g 0`
is the first oracle response and `x T` is the final updated point.
Both averages use the first $T$ decisions.

| Guarantee | Step $\eta_t$ | Bound | Lean proof |
|---|---|---|---|
| Convex regret | $D/(G\sqrt{t})$ | $3GD\sqrt{T}/2$ | [convex_regret](LeanOptimization/FirstOrder/Convex.lean) |
| Strongly convex regret | $1/(\alpha t)$ | $\sum_t \lVert g_t\rVert^2/(2\alpha t)$ | [strong_observed](LeanOptimization/FirstOrder/Strong.lean) |
| Same, with bounded gradients | $1/(\alpha t)$ | $G^2(1+\log T)/(2\alpha)$ | [strong_regret](LeanOptimization/FirstOrder/Strong.lean) |
| Convex SGD, uniform average | $D/(G\sqrt{t})$ | $3GD/(2\sqrt{T})$ in expectation | [uniformAverage_expected_bound](LeanOptimization/FirstOrder/Uniform.lean) |
| Strongly convex descent, weights $t$ | $2/(\alpha(t+1))$ | $2G^2/(\alpha(T+1))$ | [linearAverage_bound](LeanOptimization/FirstOrder/Averaging.lean) |
| Strongly convex SGD, weights $t$ | $2/(\alpha(t+1))$ | $2G^2/(\alpha(T+1))$ in expectation | [linearAverage_expected_bound](LeanOptimization/FirstOrder/Stochastic.lean) |

Here $D$ bounds the distance to the comparator in the convex regret proof
and the diameter in the convex SGD proof. The strongly convex results need
no diameter bound. For weighted SGD the second moments only have to satisfy
$\sum_t \mathbb E\lVert g_t\rVert^2 \le TG^2$. The stochastic statements
specify integrability and a centered error pairing at the actual query
against a fixed comparator. They allow dependence across rounds.

### The shared argument

Fix a feasible comparator $u$ and write $d_t=\lVert x_t-u\rVert$.
Suppose the quantity of interest $r_t$ satisfies
$r_t+\mu_t d_t^2/2\le\langle g_t,x_t-u\rangle$.
Take nonnegative weights $w_t$ and potential coefficients $p_t$ with
$2\eta_t p_{t+1}=w_t$. The [weighted inequality](LeanOptimization/FirstOrder/Weighted.lean)
is

$$
\sum_{t=1}^T w_t r_t + p_{T+1}d_{T+1}^2
\le p_1 d_1^2 +
\sum_{t=1}^T \left[
\left(p_{t+1}-p_t-\frac{w_t\mu_t}{2}\right)d_t^2
+\frac{w_t\eta_t}{2}\lVert g_t\rVert^2\right].
$$

For constant curvature $\alpha$, weights $w_t=1$ give
$p_{t+1}=\alpha t/2$, and weights $w_t=t$ give
$p_{t+1}=\alpha t(t+1)/4$. Both start at $p_1=0$ and cancel the distance
term exactly. For convex losses the distance term is bounded using $D$.
For stochastic gradients, include the error pairing in $r_t$ and integrate
the inequality after summation.

## Why the stochastic assumption matters

Suppose we weaken the noise assumption to $\mathbb E[g_t-\nabla f(x_t)]=0$
at each time. The [three-round counterexample](examples/DependentNoise.lean)
uses $f(x)=x^2/2$, $x_1=0$ and a single fair sign $s$ as the gradient
in every round. The plays are $0,-s,-5s/3$. The mean error vanishes
at each time and every sampled squared norm is one. But at the second
play the mean error paired with $x_2-0$ is $-2$. With weights $1,2,3$
the expected gap is $49/72$, exceeding the proposed bound of $1/2$.
This explains why the proof checks the pairing at the random query.

## Contributing

A contribution can begin with a new inequality, a simpler proof, a book example
or a correction to a hypothesis. Start with [the contributor guide](CONTRIBUTING.md).
The [source audit](docs/Audit.md) describes the original results and the
[verification guide](docs/Verification.md) explains the combined checks.

Developed from Elad Hazan’s textbooks with assistance from OpenAI Codex.

## License

Elad Hazan’s Lean code, including all three textbook formalizations, is available
under the [Apache License 2.0](LICENSE). The books and third-party materials
have separate terms. See [source credits and license scope](NOTICE.md).

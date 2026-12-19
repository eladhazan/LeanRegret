# LeanOptimization

[![Lean checks](https://github.com/eladhazan/LeanOptimization/actions/workflows/lean.yml/badge.svg)](https://github.com/eladhazan/LeanOptimization/actions/workflows/lean.yml)
[Proofs](LeanOptimization) · [Book compatibility](tests) · [Source audit](docs/Audit.md)

**Lean 4 proofs of regret and convergence for first-order optimization.**
The library depends on Mathlib. Its first applications are
[Introduction to Online Convex Optimization](https://github.com/eladhazan/LeanOCO)
and [Optimization for Machine Learning](https://github.com/eladhazan/LeanOptML).
The [compatibility tests](tests) prove 147 original book statements at their
exact Lean types.

| Topic | What the proofs share | Start here |
|---|---|---|
| Projected descent | One weighted inequality for regret, deterministic descent and SGD | [Weighted](LeanOptimization/FirstOrder/Weighted.lean) |
| Mirror descent | One projection step, with separate bounds for the two orientations of the Bregman divergence | [Mirror](LeanOptimization/Regularization/Mirror.lean) |
| Follow the regularized leader | Prefix minimization, stability, and the precise equivalence with lazy mirror descent | [Leader](LeanOptimization/Regularization/Leader.lean) |
| AdaGrad | One changing-metric inequality for diagonal and full matrices, including singular cases | [Metric](LeanOptimization/Adaptive/Metric.lean) · [Fixed benchmarks](LeanOptimization/Adaptive/Benchmark.lean) |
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

## Check the proofs

Install [Lean via elan](https://lean-lang.org/install/), Git and Bash.
The 0.2.0 release candidate pins Lean 4.35.0 and the Mathlib revision shared by the books.

```sh
git clone https://github.com/eladhazan/LeanOptimization.git
cd LeanOptimization
bash scripts/check.sh
```

The check builds the library, audits declarations for unexpected axioms,
verifies 42 proof dependencies and replays
the compiled modules with `leanchecker`. It also checks the three-round
counterexample. The only permitted axioms are
`propext`, `Classical.choice` and `Quot.sound`.

```lean
import LeanOptimization
open LeanOptimization

#check IsProjectedRun.weighted
#check IsProjectedRun.strong_observed
#check lazy_iff_leader
#check Adaptive.OracleModel.full
#check OnlineToBatch.bounded_confidence
#check Sampling.ControlRun.gap
#check OnlineNewton.Run.regret_logdet
#print axioms Adaptive.OracleModel.diagonal
```

For the separate two-book test, run `bash scripts/check_books.sh` with
Python 3.10 or later. It uses temporary pinned sources, reproduces the
[inventory](docs/audit-snapshot.json) and compiles [the original theorem
types](tests). Neither book needs to change to run this test.

## Scope and credits

The [audit](docs/Audit.md) records the source revisions, assumptions and
migration checks. Book-specific names, numbering and exposition live in
the book repositories. Only Mathlib is needed to import the library.

Developed from Elad Hazan’s two textbooks with assistance from OpenAI Codex.
The original library code is distributed under [Apache 2.0](LICENSE).
External dependencies and the two books retain their own terms.

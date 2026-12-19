# LeanOptimization

[![Lean checks](https://github.com/eladhazan/LeanOptimization/actions/workflows/lean.yml/badge.svg)](https://github.com/eladhazan/LeanOptimization/actions/workflows/lean.yml)
[Proofs](LeanOptimization/FirstOrder) · [Book compatibility](tests/Books.lean) · [Source audit](docs/Audit.md)

**One projected gradient inequality gives both regret and convergence bounds.**
The Lean 4 proofs work in real inner product spaces. They keep the observed
squared gradient norms until the last step, where a deterministic bound or
a stochastic moment estimate can be used.

The library depends on Mathlib. Its first applications are [Introduction to
Online Convex Optimization](https://github.com/eladhazan/LeanOCO) and
[Optimization for Machine Learning](https://github.com/eladhazan/LeanOptML).
The separate compatibility test imports the two books and gives fresh proofs
of ten of their existing Lean statements at the original types.

## What the same proof gives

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

## The shared argument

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
The package pins Lean 4.35.0 and the Mathlib revision shared by the books.

```sh
git clone https://github.com/eladhazan/LeanOptimization.git
cd LeanOptimization
bash scripts/check.sh
```

The check builds the library, audits declarations for unexpected axioms,
checks that all six bounds depend on the common inequality and replays
the compiled modules with `leanchecker`. It also checks the three-round
counterexample. The only permitted axioms are
`propext`, `Classical.choice` and `Quot.sound`.

```lean
import LeanOptimization
open LeanOptimization

#check IsProjectedRun.weighted
#check IsProjectedRun.strong_observed
#print axioms linearAverage_expected_bound
```

For the separate two-book test, run `bash scripts/check_books.sh` with
Python 3.10 or later. It uses temporary pinned sources, reproduces the
[inventory](docs/audit-snapshot.json) and compiles [the original theorem
types](tests/Books.lean). Neither book needs to change to run this test.

## Scope and credits

This initial version covers Euclidean projected updates.
The [audit](docs/Audit.md) identifies additional opportunities for reuse,
including adaptive methods with singular metrics. The book interfaces
remain in their own repositories.

Developed from Elad Hazan’s two textbooks with assistance from OpenAI Codex.
The original library code is distributed under [Apache 2.0](LICENSE).
External dependencies and the two books retain their own terms.

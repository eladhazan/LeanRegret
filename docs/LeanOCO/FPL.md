# Follow the perturbed leader

[Hazan, *Introduction to Online Convex Optimization*, §5.5, pp. 83–90](https://arxiv.org/pdf/1909.05207v3#page=105) · [Algorithms 16–17](../../LeanOCO/Chapter05/FPL.lean) · [Upper bound](../../LeanOCO/Chapter05/FPLSharp.lean) · [Matching example](../../LeanOCO/Chapter05/FPLExample.lean)

## Theorem 5.8 and Corollary 5.9

**The smallest uniform coefficient of $DG\sqrt{L\sigma T}$ is one.** With the book's definition of translation sensitivity, the checked guarantee for every fixed $\eta>0$ is

$$
R_T(u)\le \frac{\eta LD}{4}\sum_{t=1}^T \lVert g_t\rVert_{\ast}^2+\frac{\sigma D}{\eta}.
$$

Here $D$ bounds the primal diameter of the decision set, $G$ bounds the dual norm of each gradient, and the noise $Z$ has density $p$ satisfying

$$
\mathbb E\lVert Z\rVert_{\ast}\le\sigma,\qquad
\int |p(z)-p(z-v)|\,dz\le L\lVert v\rVert_{\ast}.
$$

For positive parameters choose $\eta=2\sigma/(G\sqrt{L\sigma T})$. This gives $R_T(u)\le DG\sqrt{L\sigma T}$. A single sequence at each square horizon attains equality and rules out any smaller coefficient, even if the learner changes its choice of fixed step size.

| Algorithm | Guarantee | Lean declaration in `LeanOCO.Chapter05.FPL` |
| --- | --- | --- |
| 16, mean leader | Convex loss regret against any comparator, using supporting gradients at the plays | `Oracle.mean_regret_sharp` and `Oracle.optimal_regret` |
| 17, sampled leader | Expected regret for linear losses fixed independently of the noise | `Oracle.sampled_regret_sharp` |

Both use a fixed measurable linear minimization oracle $m$ on a bounded set. Let $w_t=\eta\sum_{s<t}g_s$. Algorithm 16 plays $\mathbb E m(Z+w_t)$, which is feasible for a closed convex domain. Algorithm 17 plays $m(Z+w_t)$ with the same draw throughout. This needs no convexity of the domain. Use the same sign of the noise at initialization and later rounds, and update the next play after observing $g_t$.

## Changes to §5.5 in Version 3.0

Version 3.0 corrects the tuning and uses Gaussian perturbations. In the earlier arXiv v3 PDF the fixed-step estimate in Theorem 5.8 is valid. Optimizing its printed right-hand side gives $2DG\sqrt{L\sigma T}$. The optimized display places $L$ outside the square root, which can fail for small $L$. In the example below, $T=1$ gives regret one for every learning rate while the printed expression is $2\sqrt{50}/50<1$.

The unit-cube example on pp. 84 and 87 needs a different sensitivity estimate. In one dimension, translating a uniform density of width $b$ by $v$ gives L¹ distance $2\min\{1,|v|/b\}$. Already for $b=1$ the minimum $L$ is two. See `box_translate`, `unit_interval_sensitivity` and `tuned_counterexample`.

## Gaussian perturbations

For $Z\sim N(0,I_n)$, the [second moment](../../LeanOCO/Chapter05/GaussianMoment.lean) is $n$, so $\mathbb E\lVert Z\rVert_2\le\sqrt n$ with strict inequality for $n>0$. The proof identifies the density with Mathlib's `stdGaussian` and uses its covariance formula.

Completing the square at $v/2$ gives $\int\sqrt{p(z)p(z-v)}\,dz=\exp(-\lVert v\rVert_2^2/8)$. The [translation proof](../../LeanOCO/Chapter05/GaussianShift.lean) uses this identity to bound the $L^1$ distance by $\lVert v\rVert_2$. Thus $L=1$ and $\sigma=\sqrt n$ are valid upper bounds. With $\eta=n^{1/4}/(G\sqrt T)$, the [Gaussian specialization](../../LeanOCO/Chapter05/Gaussian.lean) gives $2DGn^{1/4}\sqrt T$ for the mean leader.

## Why the factor is one quarter

Fix a comparator $u$ and a round with gradient $g$ and current cumulative cost $w$. Define

$$
P(s)=\mathbb E\langle Z+w+sg,m(Z+w+sg)-u\rangle,\qquad
A(s)=\mathbb E\langle g,m(Z+w+sg)-u\rangle.
$$

Two estimates give the improved constant.

1. The scalar loss on the domain has range at most $D\lVert g\rVert_{\ast}$. Subtracting the midpoint of the range leaves its expectation difference unchanged. The translation bound gives $A(0)-A(s)\le sLD\lVert g\rVert_{\ast}^2/2$ for $s\ge0$.
2. Optimality at $s$ gives $P(s)-P(r)\ge(s-r)A(s)$. Sum over $N$ equal subintervals of $[0,\eta]$, using the first estimate at each right endpoint. The result is

$$
\eta A(0)\le P(\eta)-P(0)+\frac{\eta^2 LD}{4}\left(1+\frac1N\right)\lVert g\rVert_{\ast}^2.
$$

This holds for every positive integer $N$, so the $1/N$ term can be removed. The potential increments telescope over rounds. The final potential is nonpositive and the initial potential is at least $-\sigma D$. This proves the claimed bound without differentiating the oracle or the noise density.

## Matching lower bound at every square horizon

Take $K=[0,1]$, uniform noise on $[-100,0)$, and linear losses $g_t x$. Then $D=G=1$, $\sigma=50$ and $L=1/50$. For $T=n^2$, alternate slopes $+1,-1$ for $T-n$ rounds and finish with $n$ slopes equal to $+1$. The best comparator is zero.

Write $b_t=\sum_{s<t}g_s$. The mean play is $\max\{1-\eta b_t/100,0\}$. For $r=\min\{\eta/100,1\}$, its loss is at least $g_t(1-rb_t)$ because every negative slope occurs at $b_t=1$. The sum of these lower bounds is

$$
n-\frac r2\left(b_{T+1}^2-\sum_{t=1}^T g_t^2\right)=n=\sqrt T.
$$

The tuned step $\eta=100/n$ gives equality. At this step each term in the upper bound equals $n/2$, so the coefficient $1/4$ is also tight when the initialization term is fixed. Linearity gives the same expected result for a single reused perturbation. See `square_example`, `square_lower_bound` and `square_sampled_eq`.

## Algorithm 18 and Theorem 5.10

[ExpertFPL.lean](../../LeanOCO/Chapter05/ExpertFPL.lean) treats a different noise model. Draw one independent exponential variable of rate $\eta$ per expert and subtract it from that expert's past cumulative loss. Reuse this vector for all rounds. Ties are resolved by a fixed ordering. The loss table is fixed independently of the noise, with entries in $[0,1]$.

Write $L_T$ for the learner's cumulative loss and $L_T(i)$ for expert $i$'s loss. The proof gives

$$
e^{-\eta}\mathbb E L_T \le L_T(i)+\frac{\log n}{\eta}.
$$

Increasing the winning coordinate's perturbation by one keeps that expert in the lead after adding the next loss. Exponential memorylessness gives the multiplier. For the penalty, take $q=\log(n)/\eta$. The maximum perturbation is at most $q+\sum_i(Z_i-q)_+$. The expected excesses sum to $1/\eta$, exactly canceling the expected perturbation of the comparator.

The theorem for simplex comparators follows by averaging and using $1-\eta\le e^{-\eta}$. This reduces the coefficient of $\log(n)/\eta$ in the book from four to one. The proof includes an inverse-transform construction of the exponential distribution and yields regret at most $2\sqrt{T\log n}$ at the book's tuned rate for $T>0$ and $n>1$.

The [switching estimate](../../LeanOCO/Chapter05/ExpertFPL.lean#L281) raises coordinate $i$ by its own loss $g_t(i)$. This maps a win at time $t$ to wins at both $t$ and $t+1$. Given that $i$ wins at $t$, the probability of switching is at most $1-e^{-\eta g_t(i)}\le\eta g_t(i)$. Lean proves the inequality after multiplying both sides by the probability of winning at $t$, so it also covers zero-probability events.

# Convex optimization

[Chapter 2 · Version 3.0 PDF](https://www.ehazan.com/oco/OCO-v3.0.pdf#page=41) · [Lean sources](../../LeanOCO/Chapter02)

The statements use the book's upper and lower quadratic models. Lower model parameter zero is the subgradient inequality. Positive $\alpha$ gives strong convexity, and the upper model uses smoothness parameter $\beta$. [Theorems 2.1 and 2.2](Chapter03.md#theorems-21-and-22) supply projection geometry and constrained optimality.

## Theorem 2.3 and Lemmas 2.4–2.5

[Polyak.lean](../../LeanOCO/Chapter02/Polyak.lean) defines Algorithm 3 with access to the optimal value. Write $h_t=f(x_t)-f(u)$ and $d_t=\lVert x_t-u\rVert$ for an unconstrained minimizer $u$. The step is $h_t/\lVert g_t\rVert^2$. A zero supporting gradient already certifies optimality and the iterate then stays fixed. The output is a point of least loss among $x_0,\ldots,x_T$.

Lean verifies the four comparisons between distance, gradient norm and loss gap in Lemma 2.4. [PolyakRates.lean](../../LeanOCO/Chapter02/PolyakRates.lean) proves each part of Theorem 2.3 under its applicable hypotheses.

| Assumptions | Upper bound on best gap |
| --- | --- |
| Convex, subgradients at the plays bounded by $G$ | $Gd_0/\sqrt T$ |
| Convex and $\beta$-smooth | $2\beta d_0^2/T$ |
| $\alpha$-strongly convex with bounded subgradients at the plays | $3G^2/(\alpha T)$ |
| Both curvature models with $0<\alpha\le\beta$ | $\beta d_0^2(1-\alpha/(4\beta))^T$ |

**Lemma 2.5.** The [progress inequality](../../LeanOCO/Chapter02/Polyak.lean#L157) controls the decrease in squared distance. The [first bound](../../LeanOCO/Chapter02/PolyakRates.lean#L50) and the [smooth bound](../../LeanOCO/Chapter02/PolyakRates.lean#L81) control the average of the gaps. The [third](../../LeanOCO/Chapter02/PolyakRates.lean#L163) uses the actual update, the distance decrease from strong convexity, and the final part of the sequence. The [fourth](../../LeanOCO/Chapter02/PolyakRates.lean#L91) controls the last iterate. Taking the best iterate gives the minimum of the applicable bounds.

A second proof, [`polyak_rate_strong_reciprocal`](../../LeanOCO/Chapter02/PolyakRates.lean#L289), adds the least observed gap to the scaled squared distance. With $q_t=\min_{0\le i\le T}h_i+\alpha d_t^2$, the potential $3G^2/q_t$ increases by at least $\alpha$ per step whenever the least gap is positive. This gives the same constant without a suffix or a parity case.

The geometric estimate concerns the last iterate. To see why averaging all iterates changes the rate, consider the following example. Take $f(x)=x^2/2$, $x_0=1$, $u=0$, $\alpha=\beta=G=1$ and $T=16$. The initial loss alone contributes $1/32$ to the average, which exceeds $(3/4)^{16}$. The [Lean calculation](../../LeanOCO/Chapter02/PolyakRates.lean#L247) uses the actual algorithm. The best-iterate conclusion of Theorem 2.3 is preserved.

## Theorem 2.6 and Lemma 2.7

[Descent.lean](../../LeanOCO/Chapter02/Descent.lean) constructs projected gradient descent. For Algorithm 4 at step $1/\beta$, compare the quadratic model at the new play with the feasible point $x+(\alpha/\beta)(u-x)$. This gives the contraction

$$
f(x_{T+1})-f(u)\le (1-\alpha/\beta)^T(f(x_1)-f(u)).
$$

For a minimizer $u$ this implies the printed exponential estimate, including $\alpha=\beta$. The chosen chord fraction stays in $[0,1]$ for all $0<\alpha\le\beta$.

Algorithm 5 adds a quadratic regularizer. The contraction proof, [`ridgeGD_contraction_rate`](../../LeanOCO/Chapter02/Descent.lean#L311), uses $\rho=2\beta\log(T)/T$ and step $1/(\beta+\rho)$ for $T\ge2$. The geometric bound holds against any feasible comparator, so we can compare directly to a minimizer $u$ of $f$. If $\lVert x_1-u\rVert\le D$, this gives

$$
f(x_{T+1})-f(u)\le \frac{f(x_1)-f(u)}{T}+\frac{\beta D^2\log T}{T}.
$$

For comparison, Algorithm 5 in arXiv v3 adds $\rho\lVert x-x_1\rVert^2/2$. This raises the smoothness parameter to $\beta+\rho$. To retain the printed step $1/\beta$, the proof uses a direct telescoping comparison with an error term $\rho D^2$. Setting $\rho=\beta\log T/(D^2 T)$ gives the explicit bound $\beta(D^2/2+\log T)/T$ after $T$ updates.

### Projection onto a simplex

For any threshold $\theta$, set $p_i=\max(u_i-\theta,0)$. The
[active set identity](../../LeanOptimization/FirstOrder/Simplex.lean#L40)
computes the mass of $p$, allowing ties at the threshold. Once the mass
is $m$, the [projection inequality](../../LeanOptimization/FirstOrder/Simplex.lean#L50)
gives $\lVert u-p\rVert^2+\lVert p-v\rVert^2\le\lVert u-v\rVert^2$
for every nonnegative $v$ of mass $m$. This certifies the projection
independently of the algorithm that found the threshold.

## Lemma 2.8 and ball smoothing

Let $F(x)$ be the average of $f(x+\delta v)$ over the unit ball. [UnitBall.lean](../../LeanOCO/Chapter02/UnitBall.lean) proves equality with the average over the radius-$\delta$ ball centered at $x$. The dimension is finite. We assume global $G$-Lipschitz continuity and require strong convexity only on the translated domains used in the average. This avoids imposing global strong convexity and bounded slope simultaneously.

The [integral estimates](../../LeanOCO/Chapter02/Smoothing.lean) preserve strong convexity and give $|F(x)-f(x)|\le\delta G$. A geometric argument proves the smoothness constant.

1. [BallVolume.lean](../../LeanOCO/Chapter02/BallVolume.lean) bounds the fraction of a radius-$\delta$ ball lying outside its translate by $d\lVert x-y\rVert/(2\delta)$. The intersection contains a ball about the midpoint whenever the radius minus half the displacement is nonnegative.
2. Integrate $f(z+h)-f(z)$ over the two balls. Their common part cancels. The remaining integrand is bounded by $G\lVert h\rVert$, so
   $$|F(x+h)-F(x)-F(y+h)+F(y)|\le(dG/\delta)\lVert x-y\rVert\lVert h\rVert.$$
3. [MixedDifference.lean](../../LeanOCO/Chapter02/MixedDifference.lean) constructs the derivative from dyadic difference quotients. The estimate gives a Lipschitz gradient with constant $dG/\delta$ and a quadratic remainder with half that coefficient.

## Algorithm 6 and Lemma 2.9

**Use the reciprocal smoothness step.** For $T\ge2$, positive $d,G,\alpha$ and radius $\delta=dG\log T/(\alpha T)$, choose $\eta=\delta/(dG)$. [Reduction.lean](../../LeanOCO/Chapter02/Reduction.lean) gives, after $T$ projected steps and for each feasible $u$,

$$
f(x_{T+1})-f(u)\le \frac{G^2}{2\alpha T}+2\delta G
\le \frac{3dG^2\log T}{\alpha T}.
$$

**Comparison with the step in arXiv v3.** [SmoothingExample.lean](../../LeanOCO/Chapter02/SmoothingExample.lean) uses $K=[-1/16,1/16]$, $x_1=1/32$, $d=\alpha=1$, $G=1/8$. The function agrees with $x^2/2$ on $[-1/8,1/8]$ and continues linearly outside, with slopes $\pm1/8$. It is globally convex and Lipschitz and is strongly convex throughout the region sampled by the algorithm. The smoothing radius is $\delta=\log T/(8T)$. Smoothing adds a constant to the objective on $K$, so the gradient on the trajectory is $x$.

At the printed step $\eta=\delta$, every update multiplies $x$ by $1-\delta$. The exact gap after $T$ updates is

$$
\frac{(1-\delta)^{2T}}{2048}\ge\frac{1}{2048\sqrt T}.
$$

[SlowRate.lean](../../LeanOCO/Chapter02/SlowRate.lean) proves the negation of the claimed $O(\log T/T)$ rate for this single fixed problem. The result also rules out that rate if one returns the preceding iterate, whose gap is larger.

## Theorem 2.10

[Averaging.lean](../../LeanOCO/Chapter02/Averaging.lean) reuses the Chapter 3 projected update. At steps $2/(\alpha(t+1))$, the output with weights $2t/(T(T+1))$ is feasible and its excess loss is at most $2G^2/(\alpha(T+1))$. This proof needs the strong lower model and bounded subgradients. It uses no smoothness or diameter assumption.

## Algorithm 7 and support vector machines

[SVM.lean](../../LeanOCO/Chapter02/SVM.lean) applies Theorem 2.10 to the soft-margin objective (2.8) on pp. 35–36. Write $z_i=b_i a_i$ for each signed example. Let $n>0$, $\lambda\ge0$, and set

$$
F(x)=\frac{\lambda}{n}\sum_{i=1}^n \max\{0,1-\langle z_i,x\rangle\}+\frac12\lVert x\rVert^2,
\qquad B=\frac{\lambda}{n}\sum_{i=1}^n\lVert z_i\rVert.
$$

The regularizer prevents a uniform bound on the subgradient over an unbounded space. To bound it along the trajectory, let $v_t$ be $\lambda/n$ times the sum of the signed examples with margin at most one. The update with $\eta_t=2/(t+1)$ is

$$
x_{t+1}=(1-\eta_t)x_t+\eta_t v_t.
$$

Since $\lVert v_t\rVert\le B$ and $x_1=0$, all iterates stay in the ball of radius $B$. The selected subgradients $x_t-v_t$ therefore have norm at most $2B$. For every comparator $u$ and $T\ge1$, the weighted output in Algorithm 7 satisfies

$$
F(\bar x_T)-F(u)\le\frac{8B^2}{T+1}.
$$

The proof of `SVM.train_bound` includes the subgradient choice at margin one. It requires no projection or a priori bound on the comparator.

## Algorithm 2

[Unconstrained gradient descent](../../LeanOCO/Chapter02/Gradient.lean) takes a prescribed schedule. The function `gradientDescent` returns the best of all $T+1$ points including initialization. For any comparator $u$, `gradientDescent_bound` gives

$$
2\Big(\sum_t \eta_t\Big)(f(x_{\rm best})-f(u)) + \lVert x_T-u\rVert^2
\le \lVert x_0-u\rVert^2 + \sum_t \eta_t^2\lVert g(x_t)\rVert^2.
$$

Only nonnegative steps and a supporting linear lower bound are needed. The statement covers zero steps and the empty horizon. The identity `gradientPath_polyak` recovers the path of Algorithm 3 with its data-dependent schedule.

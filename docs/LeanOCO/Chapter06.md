# Bandit convex optimization

[Chapter 6 · Version 3.0 PDF](https://www.ehazan.com/oco/OCO-v3.0.pdf#page=123) · [Lean sources](../../LeanOCO/Chapter06) · [Statement checks](Corrections.md)

The proofs compare the loss of the actual queries with a fixed comparator. For a loss sequence fixed before sampling, the comparator may be chosen in hindsight. The finite-arm algorithms sum over the sampling tree. FKM uses nested integrals over fresh directions. SCRiBLe uses a probability law on trajectories, with its sampling and integrability assumptions spelled out below.

[Conditional unbiasedness](../../LeanOCO/Chapter06/Conditional.lean) implies the
test in Definition 6.4 for every integrable pairing with a continuous function
of the current play. The [SGD theorem](../../LeanOptimization/FirstOrder/Conditional.lean)
derives integrability for the displacement from a fixed comparator.

## Multiarmed bandits

[Algorithm 20, Lemmas 6.1 and 6.2](../../LeanOCO/Chapter06/Explore.lean) separate uniform exploration with probability $\delta$ from exploitation using the current simplex point $x_t$. The estimate is zero on exploitation rounds. The conditional mean is the loss vector and the conditional second moment of its Euclidean norm is at most $n^2/\delta$ for losses in $[0,1]$. The conditional expected loss of the queried arm exceeds the expected estimated loss at $x_t$ by at most $\delta$.

Euclidean projected gradient descent from the uniform distribution at constant step $\eta$ gives

$$
\mathbb E R_T\le \frac{1}{2\eta}+T\left(\delta+\frac{\eta n^2}{2\delta}\right).
$$

For $T>0$, set $\eta=(nT)^{-2/3}$ and $\delta=\min\{1,(n^2/T)^{1/3}\}$. The cap keeps the exploration probability valid for $T<n^2$. The resulting bound is $\min\{T,2(nT)^{2/3}\}$. The Lean theorem also handles the empty horizon.

[Algorithm 21 and Lemma 6.3](../../LeanOCO/Chapter06/Exp3.lean) implement loss-based EXP3. Every arm retains positive probability. The quadratic bound $e^{-z}\le 1-z+z^2/2$ for $z\ge0$ allows arbitrarily large nonnegative estimates. For any fixed arm $j$,

$$
\mathbb E L_T-L_T(j)\le \frac{\log n}{\eta}+
\frac{\eta}{2}\sum_{t=1}^T\sum_{i=1}^n\ell_t(i)^2.
$$

With losses in $[0,1]$, the book's step $\sqrt{\log(n)/(nT)}$ gives $\tfrac32\sqrt{Tn\log n}$. Multiplying the step by $\sqrt2$ gives $\sqrt{2Tn\log n}$. These are upper bounds. The single-arm and empty-horizon cases have zero regret.

### Adaptive observations

A learner's forecast may depend on all earlier observations. The
[squared forecast bound](../../LeanOptimization/Sampling/AdaptiveComparison.lean#L29)
compares each coordinate with a second moment under a common reference
transition. If the initial squared norm is at most $B$ and the local
comparison errors sum to at most $c_r$ at each state in round $r$, the
squared norm after $t$ steps is at most $B+\sum_{r<t}c_r$. The transition
can depend on both the current state and the round.

## The reduction to first-order algorithms

[Definition 6.4, Algorithm 22 and Lemma 6.5](../../LeanOCO/Chapter06/Bandit.lean) represent a policy by its action on past gradients. The full-information bound applies to every sequence of differentiable convex losses. Lean also allows a smaller class if it is closed under adding linear functions. At the center $x_t$, tilt the loss by the linear functional with coefficient $g_t-\nabla f_t(x_t)$. This makes its gradient exactly $g_t$. The pathwise guarantee now applies to the actual gradient history.

The proof needs the estimation error to have zero expected pairing with $x_t-u$. It uses the weak form of conditional unbiasedness against continuous tests of the current play and assumes integrability of the relevant pairings, losses and bound. Conditional unbiasedness given the history suffices. The resulting inequality controls loss at the centers. Moving to the query points costs a separate term.

## One-point estimators

[Example 6.6](../../LeanOCO/Chapter06/SphereScalar.lean) gives the centered difference in expectation and proves convergence to the derivative at a differentiability point.

[Lemma 6.7](../../LeanOCO/Chapter06/Sphere.lean) holds in every positive finite dimension for continuous $f$ and $\delta>0$. If $F$ is the [ball average from Chapter 2](Chapter02.md#lemma-28-and-ball-smoothing) and $v$ is uniform on the unit sphere, then

$$
\nabla F(x)=\frac{n}{\delta}\mathbb E[f(x+\delta v)v].
$$

The [polar-coordinate proof](../../LeanOCO/Chapter06/SpherePolar.lean) keeps the integrand fixed as the center moves by $h$. In direction $v$ the upper endpoint of the radial integral becomes

$$
\langle v,h\rangle+\sqrt{\delta^2+\langle v,h\rangle^2-\lVert h\rVert^2}.
$$

Its change in magnitude is at most $\lVert h\rVert$, and its derivative at zero maps $h$ to $\langle v,h\rangle$. Differentiation under the sphere integral produces the boundary formula. Applying it to affine losses recovers the [mean and covariance of a uniform direction](../../LeanOCO/Chapter06/Isotropy.lean).

### Correction to Corollary 6.8

For an invertible linear map $A$ and $b$ uniform on the unit ball, set $F_A(x)=\mathbb E[f(x+Ab)]$. The chain rule gives

$$
\nabla F_A(x)=n\mathbb E[f(x+Av)A^{-\mathsf T}v].
$$

[Ellipsoid.lean](../../LeanOCO/Chapter06/Ellipsoid.lean) proves this identity and the symmetric specialization. A quarter turn in the real plane has $A^{-1}=-A$ and $A^{-\mathsf T}=A$. With $f(z)=z_1$ at the origin the formula printed on p. 111 gives $-e_1$ while the true gradient is $e_1$. The inverse Hessian square root in Algorithm 24 is symmetric, so the printed estimator works there.

## FKM and Theorem 6.9

[Algorithm 23](../../LeanOCO/Chapter06/FKM.lean) starts at zero and projects onto $(1-\delta)K$. Assume that $K$ is compact and convex, contains the closed unit ball, and $\lVert u\rVert\le D$ for the comparator $u\in K$. A diameter bound suffices. Each loss is convex on $K$, has absolute value at most one on $K$, and has a globally $G$-Lipschitz extension as used in Chapter 2. Every query is in $K$, including when $\delta=1$.

The [regret proof](../../LeanOCO/Chapter06/FKMBound.lean) compares with $(1-\delta)u$. The estimator norm is at most $n/\delta$. The three errors from the query and two ball averages cost $3\delta G$ per round. Shrinking the comparator costs at most $D\delta G$. This yields

$$
\mathbb E R_T(u)\le
\frac{D^2}{2\eta}+\frac{\eta n^2T}{2\delta^2}+(3+D)\delta GT.
$$

For $T\ge1$, use the printed $\delta=T^{-1/4}$ and $\eta=D/(nT^{3/4})$. Then

$$
\mathbb E R_T(u)\le [nD+(3+D)G]T^{3/4}.
$$

For $G,D\ge1$ this implies the printed $9nDGT^{3/4}$ estimate. Keeping the separate terms matters when $G$ can be small.

### An affine loss repeated every round

[FKMExample.lean](../../LeanOCO/Chapter06/FKMExample.lean) checks the following example for the printed parameters. Every round has the same affine loss.

$$
K=[-1,1],\quad u=-1,\quad f_t(y)=\frac{y+1}{16384},\quad T=32^4,\quad
\delta=\frac1{32},\quad \eta=\frac1{16384}.
$$

The dimension is one, $D=2$ and $G=1/16384$. The estimate has magnitude at most $1/256$, so each step moves the center by at most $2^{-22}$. All centers remain within $1/4$ of zero. Every query stays at least $23/32$ from $u$. Summing gives regret at least **46** for every direction sequence, whereas the printed expression is **36**. This disproves the uniform coefficient for the given $G$. The exponent $3/4$ survives.

## Varying the radius and centering the estimator

Write $B(x,r)$ for the average on the ball and $S(x,r)$ for the average on
its boundary. For continuous losses and $r>0$, the
[radius derivative](../../LeanOCO/Chapter06/Radius.lean#L45) complements the
[gradient in the center](../../LeanOCO/Chapter06/Sphere.lean#L145).

$$
\partial_r B(x,r)=\frac{n}{r}\big(S(x,r)-B(x,r)\big).
$$

The [two-radius comparison](../../LeanOCO/Chapter06/Radius.lean#L343)
bounds the loss on a sampling sphere using a comparator at a larger radius.
For convex losses bounded by one in absolute value on a convex set containing
the unit ball, it needs no Lipschitz bound. Strong convexity gives an
additional quadratic term. Only the smaller sphere is sampled.

A [baseline fixed before sampling](../../LeanOCO/Chapter06/Centered.lean#L51)
leaves the expected gradient unchanged. For a $G$-Lipschitz loss,
subtracting its value at the center gives a
[variance bound](../../LeanOCO/Chapter06/Centered.lean#L102) of $n^2G^2$
uniformly over positive radii.

## Self-concordance and SCRiBLe

[Definition 6.10](../../LeanOCO/Chapter06/Barrier.lean#L31) encodes divergence at the boundary by requiring the sublevel sets of the barrier to be closed in the ambient space. On a bounded convex body, [of_bounded](../../LeanOCO/Chapter06/BarrierRank.lean#L71) derives positive definiteness of the Hessian from the barrier conditions. If the curvature vanished in a nonzero direction, the third derivative bound would [propagate zero curvature along the chord](../../LeanOCO/Chapter06/BarrierRank.lean#L49). The gradient inequality would then make the barrier constant up to the boundary, contradicting divergence. Thus the [Hessian is injective](../../LeanOCO/Chapter06/BarrierRank.lean#L152) and has full rank in finite dimensions.

[Lemma 6.11](../../LeanOCO/Chapter06/BarrierRadial.lean) follows from concavity of $\exp(-R/\nu)$ along rays. The gauge uses strictly positive scales. For any interior point $x_0$, $u\in K$ and $0<\delta\le1$, set $z=x_0+(1-\delta)(u-x_0)$. Then $z$ is interior and

$$
R(z)-R(x_0)\le\nu\log(1/\delta).
$$

[Lemma 6.12](../../LeanOCO/Chapter06/Barrier.lean#L201) controls two minimizers over the same convex subset of the interior. Let $x$ minimize $R(z)+a^\top z$ and $y$ minimize $R(z)+(a+b)^\top z$. The two first-order optimality inequalities give

$$
\|x-y\|_x\le 2\|b\|_x^* \quad\text{when}\quad \|b\|_x^*\le 1/4.
$$

This covers active constraints in SCRiBLe. The [Newton decrement bound](../../LeanOCO/Chapter06/Barrier.lean#L159) is also available separately.

The proofs also establish [Dikin ellipsoid feasibility for closed domains](../../LeanOCO/Chapter06/BarrierDikin.lean), [existence of the local inverse square root](../../LeanOCO/Chapter06/DikinMap.lean) and [existence of the center and constrained leaders on compact domains](../../LeanOCO/Chapter06/BarrierRegret.lean).

[Algorithm 24 and Theorem 6.13](../../LeanOCO/Chapter06/SCRiBLe.lean) use the body contracted toward the starting center $x_0$.

The guarantee applies to any run obeying the stated minimizations. It assumes a probability law on trajectories with integrable queried losses and estimator pairings. At each round the direction is uniform conditional on the center and local operators, specified through continuous test functions. The proof constructs the deterministic ingredients separately and assumes such a jointly sampled run. For fixed linear losses bounded in absolute value by one, the estimate has local dual norm at most $n$. With $\eta n\le1/4$,

$$
\mathbb E R_T(u)\le 2\eta n^2T + \frac{\nu\log(1/\delta)}{\eta}+2\delta T.
$$

At $\delta=1/T$ and $\eta=1/(4n\sqrt T)$ the result is $n\sqrt T(1/2+4\nu\log T)+2$. When $0<\sqrt{\nu\log(T)/(2T)}\le1/4$, taking this square root divided by $n$ as the step gives $2n\sqrt{2T\nu\log T}+2$.

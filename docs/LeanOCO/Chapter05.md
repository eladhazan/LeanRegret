# Regularization

[Chapter 5 · Version 3.0 PDF](https://www.ehazan.com/oco/OCO-v3.0.pdf#page=93) · [Lean sources](../../LeanOCO/Chapter05)

The notes use the book's one-based rounds. Lean starts at zero. Write $g_t$ for the subgradient used by the learner and $R_T(u)=\sum_{t=1}^T(f_t(x_t)-f_t(u))$. A regret statement against a fixed $u$ uses only the supporting inequalities at the plays and that comparator.

## Local norms and Bregman projections

[Definition 5.1](../../LeanOCO/Chapter05/Bregman.lean) sets

$$
B_R(x,y)=R(x)-R(y)-\langle \nabla R(y),x-y\rangle.
$$

The file proves the three-point identity and the generalized Pythagorean inequality. For the latter, minimization of the divergence over a convex set yields a variational inequality by taking a one-sided limit. The supporting gradients are continuous on the feasible set. The unprojected point may be outside it.

[LocalNorm.lean](../../LeanOCO/Chapter05/LocalNorm.lean) proves the intermediate-point formula by applying Rolle's theorem on the chord from $y$ to $x$. With $H=\nabla^2 R$, there is $z=y+c(x-y)$ for $0<c<1$ such that

$$
B_R(x,y)=\tfrac12\langle H(z)(x-y),x-y\rangle .
$$

The Hessian theorems use derivatives at the feasible points, a positive definite self-adjoint Hessian and a supplied inverse. Lean proves the dual pairing inequality by expanding a nonnegative quadratic form. The resulting norms satisfy the hypotheses used by the regret proof. A separate version needs only the one-sided derivatives along the played segments and the pairing inequality.

## Regularized follow the leader and lazy mirror descent

[Algorithm 13](../../LeanOCO/Chapter05/RFTL.lean) minimizes $R(x)+\eta\sum_{s<t}\langle g_s,x\rangle$. For a given gradient sequence, minimizers exist on a nonempty compact set whenever $R$ is continuous there. The bounds allow any minimizing ties.

* Lemma 5.4 compares the sequence of updated leaders with a fixed comparator. Its [general form](../../LeanOptimization/Regularization/Leader.lean#L22) also applies to the nonconvex costs in [Chapter 14](OracleRegret.md).
* Lemma 5.3 reduces regret to $\sum_t\langle g_t,x_t-x_{t+1}\rangle$ plus $(R(u)-R(x_1))/\eta$.
* Theorem 5.2 bounds each stability term using optimality and the local norm. With $B_R(x_t,x_{t+1})=\tfrac12\lVert x_t-x_{t+1}\rVert_t^2$ the result is

$$
R_T(u)\le \frac{R(u)-R(x_1)}{\eta}+2\eta\sum_t\lVert g_t\rVert_{t,\ast}^2.
$$

If $R(a)-R(b)\le D_R^2$ on the domain and $\lVert g_t\rVert_{t,\ast}\le G_R$, the step $\eta=D_R/(2G_R\sqrt T)$ gives $R_T(u)\le 4D_RG_R\sqrt T$ for positive $D_R,G_R,T$. The Hessian formulation is `IsRFTLRun.regret_le_hessian`.

[Lemma 5.5](../../LeanOCO/Chapter05/Equivalence.lean) identifies the minimizing sets at every prefix. For lazy Algorithm 14, the dual update gives $\nabla R(y_t)=-\eta\sum_{s<t}g_s$. Hence $B_R(x,y_t)$ differs from the leader objective only by a term independent of $x$. This gives the equivalence for matching gradients and any attainable dual updates. Surjectivity of the gradient map suffices to construct the auxiliary points. The quadratic case gives the lazy $2GD\sqrt T$ bound of §5.4.1.

### Quadratic mirror descent

Center $R(x)=\lVert x-c\rVert^2/2$ at the initial feasible point $c$. With the same fixed step size and gradients, [agile mirror descent and Algorithm 8](../../LeanOCO/Chapter05/Euclidean.lean#L92) have exactly the same trajectories. The proof constructs the unprojected auxiliary points in one direction and uses uniqueness of the metric projection in the other. See the [first-order proof notes](Chapter03.md) for the constant-step regret bound.

## Theorem 5.6 and its constants

Using the local norm of §5.1, the [fixed-step inequality](../../LeanOCO/Chapter05/MirrorDescent.lean#L82) gives a [simple guarantee](../../LeanOCO/Chapter05/SimpleRates.lean) for both mirror descent and exponentiated gradient. If $R(u)-R(x_1)\le D_R^2$, the dual norms are at most $G_R$ and $D_R,G_R,T>0$, take $\eta=D_R/(2G_R\sqrt T)$. Then

$$
R_T(u)\le D_R^2/\eta+2\eta TG_R^2\le 4D_RG_R\sqrt T.
$$

### The two orientations of the divergence

For agile mirror descent, put $\Delta R=R(u)-R(x_1)$. Choose $d_t,G_t$ with $\langle g_t,x_t-x_{t+1}\rangle\le G_t d_t$. One can take a local norm of the displacement and the corresponding dual norm of the gradient. Under the projection and support assumptions above, the two orientations give the following bounds.

| Curvature condition | Upper bound on $R_T(u)$ | Tuned bound for $G_t\le G_R$ and $G_t\ge0$ |
| --- | --- | --- |
| $d_t^2/2\le B_R(x_{t+1},x_t)$ | $\Delta R/\eta+(\eta/2)\sum_t G_t^2$ | $D_RG_R\sqrt{2T}$ |
| $d_t^2/2\le B_R(x_t,x_{t+1})$ as in §5.1 | $\Delta R/\eta+2\eta\sum_t G_t^2$ | $2D_RG_R\sqrt{2T}$ |

The key step is to retain the movement cost from the **projected** update. The three-point identity and the projection inequality telescope to

$$
\eta R_T(u)\le \Delta R+\sum_t\left[\eta\langle g_t,x_t-x_{t+1}\rangle-B_R(x_{t+1},x_t)\right].
$$

For the first row, complete the square in $d_t$. For the second, apply the one-step inequality with comparator $x_t$ to bound $B_R(x_t,x_{t+1})$ by $\eta\langle g_t,x_t-x_{t+1}\rangle$. This yields the second row, with the same local norm convention as Theorem 5.2.

<details>
<summary>How the two estimates in arXiv v3 differ</summary>

[Printed statement on pp. 79–80](https://arxiv.org/pdf/1909.05207v3#page=101) · [Lean calculations](../../LeanOCO/Chapter05/MirrorDescent.lean)

**One round suffices to test both displays.** Take $K=[-1,1]$, $R(x)=x^2/2$, $f_1(x)=x$, $u=-1$. Algorithm 14 starts at $x_1=y_1=0$. The gradient and its dual norm are 1. For $0<\eta\le1$, $x_2=y_2=-\eta$. The regret is $f_1(0)-f_1(-1)=1$ regardless of that update.

| Display in arXiv v3 | Right-hand side | Lean proof |
| --- | --- | --- |
| Fixed $\eta=1$ | $\tfrac14+\tfrac14=\tfrac12$ | `printed_bound_counterexample` |
| Tuned $\eta=D_R/(G_R\sqrt T)$ | $D_RG_R\sqrt T=1/\sqrt2$ since $D_R^2=1/2$ | `printed_tuned_bound_counterexample` |

The proof in arXiv v3 uses $B_R(y_{t+1},x_t)$ in a cancellation, whereas §5.1 specifies the local norm through $B_R(x_t,x_{t+1})$. Projection can change the point, and reversing arguments can change a Bregman divergence. There is also an extra factor of $1/2$ in the last substitution into (5.3). The quadratic example isolates the constant issue even without either geometric complication.

</details>

## Exponentiated gradient

[Entropy.lean](../../LeanOCO/Chapter05/Entropy.lean) proves that normalizing positive weights is the unique entropy projection onto the closed simplex. On the simplex this divergence is relative entropy. Negative entropy attains $-\log n$ at the uniform distribution and zero at every vertex. Thus $D_R^2=\log n$. Lazy and agile updates give identical plays for the same gradients, even if the update convention changes between rounds.

[Algorithm 15 and Corollary 5.7](../../LeanOCO/Chapter05/Exponentiated.lean) use a direct log-potential proof. For signed gradients bounded coordinatewise by $G_\infty$, every simplex comparator satisfies

$$
R_T(u)\le \frac{\log n}{\eta}+2\eta TG_\infty^2.
$$

For $n>1$, $T>0$ and $G_\infty>0$, the choice $\eta=\sqrt{\log n}/(2G_\infty\sqrt T)$ gives $R_T(u)\le 4G_\infty\sqrt{T\log n}$. The proof handles a single expert, zero gradient bound and empty horizon separately. The argument avoids differentiating entropy at zero.

## Randomized regularization

[Section 5.5](FPL.md) proves the sharp bound for mean and sampled perturbed leaders. It also checks the exponential perturbation method for expert advice, including the distribution, tie rule and explicit constants.

## Adaptive gradient descent

[ScaleOGD.lean](../../LeanOCO/Chapter05/ScaleOGD.lean) proves the initial scalar bound $\sqrt{2}D\sqrt{\sum_t\lVert g_t\rVert^2}$, including rounds before the first nonzero gradient.

[Section 5.6](AdaGrad.md) derives the exact dependence of the regret coefficient on the learning rate and states the range condition for singular comparators.

### Positive semidefinite matrices with a trace budget

For $A\succ0$ and $b>0$, the [optimal trace budget theorem](../../LeanOptimization/Adaptive/TraceBudget.lean#L55)
minimizes $\operatorname{tr}(X^{-1}A)$ over positive definite $X$ with
$\operatorname{tr} X\le b$. It proves uniqueness as well as attainment.
The [weighted square identity](../../LeanOptimization/Adaptive/TraceBudget.lean#L35)
also yields a [supporting affine bound](../../LeanOptimization/Adaptive/TraceBudget.lean#L47)
for the trace of the square root at $A$. The comparison matrix can be singular.
The [square-root order theorem](../../LeanOptimization/Adaptive/Pseudoinverse.lean#L52)
also applies to singular matrices. For a singular metric, the
[Moore–Penrose benchmark](../../LeanOptimization/Adaptive/Pseudoinverse.lean#L105)
requires range inclusion. The [same square completion](../../LeanOptimization/Adaptive/Benchmark.lean#L48)
works for a singular metric $H$ whenever $HV=\sqrt A$. The [general budget theorem](../../LeanOptimization/Adaptive/Pseudoinverse.lean#L122)
gives the unique minimizer $b\sqrt A/\operatorname{tr}(\sqrt A)$ for all nonzero $A\succeq0$.

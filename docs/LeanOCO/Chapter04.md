# Second-order methods

[Chapter 4 · Version 3.0 PDF](https://www.ehazan.com/oco/OCO-v3.0.pdf#page=77) · [Lean sources](../../LeanOCO/Chapter04)

The notes count from round one. Lean counts from zero. Exponentially weighted online optimization uses a volume comparison for $T>1$. For the online Newton step, the data-dependent bound holds for any horizon and the logarithmic bound below holds for $T\ge4$.

## Definition 4.1 and Lemmas 4.2–4.3

[ExpConcave.lean](../../LeanOCO/Chapter04/ExpConcave.lean) defines exp-concavity on $K$ by concavity of $x\mapsto e^{-\alpha f(x)}$. For $\alpha>0$ on an open convex set, with first and second derivatives along the lines in the domain, Lean proves the equivalence with

$$
v^\top H(x)v\ge \alpha\langle g(x),v\rangle^2
$$

for every $x$ and $v$. The regret proof uses a separate result on the feasible chord. It suffices that $g_t$ be a subgradient on $K$, including at a boundary point. The proof of `ExpConcaveOn.tangent_of_subgradient` bounds the chord of the exponential transform by the exponential of the supporting affine function. They agree at the current play, so comparison of their slopes gives the tangent bound. The derivative version remains available. Given $2\gamma\le\alpha$ and $2\gamma GD\le1$, Lemma 4.3 yields

$$
f_t(x_t)-f_t(u)\le \langle g_t,x_t-u\rangle
-\tfrac{\gamma}{2}\langle g_t,x_t-u\rangle^2.
$$

## Exponentially weighted online optimization

[Algorithm 11 and Theorem 4.4](../../LeanOCO/Chapter04/EWOO.lean) use actual volume integrals on a compact convex body of positive volume, with continuous exp-concave losses. The play is the barycenter of the density $w_t(x)=\exp(-\alpha\sum_{s<t} f_s(x))$.

1. [Weighted Jensen](../../LeanOCO/Chapter04/Barycenter.lean) proves feasibility and bounds each successive total mass by the previous mass times $\exp(-\alpha f_t(x_t))$.
2. [Volume comparison](../../LeanOCO/Chapter04/Volume.lean) gives volume fraction $\delta^d$ to the contraction $u+\delta(K-u)$. There the final weight is at least $(1-\delta)^T w_{T+1}(u)$.
3. Taking logarithms and choosing $\delta=1/T$ gives $(d\log T+2)/\alpha$ for $T\ge 2$. Neither a diameter bound nor a gradient bound enters.

## Online Newton step

[Algorithm 12](../../LeanOCO/Chapter04/Newton.lean) starts at $A_0=\varepsilon I$. At each round it forms $A_t=A_{t-1}+g_tg_t^\top$ **before** computing $y_{t+1}=x_t-\gamma^{-1} A_t^{-1}g_t$ and projecting in the $A_t$ metric. Compactness gives existence of projection. The regret inequalities apply to any trajectory satisfying the minimization rule on a convex set.

[WeightedProjection.lean](../../LeanOCO/Chapter04/WeightedProjection.lean) proves the Pythagorean inequality directly from the constrained minimum, including for singular positive semidefinite forms. This also supplies the one-step estimate for full-matrix AdaGrad.

**Lemma 4.6.** The bounds for online Newton step have versions with suffix `_of_subgradient` that need only the supporting inequality at each play. The rank-one change in squared distance is exactly $\langle g_t,x_t-u\rangle^2$. The curvature term in Lemma 4.3 cancels it, leaving

$$
2\gamma R_T(u)\le \gamma^2\varepsilon\lVert x_1-u\rVert^2
+\sum_{t=1}^T g_t^\top A_t^{-1}g_t.
$$

[**Lemma 4.7**](../../LeanOCO/Chapter04/LogDet.lean) holds for every pair of positive definite matrices, even without the order assumption in the statement. A change of basis and the scalar inequality $\log z\le z-1$ give

$$
\mathrm{tr}(A^{-1}(A-B))\le\log(\det A/\det B).
$$

[Determinant.lean](../../LeanOCO/Chapter04/Determinant.lean) uses the rank-one determinant identity for consecutive matrices to telescope the leverage costs. Comparing the final matrix with a scalar matrix of equal trace then gives a result in terms of the actual gradients.

**Theorem 4.5.** Let $n\ge1$ be the dimension, $\gamma=\tfrac12\min\{1/(GD),\alpha\}$ and $\varepsilon=1/(\gamma^2D^2)$ with positive $G,D,\alpha$. Assume $\lVert g_t\rVert\le G$ and diameter at most $D$. The [subgradient proof](../../LeanOCO/Chapter04/NewtonBound.lean#L76) gives, for every horizon,

$$
R_T(u)\le\frac{1}{2\gamma}\left(1+n\log\left(1+\frac{\sum_t\lVert g_t\rVert^2}{n\varepsilon}\right)\right).
$$

For $T\ge4$ this gives [Theorem 4.5](../../LeanOCO/Chapter04/NewtonBound.lean#L90) with the book’s bound $2(1/\alpha+GD)n\log T$. The formalization covers both each fixed comparator and the infimum over the domain.

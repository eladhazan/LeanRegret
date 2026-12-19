# Projection and first-order methods

[Chapter 2, pp. 20–21](https://arxiv.org/pdf/1909.05207v3#page=42) · [Chapter 3, pp. 42–49](https://arxiv.org/pdf/1909.05207v3#page=64) · [Lean sources](../../LeanOCO/Chapter03)

## Theorems 2.1 and 2.2

[Projection.lean](../../LeanOCO/Chapter02/Projection.lean) defines a projection by its minimizing property. For a nonempty closed convex set in a real Hilbert space, a unique projection exists. Given any projection $x$ of $y$ and any $z$ in the convex set, the proof gives

$$
\lVert x-z\rVert^2+\lVert y-x\rVert^2\le\lVert y-z\rVert^2.
$$

Dropping the residual gives Theorem 2.1. The proof also gives nonexpansiveness between two projected points. Theorem 2.2 is the first-order necessary condition at a constrained minimum. It requires a gradient at the minimizer and convexity of the feasible set.

## Algorithm 8 and Theorems 3.1 and 3.3

[OGD.lean](../../LeanOCO/Chapter03/OGD.lean) defines the recursion and proves the finite-run specification. Here $t$ starts at one, and Lean index zero corresponds to the first play. Put $x_{t+1}=\Pi_K(x_t-\eta_t g_t)$. The shared estimate for every $u\in K$ is

$$
2\langle g_t,x_t-u\rangle\le
\frac{\lVert x_t-u\rVert^2-\lVert x_{t+1}-u\rVert^2}{\eta_t}
+\eta_t\lVert g_t\rVert^2 .
$$

For the deterministic bounds, $\lVert g_t\rVert\le G$, and the losses satisfy the relevant supporting inequality at each play. Lean proves the comparator bounds and the versions using the infimum of total loss over the domain.

| Result | Step size | Regret bound |
| --- | --- | --- |
| [Theorem 3.1](https://arxiv.org/pdf/1909.05207v3#page=65), convex losses and diameter at most $D$ | $D/(G\sqrt t)$ | $3GD\sqrt T/2$ |
| [Theorem 3.3](https://arxiv.org/pdf/1909.05207v3#page=69), $\alpha$-strongly convex losses | $1/(\alpha t)$ | $G^2(1+\log T)/(2\alpha)$ |

In the second row, the term $\alpha\lVert u-x_t\rVert^2/2$ in the lower model cancels the growth of the inverse step size.

[Chapter 5, §5.4.1](../../LeanOCO/Chapter05/Euclidean.lean) gives a second derivation for constant steps. For a feasible center $c$ and $R(x)=\lVert x-c\rVert^2/2$, agile mirror descent generates precisely the OGD trajectories starting from $c$. The lazy update projects the cumulative step from $c$. With known horizon and constant step $D/(G\sqrt{T})$, the agile bound gives $GD\sqrt T$.

## Theorem 3.2 and the random-walk estimate

[The book's proof sketch](https://arxiv.org/pdf/1909.05207v3#page=67) leaves the random-walk calculation as an exercise. The [lower bound](../../LeanOCO/Chapter03/LowerBound.lean) uses one dimension, with $K=[-D/2,D/2]$ and $f_t(x)=G\epsilon_t x$ for independent fair signs. A strategy maps past signs to the next feasible play. Its loss has expectation zero by cancellation of the two branches. The best endpoint in hindsight has loss $-DG\lvert S_T\rvert/2$ for $S_T=\sum_{t=1}^T\epsilon_t$.

[RandomWalk.lean](../../LeanOCO/Chapter03/RandomWalk.lean) evaluates the second and fourth moments as $T$ and $3T^2-2T$. For $z=\lvert S_T\rvert$ and $y=\sqrt{3T}$, expand $z(z-y)^2(z+2y)\ge0$ to get

$$
3y^2z^2\le z^4+2y^3z.
$$

Taking expectations gives $\mathbb E\lvert S_T\rvert\ge \sqrt{T/3}$. Thus

$$
\mathbb E[\mathrm{Regret}_T]\ge \frac{DG\sqrt{T}}{2\sqrt 3}.
$$

Fixing the learner’s random seed gives a deterministic causal strategy. [MeasureLowerBound.lean](../../LeanOCO/Chapter03/MeasureLowerBound.lean) integrates this bound over any independent seed, assuming integrable regret for each sign history. Exchanging the integral with the finite average over signs shows that a single fixed loss sequence attains the lower bound in expectation over the seed. The [finite version](../../LeanOCO/Chapter03/LowerBound.lean) needs no integrability assumptions.

## Algorithm 9 and Theorem 3.4

[SGD.lean](../../LeanOCO/Chapter03/SGD.lean) formalizes [the stochastic result](https://arxiv.org/pdf/1909.05207v3#page=71) on finite weighted spaces of trajectories. At every round, group outcomes by the queried point. Within each group the weighted errors of the stochastic gradients sum to zero. This encodes conditional unbiasedness without any division by zero-probability events.

The proof retains the realized squared gradient norms until taking expectations. Only $\mathbb E\lVert\tilde g_t\rVert^2\le G^2$ is needed. With $T\ge1$, the projected updates use $D/(G\sqrt t)$, and Jensen's inequality for the average of the pre-update plays gives

$$
\mathbb E f(\bar x_T)\le \inf_{u\in K} f(u)+\frac{3GD}{2\sqrt T}.
$$

[MeasureSGD.lean](../../LeanOCO/Chapter03/MeasureSGD.lean) proves the same bound on any probability space, with the projected updates holding almost surely. The proof uses the [weak form of conditional unbiasedness](../../LeanOCO/Chapter06/Bandit.lean) tested against $x_t-u$ for each fixed comparator $u$. The error pairings, squared sampled norms and objective value at the average must be integrable. Neither proof requires independence between rounds.

## Algorithm 10

[Stochastic SVM training](../../LeanOCO/Chapter03/SVM.lean) uses the [Chapter 2 objective](../../LeanOCO/Chapter02/SVM.lean) with the label folded into each example $z_i$. At each round the algorithm draws a fresh uniform index. The sampled direction is unbiased for the chosen full subgradient, including the convention at the hinge.

For the schedule $1/t$ in one-based rounds, initialization at zero and $c\lVert z_i\rVert\le B$, every iterate stays in the ball of radius $B$. The direction has norm at most $2B$. The theorem `expected_bound` bounds expected excess over any comparator by $2B^2(1+\log T)/T$ for $T\ge1$. The proof averages the pre-update points and evaluates the expectation over the whole tree of sample choices.

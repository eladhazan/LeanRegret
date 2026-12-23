# Lean verification notes

**The revised manuscript resolves all tracked corrections across Chapters 1–13.**

[Resolved in the revised manuscript](#resolved-in-the-revised-manuscript) · [Verification status](#verification-status) · [Proof index](Book.md)

Numbering follows [Version 3.0](https://www.ehazan.com/oco/OCO-v3.0.pdf) and the [December 2026 arXiv v4 snapshot](https://arxiv.org/abs/1909.05207v4). The [numbering changes](Book.md#numbering-changes) give the corresponding references in the [earlier 2023 arXiv v3 PDF](https://arxiv.org/pdf/1909.05207v3). That PDF contains the earlier text of Chapters 1–13. An item stays open until the manuscript addresses it, even if Lean already verifies a proposed fix.

## Resolved in the revised manuscript

### Chapters 1–4

| Reference | What changed |
| --- | --- |
| [Theorem 1.2](Chapter01.md#weighted-majority-and-randomized-weighted-majority) · Expert advice | The deterministic guarantee now uses “at most.” A single perfect expert gives equality at zero. The strict bound holds with at least two experts. |
| [Lemma 2.5](Chapter02.md) · Polyak steps | The geometric rate applies to the last iterate. A positive initial gap alone contributes a term of order $1/T$ to the full average. The best-iterate guarantee in Theorem 2.3 stands. |
| [Theorem 2.6 and Lemma 2.7](Chapter02.md#theorem-26-and-lemma-27) · Gradient descent | The contraction proof compares with a feasible point on the segment to the minimizer. Algorithm 5 uses the regularized objective’s smoothness, with step $1/(\beta+\tilde\alpha)$. |
| [Algorithm 6 and Lemma 2.9](Chapter02.md#algorithm-6-and-lemma-29) · Smoothing | The radius stays $\delta$. The step is now $\delta/(dG)$. With the former step $\delta$, a one-dimensional example gives an $\Omega(1/\sqrt T)$ lower bound, ruling out the claimed $O(\log T/T)$ rate. |
| [Theorem 3.4](Chapter03.md#algorithm-9-and-theorem-34) · Stochastic gradients | The oracle assumptions specify the mean and second-moment bound conditional on the query point. |
| [Theorem 4.4](Chapter04.md#exponentially-weighted-online-optimization) · Exponential weights | The volume argument uses a convex body of positive volume and $T>1$. |
| [Theorem 4.5](Chapter04.md#online-newton-step) · Online Newton step | The logarithmic estimate with the stated coefficient applies for $T\ge 4$. The bound in terms of observed gradients holds at every horizon. |

### Chapter 5 · Regularization

| Reference | What changed |
| --- | --- |
| [Theorem 5.6](Chapter05.md#theorem-56-and-its-constants) · Mirror descent | With the local norm of §5.1, the bound includes the full initial term $(R(u)-R(x_1))/\eta$ and uses $2\eta$ on the sum of squared dual norms. |
| [§5.5 and Algorithm 17](FPL.md#gaussian-perturbations) · Perturbations | The Euclidean example uses Gaussian noise. The uniform distribution on the unit interval has sensitivity $2$ under the book’s integral convention. Initialization and later updates now use the same sign, and the current loss updates the next play. |
| [Theorem 5.8](FPL.md#matching-lower-bound-at-every-square-horizon) · Tuned regret | Optimizing the original fixed-step bound gives $2DG^{\ast}\sqrt{L\sigma T}$. Placing $L$ outside the square root can fail even at arbitrarily large horizons. |
| [Theorem 5.10](FPL.md#algorithm-18-and-theorem-510) · Switching | The proof uses an upper bound on the switching probability. Equal losses can leave the leader unchanged, so equality need not hold. |
| [Theorem 5.12](AdaGrad.md#correction-to-theorem-512-in-version-30) · AdaGrad | The steps $D/\sqrt 2$ for the full matrix and $D_\infty/\sqrt 2$ for the diagonal variant give the coefficient $\sqrt 2$. With steps $D$ and $D_\infty$, respectively, the sharp coefficient is $3/2$. |
| [AdaGrad comparison class](AdaGrad.md#singular-metrics-and-the-comparison-class) | The range of each comparison matrix must contain all gradients. Otherwise a zero pseudoinverse could give a spurious zero benchmark. The diagonal benchmark uses $\mathrm{tr}(\mathrm{diag}(G_T)^{1/2})$. |

### Chapter 6 · Bandit convex optimization

| Reference | What changed |
| --- | --- |
| [Lemma 6.1](Chapter06.md#multiarmed-bandits) · Exploration | The exploration probability is capped at one for $T<n^2$. The step $\eta=(nT)^{-2/3}$ is fixed throughout the run. |
| [Lemma 6.5](Chapter06.md#the-reduction-to-first-order-algorithms) · Feedback | The adversary fixes losses in advance. Conditional unbiasedness gives a bound at the centers. The cost of playing the perturbed points is accounted for separately. |
| [Corollary 6.8](Chapter06.md#correction-to-corollary-68) · Ellipsoidal sampling | The manuscript keeps $A^{-1}$ for **symmetric invertible** $A$, as in SCRiBLe. For general invertible maps Lean proves the formula with $A^{-\mathsf T}$. In the earlier formula a quarter turn can reverse the gradient. |
| [Theorem 6.9](Chapter06.md#an-affine-loss-repeated-every-round) · FKM | Taking a common Lipschitz upper bound $G\ge 1$ preserves the parameters and the bound $9nDGT^{3/4}$. With $G<1$, the earlier statement allowed a bound of 36 on an instance with regret at least 46. |
| [Definition 6.10](../../LeanOCO/Chapter06/BarrierRank.lean#L71) · Barrier Hessian | On a bounded convex body, the barrier conditions imply a positive definite Hessian. The proof derives full rank, which justifies the inverse in the local dual norm. |
| [Lemma 6.12](../../LeanOCO/Chapter06/Barrier.lean#L201) · Constrained minimizers | The stability bound now covers two minimizers over the same convex subset of the interior. Directional optimality suffices even when a constraint is active. |
| [Algorithm 24 and Theorem 6.13](Chapter06.md#self-concordance-and-scrible) · SCRiBLe | The feasible set contracts toward the analytic center. The regret proof applies the strengthened stability lemma to the constrained leaders. |

### Chapter 7 · Projection-free algorithms

| Reference | What changed |
| --- | --- |
| [Theorem 7.1 and Lemma 7.2](Chapter07.md#offline-conditional-gradient) | The first bound applies to $x_2$ after one full Frank–Wolfe step. The starting point $x_1$ is arbitrary. |
| [Algorithm 26](Chapter07.md#matrix-completion) | In the square variant, the decision is positive semidefinite with trace exactly $k$. Symmetrizing the gradient preserves the objective. For the rectangular problem, one leading singular vector pair gives the linear step. |
| [Exercise 3(a)](../../LeanOCO/Chapter07/TraceSpectrum.lean#L71) | A trace budget allows zero. The matrix and vector problems have equal optimal values, even when a matrix optimizer has rank greater than one. |
| [Lemma 7.4](Chapter07.md#lemma-74) | The full squared norm gives a quadratic remainder $D^2\sigma_t^2$. The proof starts at zero gap and bounds the change due to the current gradient. |
| [Theorem 7.3](Chapter07.md#theorem-73) | Applying RFTL to the linearized losses counts the distance to the regularized leader once and preserves the bound $8DGT^{3/4}$. |

### Chapter 8 · Games, duality and regret

| Reference | What changed |
| --- | --- |
| [Theorem 8.1](Chapter08.md#linear-programming-duality) | Both programs can be infeasible, as for $A=0$, $b=1$ and $c=-1$. The statement now covers all four feasibility cases. |
| [Definition 8.2 and Theorem 8.3](Chapter08.md#zero-sum-games) | The row player's loss is the column player's reward. The value is unique, but there can be multiple pairs of mutual best responses. |
| [Equation (8.1) and Algorithm 28](Chapter08.md#algorithm-28-and-lemma-84) | The normalizer sums over rows. The column player chooses a maximizing strategy. Corollary 5.7 gives $2\sqrt{2T\log n}$ with $\eta=\sqrt{\log n/(2T)}$. |
| [Lemma 8.4](../../LeanOCO/Chapter08/Algorithm.lean#L123) | Compare each fixed column with the best response at each round. The returned average satisfies all constraints within $\varepsilon$ after $T\ge 8\log n/\varepsilon^2$ rounds. |
| [Exercises](Chapter08.md#exercises) | The convex-concave game assumes continuity and nonempty domains. Under sublinear regret the average payoff converges to the game value. |

### Chapter 9 · Learning theory and generalization

| Reference | What changed |
| --- | --- |
| [Theorem 9.1](Chapter09.md#no-free-lunch) | Condition on the sampled inputs. The learner sees the labels on sampled points, while each unseen label is still a fair coin. |
| [Definition 9.2](Chapter09.md#finite-classes-and-pac-learning) | The PAC guarantee assumes realizability. |
| [Definition 9.3](Chapter09.md#finite-classes-and-pac-learning) | Agnostic PAC learning compares with the infimum of the risks. An arbitrary hypothesis class need not contain a risk minimizer. |
| [Theorem 9.4](Chapter09.md#finite-classes-and-pac-learning) | For a nonempty finite class and losses in $[0,1]$, control both tails for each hypothesis and compare the empirical minimizer to a risk minimizer. |
| [Algorithm 29 and Theorem 9.5](Chapter09.md#online-to-batch) | Condition on the full history before the fresh draw. Allow $\delta/2$ for each tail and $\epsilon/2$ each for average regret and sampling error. |
| [Theorem 9.7 and Equation (9.2)](Chapter09.md#martingales) | Include the first increment. The two tails can have different probabilities, so apply the upper bound to each sign separately. |
| [Definition 9.8 and Theorem 9.9](Chapter09.md#compression) | A fixed subset of $k$ positions leaves $T-k$ independent checks. The bound applies to every consistent decoding from such a subset. |

### Chapter 10 · Learning in changing environments

| Reference | What changed |
| --- | --- |
| [Theorem 10.1](Chapter10.md#dynamic-regret) | A change of comparator contributes at most $2D\lVert u_{t+1}-u_t\rVert$ to the squared-distance estimate. The initial term is $D^2$. |
| [Definition 10.2 and Exercises 1–4](Chapter10.md#exercises) | Compare losses on each interval. A comparator on $k$ segments can change at most $k-1$ times. |
| [Theorem 10.3 and Lemma 10.4](Chapter10.md#adaptive-regret-and-fixed-share) | The weight floor $\delta/N$ holds after mixing. The raw posterior can be arbitrarily small. |
| [Theorems 10.5 and 10.6](Chapter10.md#follow-the-leading-history) | Each active copy predicts from its own restart. Use feasible predictions for future copies and a regret bound valid on every prefix. |
| [Proposition 10.8 and Lemma 10.9](Chapter10.md#correction-to-proposition-108) | The revised bound adds $\log(t/(t-1))$ for a continuing expert. For a restart at $r$ that survives through $s$, these terms sum to $\log(s/r)$. Including the initial $\log r$ gives a regret bound of $\log(s)/\alpha$ against that expert. |
| [Theorem 10.7 and Lemma 10.10](Chapter10.md#interval-and-resource-bounds) | Induction starts with intervals of up to three rounds. For $T>2$ the regret multiplier is $\log_2 T$. |

### Chapter 11 · Boosting and regret

| Reference | What changed |
| --- | --- |
| [Definition 11.1 and Theorem 11.2](Chapter11.md#algorithm-34-and-theorem-112) | Weak error may equal $1/2-\gamma$. Algorithm 34 uses weighted accuracy as its linear cost. With regret at most $T\gamma/2$ and conditional failure probability at most $\delta/T$ per round, a strict majority classifies every training example correctly with probability at least $1-\delta$. |
| [Algorithm 35](Chapter11.md#algorithm-35) | At weighted error zero return the classifier. At error one return its negation. Both tests precede the logarithm. |
| [§11.2.4 and Exercise 4](Chapter11.md#generalization-of-the-unweighted-vote) | For Algorithm 34, repeating weak calls at fixed confidence keeps the sample size $k$ per call independent of $T$. The $Tk$ retained examples, in order and with repetitions allowed, determine the unweighted vote. With EG, the population error bound holds with probability at least $1-2\delta$. |

### Chapter 12 · Online boosting

| Reference | What changed |
| --- | --- |
| [Definition 12.1](Chapter12.md#from-a-weak-learner-to-a-mixture-of-policies) and [Algorithm 37](Chapter12.md#algorithm-37-and-the-expected-regret-bound) | The binary loss is negative correlation. The weak guarantee includes $\gamma=1$, and the algorithm divides linear feedback by $2GD$ to give it range at most one. |
| [Lemma 12.4](Chapter12.md#ball-smoothing-and-the-projection-step) | The penalized loss introduced in §12.2.1 is $2G$-Lipschitz. Smoothing changes its value on $K$ by at most $2G\delta$, and the smoothed value at any point bounds the original loss of its projection. |
| [Theorem 12.5](Chapter12.md#theorem-125-with-a-revised-radius) | The revised radius $\delta=D\sqrt d/(\gamma\sqrt N)$ gives regret at most $6\sqrt d\,GDT/(\gamma\sqrt N)+2GD R/\gamma$. For fixed contexts and losses, the [expected regret bound](../../LeanOCO/Chapter12/Product.lean#L133) uses independent copies, each with a guarantee for fixed sequences of linear losses. |

### Chapter 13 · Blackwell approachability

| Reference | What changed |
| --- | --- |
| [Theorem 13.4 and Lemma 13.6](Chapter13.md#the-characterization-and-its-hypotheses) | Definition 13.2 allows an arbitrary payoff. The characterization and its minimax proof assume continuity and affinity in each argument separately. For $U(x,y)=(x-y)^2$ on $[0,1]$, every column admits a zero payoff, yet the farther endpoint forces a payoff of at least $1/4$ each round. |
| [Lemma 13.6 and Algorithm 38](Chapter13.md#the-forward-reduction) | The proof starts with $\max_y\min_x\mathrm{dist}(U(x,y),S)$, allowing the response to depend on the column. The algorithm chooses a direction from past observations, plays its response, observes the payoff and forms the current reward. Given the directional oracle, the payoff need not be affine. |
| [Lemma 13.8 and §13.3.3](Chapter13.md#the-reverse-reduction) | Translating the decision set to contain the origin justifies the diameter bound. For Blackwell’s theorem, intersect the polar with a closed ball containing all rewards. |
| [Algorithm 39 and Theorem 13.9](Chapter13.md#the-reverse-reduction) | The game receives linearized costs. Pairing its average payoff with the lifted comparator and using convexity gives the regret bound for the original costs. The approachability rate holds uniformly over cost sequences. |

## Verification status

No tracked corrections remain for Chapters 1–13.

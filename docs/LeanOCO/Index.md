# Proof guide and related work

Numbering follows [Version 3.0](https://www.ehazan.com/oco/OCO-v3.0.pdf) of Elad Hazan’s *Introduction to Online Convex Optimization*. See [numbering changes](Book.md#numbering-changes) for the corresponding references in the [earlier arXiv v3 PDF](https://arxiv.org/pdf/1909.05207v3#page=5). The [complete numbered index](Book.md) covers all 14 chapters. This guide gives additional proof components for Chapters 2–12 and pointers to related work. A link to an external module identifies a candidate for reuse. Its hypotheses, constants and quantifiers still need comparison with the book before it can count toward LeanOCO coverage.

The [verification notes](Corrections.md) describe the tracked corrections.

## Shared proofs

The result numbers link to the statements in each book. The last column links to the proof they share.

For projected gradient descent, [OCO 3.1](../../LeanOCO/Chapter03/OGD.lean#L119) first bounds regret against a [fixed comparator](../../LeanOCO/Chapter03/OGD.lean#L94). The resulting coefficient $3/2$ implies the coefficient $3$ in [OptML 4.2](../../LeanOptML/Chapter04.lean#L69). [Control 6.1](../../LeanControl/ChapterSix.lean#L27) applies the [bound for each loss sequence](../../LeanControl/Learning.lean#L62) and takes the supremum over admissible sequences.

| Method | [OCO](Book.md) | [OptML](../LeanOptML/Book.md) | [Control](../OnlineControl.md) | Reusable proof |
| --- | --- | --- | --- | --- |
| Projected gradient descent | [3.1](../../LeanOCO/Chapter03/OGD.lean#L119) | [4.2](../../LeanOptML/Chapter04.lean#L69) | [6.1](../../LeanControl/ChapterSix.lean#L27) | [`IsProjectedRun.convex_regret`](../../LeanOptimization/FirstOrder/Convex.lean#L100) |
| Strongly convex losses | [3.3](../../LeanOCO/Chapter03/OGD.lean#L129) | [4.4](../../LeanOptML/Chapter04.lean#L85) | — | [`IsProjectedRun.strong_observed`](../../LeanOptimization/FirstOrder/Strong.lean#L55) |
| Mirror descent | [5.6](../../LeanOCO/Chapter05/MirrorDescent.lean#L82) | [5.7](../../LeanOptML/Chapter05.lean#L67) | — | [`MirrorRun.regret_reverse`](../../LeanOptimization/Regularization/Mirror.lean#L118) |
| Full-matrix AdaGrad | [5.12](../../LeanOCO/Chapter05/Full.lean#L151) | [6.3](../../LeanOptML/Chapter06.lean#L103) | — | [`IsMetricRun.regret_le_drift`](../../LeanOptimization/Adaptive/Metric.lean#L154) |
| Frank–Wolfe | [7.1](../../LeanOCO/Chapter07/Offline.lean#L58) | [9.1](../../LeanOptML/Chapter09.lean#L73) | — | [`rate_on`](../../LeanOptimization/FrankWolfe/ConditionalGradient.lean#L160) |

The books also draw on different parts of the library. OCO uses [online Newton with subgradients](../../LeanOptimization/SecondOrder/OnlineNewton.lean#L208) and [online-to-batch concentration](../../LeanOptimization/Reductions/Bounded.lean#L177). OptML uses [projected variance reduction](../../LeanOptimization/VarianceReduction/Projected.lean#L94), [accelerated restarts](../../LeanOptimization/Acceleration/Restart.lean#L124) and [local Newton steps](../../LeanOptimization/SecondOrder/Local.lean#L283). Control shows how to [transfer a regret bound between policy classes](../../LeanControl/ChapterSix.lean#L47) when one class approximates the other uniformly over disturbances.

## Convex optimization and first-order methods · Chapters 2 and 3

The [Chapter 2 notes](Chapter02.md) describe the deterministic optimization results. The [Chapter 3 notes](Chapter03.md) give the online regret bounds and stochastic assumptions.

| Book item | LeanOCO proof components |
| --- | --- |
| Theorems 2.1 and 2.2 | [Metric projection and first-order optimality](../../LeanOCO/Chapter02/Projection.lean) |
| Algorithm 2 | [Gradient descent for an arbitrary nonnegative schedule](../../LeanOCO/Chapter02/Gradient.lean) |
| Algorithm 3, Theorem 2.3 and Lemmas 2.4–2.5 | [Polyak steps](../../LeanOCO/Chapter02/Polyak.lean), [four convergence rates](../../LeanOCO/Chapter02/PolyakRates.lean) |
| Algorithms 4–5, Theorem 2.6 and Lemma 2.7 | [Projected descent with and without regularization](../../LeanOCO/Chapter02/Descent.lean) |
| Lemma 2.8 | [Uniform ball smoothing](../../LeanOCO/Chapter02/Smoothing.lean) and [the derivative construction](../../LeanOCO/Chapter02/MixedDifference.lean) |
| Algorithm 6 and Lemma 2.9 | [Corrected step and bound](../../LeanOCO/Chapter02/Reduction.lean), [one-dimensional example](../../LeanOCO/Chapter02/SmoothingExample.lean) and [asymptotic obstruction](../../LeanOCO/Chapter02/SlowRate.lean) |
| Theorem 2.10 | [Weighted average of projected iterates](../../LeanOCO/Chapter02/Averaging.lean) |
| Algorithm 7, §2.5 | [SVM training and its data-dependent convergence bound](../../LeanOCO/Chapter02/SVM.lean) |
| Algorithm 8, Theorems 3.1 and 3.3 | [`IsOGDRun.regret_le_best` and `IsOGDRun.regret_le_log_best`](../../LeanOCO/Chapter03/OGD.lean) |
| Theorem 3.2 | [Independent signs](../../LeanOCO/Chapter03/RandomWalk.lean) and [the lower bound for randomized players](../../LeanOCO/Chapter03/MeasureLowerBound.lean) |
| Algorithm 9, Theorem 3.4 | [`sgd_measure_bound_best`](../../LeanOCO/Chapter03/MeasureSGD.lean) for a general distribution of trajectories |
| Algorithm 10 | [Stochastic SVM training](../../LeanOCO/Chapter03/SVM.lean) |

## Second-order methods · §§4.2–4.4

[Proof notes](Chapter04.md) cover the two logarithmic regret bounds and the role of the horizon.

| Book item | LeanOCO proof components in `LeanOCO.Chapter04` |
| --- | --- |
| Definition 4.1, Lemmas 4.2–4.3 | [Exp-concavity, directional Hessian test and lower model](../../LeanOCO/Chapter04/ExpConcave.lean) |
| Algorithm 11, Theorem 4.4 | [EWOO](../../LeanOCO/Chapter04/EWOO.lean), [weighted barycenters](../../LeanOCO/Chapter04/Barycenter.lean) and [volume comparison](../../LeanOCO/Chapter04/Volume.lean) |
| Algorithm 12, Theorem 4.5 | [Online Newton step recursion](../../LeanOCO/Chapter04/Newton.lean) and [regret](../../LeanOCO/Chapter04/NewtonBound.lean) |
| Lemmas 4.6–4.7 | [Weighted projection](../../LeanOCO/Chapter04/WeightedProjection.lean), [log determinant](../../LeanOCO/Chapter04/LogDet.lean) and [leverage sum](../../LeanOCO/Chapter04/Determinant.lean) |

## Regularization · §§5.1–5.6

[Proof notes](Chapter05.md) include the one-round check of both displays in Theorem 5.6.

| Book item | LeanOCO proof components in `LeanOCO.Chapter05` |
| --- | --- |
| Definition 5.1, §5.1 | [Bregman divergence and projection](../../LeanOCO/Chapter05/Bregman.lean), [intermediate Hessian and dual pairing](../../LeanOCO/Chapter05/LocalNorm.lean) |
| Algorithm 13, Theorem 5.2, Lemmas 5.3–5.4 | [Regularized leaders, stability, regret and tuning](../../LeanOCO/Chapter05/RFTL.lean) |
| Lazy Algorithm 14, Lemma 5.5 | [Run equivalence, transfer of regret and quadratic case](../../LeanOCO/Chapter05/Equivalence.lean) |
| Agile Algorithm 14, Theorem 5.6 | [Mirror descent bounds](../../LeanOCO/Chapter05/MirrorDescent.lean) for both orders of the Bregman divergence and [rates with coefficient four](../../LeanOCO/Chapter05/SimpleRates.lean) |
| Exercise 8 | [When the gauge is a norm](../../LeanOCO/Chapter05/Gauge.lean) |
| §5.4.1 | [Quadratic mirror descent and projected OGD](../../LeanOCO/Chapter05/Euclidean.lean) |
| Algorithm 15, Corollary 5.7 | [Entropy projection](../../LeanOCO/Chapter05/Entropy.lean) and [exponentiated gradient](../../LeanOCO/Chapter05/Exponentiated.lean) |

### Randomized regularization

[Proof notes](FPL.md) give the sharp uniform coefficient, examples and the two roles of exponential memorylessness.

| Book item | LeanOCO proof components in `LeanOCO.Chapter05` |
| --- | --- |
| Algorithms 16–17, Theorem 5.8 and Corollary 5.9 | [Density translations and oracle](../../LeanOCO/Chapter05/FPL.lean), [interpolation](../../LeanOCO/Chapter05/FPLSharp.lean), [matching lower bound](../../LeanOCO/Chapter05/FPLExample.lean) |
| §5.5, Exercise 6 | [Gaussian moments](../../LeanOCO/Chapter05/GaussianMoment.lean), [translation sensitivity](../../LeanOCO/Chapter05/GaussianShift.lean) and [regret](../../LeanOCO/Chapter05/Gaussian.lean) |
| Algorithm 18, Theorem 5.10, Exercise 7 | [Expert advice with one exponential draw per expert, switching and the expected maximum](../../LeanOCO/Chapter05/ExpertFPL.lean) |

### AdaGrad

[The sharp coefficient and corrections](AdaGrad.md) apply to both variants.

| Book item | LeanOCO proof components in `LeanOCO.Chapter05` |
| --- | --- |
| §5.6 | [OGD with a step size based on past and current gradients](../../LeanOCO/Chapter05/ScaleOGD.lean) |
| Algorithm 19, Theorem 5.12, Lemmas 5.13–5.15 | [Diagonal update](../../LeanOCO/Chapter05/Diagonal.lean), [full update](../../LeanOCO/Chapter05/Full.lean) and [matrix drift](../../LeanOCO/Chapter05/FullDrift.lean) |
| Lemma 5.11, Proposition 5.16, Corollary 5.17 | Fixed comparator optimization with the gradient range condition, [diagonal](../../LeanOCO/Chapter05/DiagonalOpt.lean) and [full](../../LeanOCO/Chapter05/FullOpt.lean) |
| Theorem 5.12, printed learning rate | [649-round counterexample](../../LeanOCO/Chapter05/DiagonalExample.lean) and [transfer to full matrices](../../LeanOCO/Chapter05/FullExample.lean) |
| Sharpness for every fixed normalized learning rate | [Diagonal coefficients](../../LeanOCO/Chapter05/DiagonalSharp.lean) and [full-matrix coefficients](../../LeanOCO/Chapter05/FullSharp.lean) |

## Bandit convex optimization · Chapter 6

[Proof notes](Chapter06.md) give the probability models, explicit constants and corrections.

| Book item | LeanOCO proof components in the Chapter06 namespace |
| --- | --- |
| Algorithm 20, Lemmas 6.1–6.2 | [Exploration, unbiased estimates and simplex projection](../../LeanOCO/Chapter06/Explore.lean) |
| Algorithm 21, Lemma 6.3 | [EXP3 with loss estimates and a second-moment bound](../../LeanOCO/Chapter06/Exp3.lean) |
| Definition 6.4, Algorithm 22, Lemma 6.5 | [First-order policies and the reduction using linear perturbations](../../LeanOCO/Chapter06/Bandit.lean) |
| Example 6.6 and Lemma 6.7 | [Random sign](../../LeanOCO/Chapter06/SphereScalar.lean), [polar integral](../../LeanOCO/Chapter06/SpherePolar.lean), [gradient identity](../../LeanOCO/Chapter06/Sphere.lean) and [sphere moments](../../LeanOCO/Chapter06/Isotropy.lean) |
| Corollary 6.8 | [Inverse transpose, symmetric case and quarter-turn counterexample](../../LeanOCO/Chapter06/Ellipsoid.lean) |
| Algorithm 23, Theorem 6.9 | [Query and projection](../../LeanOCO/Chapter06/FKM.lean), [expected regret](../../LeanOCO/Chapter06/FKMBound.lean) and [small-slope counterexample](../../LeanOCO/Chapter06/FKMExample.lean) |
| Definition 6.10 and Lemmas 6.11–6.12 | [Self-concordance](../../LeanOCO/Chapter06/Barrier.lean), [full rank on bounded domains](../../LeanOCO/Chapter06/BarrierRank.lean#L71), [constrained stability](../../LeanOCO/Chapter06/Barrier.lean#L201), [gauge estimate](../../LeanOCO/Chapter06/BarrierRadial.lean) and [Dikin feasibility](../../LeanOCO/Chapter06/BarrierDikin.lean) |
| Algorithm 24, Theorem 6.13 | [Spectral construction](../../LeanOCO/Chapter06/DikinMap.lean), [constrained leaders](../../LeanOCO/Chapter06/BarrierRegret.lean) and [SCRiBLe regret for fresh uniform draws](../../LeanOCO/Chapter06/SCRiBLe.lean) |

## Verified results · §7.3

The [proof notes](Chapter07.md) specify the initial index and the feasible set for the matrix example.

| Book item | LeanOCO proof components in `LeanOCO.Chapter07` |
| --- | --- |
| Algorithm 25, Theorem 7.1 | [`conditionalGradient_rate`](../../LeanOCO/Chapter07/Offline.lean) gives $2\beta D^2/(T+1)$ after $T\ge 1$ updates using [Lemmata][fw]. |
| Lemma 7.2 | [`offline_rate`](../../LeanOCO/Chapter07/OfflineRate.lean) solves the recurrence. The first bound applies after one update. |
| Equation (7.3), Algorithm 26 | [Masked gradient](../../LeanOCO/Chapter07/MatrixLoss.lean), [symmetric eigenvector oracle](../../LeanOCO/Chapter07/Symmetric.lean#L103), [fixed-trace convergence](../../LeanOCO/Chapter07/MatrixRate.lean#L43) and [rectangular linear step](../../LeanOCO/Chapter07/Rectangular.lean#L51). |

## Verified results · §7.5

[Section 7.5](https://www.ehazan.com/oco/OCO-v3.0.pdf#page=152) gives the algorithm, regret guarantee and tracking argument. Lean round `t` corresponds to book round `t + 1`. The current gradient enters the **next** regularized objective.

| Book item | LeanOCO proof components in `LeanOCO.Chapter07` |
| --- | --- |
| Algorithm 27 · Online conditional gradient | [`ocg_isRun`](../../LeanOCO/Chapter07/Oracle.lean) verifies the recursive algorithm. [Schedule](../../LeanOCO/Chapter07/Schedule.lean) defines `ocgStep`. [Progress](../../LeanOCO/Chapter07/Progress.lean) defines `quadratic` and `quadGrad`. |
| Lemma 7.4 · Tracking the exact leader | [`IsOCGRun.tracking`](../../LeanOCO/Chapter07/OnlineConditionalGradient.lean) proves the bound. [`quadratic_progress_drift`](../../LeanOCO/Chapter07/Progress.lean) gives the one-step recurrence. [`tracking_bound`](../../LeanOCO/Chapter07/Tracking.lean) iterates it. |
| Theorem 7.3 · Regret | [`IsOCGRun.regret_le`](../../LeanOCO/Chapter07/OnlineConditionalGradient.lean#L113) proves $R_T(u)\le 8DGT^{3/4}$ for each feasible comparator. [`regret_le_of_leader_gap`](../../LeanOCO/Chapter07/Leaders.lean) separates the exact leader's regret from the approximation cost. [`sum_sqrt_gap_le_sharp`](../../LeanOCO/Chapter07/Sums.lean) controls that cost. |

The objective uses the full squared norm. Its quadratic remainder is $\sigma_t^2\lVert v_t-x_t\rVert^2$, which is at most $D^2\sigma_t^2$. The changing objective contributes a separate drift term.

## Games, duality and regret · Chapter 8

The [Chapter 8 notes](Chapter08.md) give the proof of LP duality, the minimax argument, and all five exercises. The [revised Algorithm 28](../../LeanOCO/Chapter08/Algorithm.lean#L81) uses the learning rate of Corollary 5.7 with arbitrary mixed best responses. The [alternative analysis](../../LeanOCO/Chapter08/Game.lean#L206) gives a sharper bound with a different learning rate.

## Learning theory and generalization · Chapter 9

The [Chapter 9 notes](Chapter09.md) cover all seven exercises and four proofs on general probability spaces. [Empirical risk minimization](Chapter09.md#finite-classes-and-pac-learning) uses a uniform bound over a finite class. [Online-to-batch conversion](Chapter09.md#online-to-batch) applies [Azuma’s inequality](Chapter09.md#martingales) separately to the learner and the comparator. For [sample compression](Chapter09.md#compression), fixing $k$ positions leaves $T-k$ independent tests.

## Learning in changing environments · Chapter 10

The [Chapter 10 notes](Chapter10.md) cover dynamic regret and interval guarantees. [Dyadic pruning](Chapter10.md#interval-and-resource-bounds) bounds the number of simultaneous restarts and the regret of FLH2. The [exercises](Chapter10.md#exercises) include tracking with Fixed Share, an update that needs no horizon, and lower bounds for two OGD variants.

## Boosting and regret · Chapter 11

The [Chapter 11 notes](Chapter11.md) derive a strict majority from regret and prove both stopping cases for AdaBoost. The [generalization proof](Chapter11.md#generalization-of-the-unweighted-vote) counts the examples needed to reconstruct the vote after confidence amplification. The [exercises](Chapter11.md#exercises) give an OGD round bound and an explicit sample size.

## Online boosting · Chapter 12

[Theorem 12.2](Chapter12.md#boosting-with-a-single-weak-learner) shows that the single call per round in [Algorithm 36](../../LeanOCO/Chapter12/OneCall.lean#L45) suffices when the weak learner’s guarantee covers feedback chosen after its current prediction. The [two-expert example](Chapter12.md#two-experts-and-independent-copies) shows why an expected guarantee for fixed linear losses alone is insufficient. [Algorithm 37](Chapter12.md#algorithm-37-and-the-expected-regret-bound) uses independent copies to recover the expected bound in [Theorem 12.5](Chapter12.md#theorem-125-with-a-revised-radius).

## Chapter map

The links below point to local proof notes. The [numbered index](Book.md) links individual book items to Lean declarations.

| Ch. | Topic | Status and starting point |
| --- | --- | --- |
| 1 | Introduction | [Weighted majority and Hedge](Chapter01.md) |
| 2 | Basic Concepts in Convex Optimization | [Theorems and Lemmas 2.1–2.10](Chapter02.md), including the Polyak progress lemma and a contraction proof for regularized descent. |
| 3 | First-Order Algorithms for Online Convex Optimization | [Theorems 3.1–3.4](Chapter03.md), including general probability spaces for the stochastic results. |
| 4 | Second-Order Methods | [Exp-concavity, EWOO and Online Newton Step](Chapter04.md), with chosen subgradients and explicit horizon conditions. |
| 5 | Regularization | [§§5.1–5.4](Chapter05.md), [§5.5](FPL.md) and [§5.6](AdaGrad.md), including both orders of the Bregman divergence, perturbations and adaptive metrics. |
| 6 | Bandit Convex Optimization | [Algorithms 20–24](Chapter06.md), with corrections to Corollary 6.8 and Theorem 6.9. SCRiBLe assumes a trajectory law with fresh uniform samples. |
| 7 | Projection-Free Algorithms | [Theorems 7.1 and 7.3, Lemmas 7.2 and 7.4](Chapter07.md). Algorithm 26 uses the fixed-trace hull. |
| 8 | Games, Duality, and Regret | [Farkas, LP duality and minimax](Chapter08.md) |
| 9 | Learning Theory, Generalization, and Online Convex Optimization | [PAC learning, online to batch and compression](Chapter09.md) |
| 10 | Learning in Changing Environments | [Dynamic regret, Fixed Share and history algorithms](Chapter10.md) |
| 11 | Boosting and Regret | [Weak learning, boosting and AdaBoost](Chapter11.md) |
| 12 | Online Boosting | [Weak online learners, smoothing and regret](Chapter12.md) |
| 13 | Blackwell Approachability and Online Convex Optimization | [Blackwell’s theorem and both reductions](Chapter13.md) |

## Related external declarations

| Book item | Candidate | Relationship to the local proof |
| --- | --- | --- |
| Theorem 1.5 | [ATLAS Hedge][hedge] | The local proof reuses the Chapter 5 update and the Chapter 6 one-step estimate. |
| Theorem 3.1 | [`ogd_regret_le_three_halves`][ogd] | LeanOCO derives the projection inequalities and both regret formulations. |
| Theorem 3.2 | [CSLib Frontier][lower] and [ATLAS][lowerat] | LeanOCO uses an interval and allows arbitrary independent random seeds. |
| Theorem 3.3 | [`ogd_regret_le_log`][ogd] | LeanOCO uses the quadratic lower model with coefficient $\alpha/2$ and begins with $1/\alpha$. |
| Algorithm 12, Theorem 4.5 | [`IsONSRun` and `ons_regret_le_hazan`][ons] | LeanOCO uses actual weighted minimizers and also gives a bound using the observed gradients. |
| Algorithm 13, Lemmas 5.3–5.4 | [CSLib Frontier][ftrl] | Related formulation. The local proof tracks the regularizer scaling and prefix indexing of the book. |
| Algorithm 19 | [CSLib Frontier][ada] | Related work. LeanOCO derives the exact constants for both variants with possibly singular matrices. |
| Algorithm 21 | [Reward-based EXP3][exp3] | LeanOCO uses the loss-based update of §6.2.1 and computes the expectation recursively. |
| Theorem 8.3 | [Zero-sum games][game] | The local minimax proof takes the limit of finite-time regret guarantees. |
| Theorem 9.5 | [Online-to-batch conversion][batch] | The general proof uses two martingales. The finite i.i.d. proof combines them into one. |
| Theorem 10.1 | [Dynamic regret][dynamic] | The local proof retains the comparator movement term and the squared diameter separately. |
| Algorithm 35 | [AdaBoost][boost] | The local proof models weak calls with a finite sampling tree and handles weighted errors of zero and one. |
| Theorem 13.4 | [Blackwell approachability][blackwell] | The local proofs include causal strategies for both directions of the reduction. |

[hedge]: https://github.com/facebookresearch/atlas-lean/blob/3a66aaa9acf257341f3bf192c5b9d0417cac2553/CSLibExt/MachineLearning/Hedge.lean
[ogd]: https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/MachineLearning/OnlineLearning/OnlineGradientDescent.lean
[lower]: https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/MachineLearning/OnlineLearning/OCOLowerBound.lean
[lowerat]: https://github.com/facebookresearch/atlas-lean/blob/3a66aaa9acf257341f3bf192c5b9d0417cac2553/CSLibExt/MachineLearning/OnlineConvexLowerBound.lean
[ons]: https://github.com/facebookresearch/atlas-lean/blob/3a66aaa9acf257341f3bf192c5b9d0417cac2553/CSLibExt/MachineLearning/OnlineNewtonStep.lean
[ftrl]: https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/MachineLearning/OnlineLearning/FTRL/Core.lean
[ada]: https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/MachineLearning/OnlineLearning/AdaGrad.lean
[exp3]: https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/MachineLearning/OnlineLearning/Bandits/EXP3Gamma.lean
[fw]: https://lemmata.iol.berlin/frank-wolfe-core/
[game]: https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/GameTheory/Bimatrix/ZeroSum.lean
[batch]: https://github.com/facebookresearch/atlas-lean/blob/3a66aaa9acf257341f3bf192c5b9d0417cac2553/CSLibExt/MachineLearning/OnlineToBatch.lean
[dynamic]: https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/MachineLearning/OnlineLearning/DynamicRegret.lean
[boost]: https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/MachineLearning/Boosting/AdaBoost.lean
[blackwell]: https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/MachineLearning/OnlineLearning/Blackwell.lean

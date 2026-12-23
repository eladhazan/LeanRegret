# The OCO book in Lean

This guide follows [Version 3.0 of the book](https://www.ehazan.com/oco/OCO-v3.0.pdf). The [arXiv v4 snapshot](https://arxiv.org/abs/1909.05207v4) of December 22, 2026 also includes all 14 chapters. See [numbering changes](#numbering-changes) for the corresponding references in the [earlier 2023 arXiv v3 PDF](https://arxiv.org/pdf/1909.05207v3). Each chapter begins with a link to its proof notes. Each row points to a Lean declaration, sometimes one of several needed for the result. For alternatives and the exact hypotheses see the notes and the [statement checks](Corrections.md).

The tables cover 88 numbered results, 16 definitions, one numbered example and 40 numbered algorithms. Separate entries cover the two-expert example in §12.2.2 and Remark 3 after Theorem 12.5. The chapter notes give the assumptions and describe any revisions to the statements in arXiv v3. An algorithm may appear as a recursion, a specification of legal runs or a reduction with an oracle. The [exercise index](../OCOSolutions/README.md) covers all 79 exercises separately.

[Read the solutions](https://www.ehazan.com/oco/solutions/OCO-Solutions.pdf) or use `import OCOSolutions` for their Lean proofs. For Chapter 6, see the two proofs of the [mixed-feedback lower bound](../OCOSolutions/MixedFeedback.md) and the [log-free bound for one query](../OCOSolutions/OneQuery.md).

[Shared proofs](Index.md#shared-proofs) · [OptML index](../LeanOptML/Book.md) · [Proof guide](Index.md) · [Axiom audit](../../tests/LeanOCOAudit.lean)

## Numbering changes

Version 3.0 adds Chapter 14 as well as Algorithm 36 and Theorem 12.2 in §12.2.1. All other changes in numbering are listed below.

| Topic | Version 3.0 | Earlier arXiv v3 (2023) |
| --- | --- | --- |
| Extension operator | Definition 12.3 | Definition 12.2 |
| Extension bounds | Lemma 12.4 | Lemma 12.3 |
| Online boosting with several learners | Algorithm 37 | Algorithm 36 |
| Regret bound for online boosting | Theorem 12.5 | Theorem 12.4 |
| Regret on smooth losses | Lemma 12.6 | Lemma 12.5 |
| From OCO to approachability | Algorithm 38 | Algorithm 37 |
| From approachability to OCO | Algorithm 39 | Algorithm 38 |

[Ch. 1](#chapter-1) · [Ch. 2](#chapter-2) · [Ch. 3](#chapter-3) · [Ch. 4](#chapter-4) · [Ch. 5](#chapter-5) · [Ch. 6](#chapter-6) · [Ch. 7](#chapter-7) · [Ch. 8](#chapter-8) · [Ch. 9](#chapter-9) · [Ch. 10](#chapter-10) · [Ch. 11](#chapter-11) · [Ch. 12](#chapter-12) · [Ch. 13](#chapter-13) · [Ch. 14](#chapter-14)

## Chapter 1

[Learning from expert advice](Chapter01.md) · [Read Chapter 1](https://www.ehazan.com/oco/OCO-v3.0.pdf#page=25)

| Book item | Lean declaration | What it covers |
| --- | --- | --- |
| Theorem 1.1 | [`deterministic_lower_bound`](../../LeanOCO/Chapter01/Experts.lean#L32) | A deterministic learner versus two opposing experts |
| Theorem 1.2 | [`expert_guarantees`](../../LeanOCO/Chapter01/Majority.lean#L152) | Both guarantees, strict deterministic inequality for at least two experts |
| Lemma 1.3 | [`weighted_majority`](../../LeanOCO/Chapter01/Majority.lean#L143) | Deterministic weighted vote |
| Lemma 1.4 | [`rwm`](../../LeanOCO/Chapter01/Majority.lean#L110) | Randomized expert sampled from the normalized weights |
| Theorem 1.5 | [`hedge_second_order`](../../LeanOCO/Chapter01/Experts.lean#L95) | Hedge for nonnegative losses, with half the printed second-moment coefficient |
| Algorithm 1 | [`hedge`](../../LeanOCO/Chapter01/Experts.lean#L119) | Hedge with the exponential update of Chapter 5 |

## Chapter 2

[Convex optimization](Chapter02.md) · [Read Chapter 2](https://www.ehazan.com/oco/OCO-v3.0.pdf#page=41)

| Book item | Lean declaration | What it covers |
| --- | --- | --- |
| Theorem 2.1 | [`IsProjection.pythagorean`](../../LeanOCO/Chapter02/Projection.lean#L44) | Projection inequality |
| Theorem 2.2 | [`first_order_optimality`](../../LeanOCO/Chapter02/Projection.lean#L85) | First-order necessary condition |
| Theorem 2.3 | [`polyak_rate`](../../LeanOCO/Chapter02/PolyakRates.lean#L226) | Best iterate under Polyak steps |
| Lemma 2.4 | [`LowerModel.distance_le`](../../LeanOCO/Chapter02/Polyak.lean#L37) | Distance, gradient and gap comparisons with curvature |
| Lemma 2.5 | [`LowerModel.polyak_progress`](../../LeanOCO/Chapter02/Polyak.lean#L157) | Polyak progress and [convergence rates](../../LeanOCO/Chapter02/PolyakRates.lean#L33) for the average, best and last iterates |
| Theorem 2.6 | [`IsGDRun.exponential`](../../LeanOCO/Chapter02/Descent.lean#L120) | Projected descent with both curvature bounds |
| Lemma 2.7 | [`ridgeGD_contraction_rate`](../../LeanOCO/Chapter02/Descent.lean#L312) | Regularized gradient descent for T ≥ 2. A [telescoping proof](../../LeanOCO/Chapter02/Descent.lean#L260) covers the step in arXiv v3 |
| Lemma 2.8 | [`ballSmooth_models`](../../LeanOCO/Chapter02/Reduction.lean#L135) | Uniform ball smoothing and its first-order models |
| Lemma 2.9 | [`smoothGD_rate`](../../LeanOCO/Chapter02/Reduction.lean#L182) | Ball smoothing with the reciprocal smoothness step for T ≥ 2 |
| Theorem 2.10 | [`weightedGD_spec`](../../LeanOCO/Chapter02/Averaging.lean#L103) | Weighted average for strongly convex losses |
| Algorithm 2 | [`gradientDescent_bound`](../../LeanOCO/Chapter02/Gradient.lean#L46) | Unconstrained descent, arbitrary nonnegative schedule |
| Algorithm 3 | [`polyak`](../../LeanOCO/Chapter02/Polyak.lean#L100) | Polyak steps |
| Algorithm 4 | [`basicGD`](../../LeanOCO/Chapter02/Descent.lean#L34) | Projected gradient descent |
| Algorithm 5 | [`ridgeGD`](../../LeanOCO/Chapter02/Descent.lean#L142) | Reduction for smooth objectives |
| Algorithm 6 | [`smoothGD`](../../LeanOCO/Chapter02/Reduction.lean#L145) | Reduction for nonsmooth objectives using the smoothness of the averaged loss |
| Algorithm 7 | [`train_bound`](../../LeanOCO/Chapter02/SVM.lean#L121) | Support vector machine, full subgradient |

## Chapter 3

[First-order algorithms](Chapter03.md) · [Read Chapter 3](https://www.ehazan.com/oco/OCO-v3.0.pdf#page=65)

| Book item | Lean declaration | What it covers |
| --- | --- | --- |
| Theorem 3.1 | [`IsOGDRun.regret_le_best`](../../LeanOCO/Chapter03/OGD.lean#L119) | Projected online gradient descent |
| Theorem 3.2 | [`measure_regret_lower_bound`](../../LeanOCO/Chapter03/MeasureLowerBound.lean#L61) | Randomized lower bound with any independent random seed and integrable regret |
| Theorem 3.3 | [`IsOGDRun.regret_le_log_best`](../../LeanOCO/Chapter03/OGD.lean#L129) | Strong convexity and logarithmic regret |
| Theorem 3.4 | [`sgd_measure_bound_best`](../../LeanOCO/Chapter03/MeasureSGD.lean#L46) | Stochastic gradient descent on a general probability space, with unbiased estimates and a second-moment bound |
| Algorithm 8 | [`ogd`](../../LeanOCO/Chapter03/OGD.lean#L26) | Online gradient descent |
| Algorithm 9 | [`sgd`](../../LeanOCO/Chapter03/SGD.lean#L35) | Stochastic gradient descent |
| Algorithm 10 | [`expected_bound`](../../LeanOCO/Chapter03/SVM.lean#L151) | Support vector machine with fresh uniform indices and inverse-time steps |

## Chapter 4

[Second-order methods](Chapter04.md) · [Read Chapter 4](https://www.ehazan.com/oco/OCO-v3.0.pdf#page=77)

| Book item | Lean declaration | What it covers |
| --- | --- | --- |
| Definition 4.1 | [`ExpConcaveOn`](../../LeanOCO/Chapter04/ExpConcave.lean#L34) | Exponential concavity |
| Lemma 4.2 | [`expConcave_iff_hessian`](../../LeanOCO/Chapter04/ExpConcave.lean#L120) | Directional Hessian characterization |
| Lemma 4.3 | [`expConcave_lower_of_subgradient`](../../LeanOCO/Chapter04/ExpConcave.lean#L63) | Quadratic lower bound for a chosen subgradient, including at the boundary |
| Theorem 4.4 | [`ewoo_regret_best`](../../LeanOCO/Chapter04/EWOO.lean#L130) | Exponentially weighted online optimization on a convex body of positive volume for T > 1 |
| Theorem 4.5 | [`IsONSRun.regret_le_best_of_subgradient`](../../LeanOCO/Chapter04/NewtonBound.lean#L91) | Online Newton step with bounded subgradients for T ≥ 4 |
| Lemma 4.6 | [`IsONSRun.regret_le_leverage_of_subgradient`](../../LeanOCO/Chapter04/NewtonBound.lean#L68) | Online Newton step via leverage scores for every horizon |
| Lemma 4.7 | [`trace_sub_le_logdet`](../../LeanOCO/Chapter04/LogDet.lean#L38) | Matrix log-determinant inequality |
| Algorithm 11 | [`ewoo`](../../LeanOCO/Chapter04/EWOO.lean#L80) | Exponentially weighted online optimization |
| Algorithm 12 | [`ons`](../../LeanOCO/Chapter04/Newton.lean#L29) | Online Newton step |

## Chapter 5

[Regularization](Chapter05.md) · [FPL](FPL.md) · [AdaGrad](AdaGrad.md) · [Read Chapter 5](https://www.ehazan.com/oco/OCO-v3.0.pdf#page=93)

| Book item | Lean declaration | What it covers |
| --- | --- | --- |
| Definition 5.1 | [`bregman`](../../LeanOCO/Chapter05/Bregman.lean#L23) | Bregman divergence |
| Theorem 5.2 | [`IsRFTLRun.regret_le`](../../LeanOCO/Chapter05/RFTL.lean#L108) | Regularized leader bound |
| Lemma 5.3 | [`IsRFTLRun.regret_le_stability`](../../LeanOCO/Chapter05/RFTL.lean#L61) | Stability decomposition |
| Lemma 5.4 | [`IsRFTLRun.be_the_leader`](../../LeanOCO/Chapter05/RFTL.lean#L54) | Be the leader with initialization |
| Lemma 5.5 | [`lazyOMDRun_iff_rftlRun`](../../LeanOCO/Chapter05/Equivalence.lean#L34) | Lazy mirror descent and linearized regularized leaders |
| Theorem 5.6 | [`IsAgileOMDRun.regret_le_reverse`](../../LeanOCO/Chapter05/MirrorDescent.lean#L82) | Agile mirror descent with the local norm of §5.1 |
| Corollary 5.7 | [`eg_regret_le_tuned`](../../LeanOCO/Chapter05/Exponentiated.lean#L220) | Entropic update on a simplex |
| Theorem 5.8 | [`Oracle.mean_regret_sharp`](../../LeanOCO/Chapter05/FPLSharp.lean#L186) | Follow the perturbed leader for convex losses with a tuned step size |
| Corollary 5.9 | [`Oracle.sampled_regret_sharp`](../../LeanOCO/Chapter05/FPLSharp.lean#L174) | Sampled linear leader in expectation |
| Theorem 5.10 | [`algorithm18`](../../LeanOCO/Chapter05/ExpertFPL.lean#L578) | Expert advice with exponential perturbations |
| Lemma 5.11 | [`full_trace_eq_sqrt_min`](../../LeanOCO/Chapter05/FullOpt.lean#L110) | Trace and optimal metric, including the range condition |
| Theorem 5.12 | [`IsFullRun.regret_le_tuned`](../../LeanOCO/Chapter05/Full.lean#L151) | AdaGrad with the step size used in the proof. The notes cover both variants |
| Lemma 5.13 | [`IsFullRun.regret_le_drift`](../../LeanOCO/Chapter05/Full.lean#L133) | Time-varying potential and metric drift |
| Lemma 5.14 | [`full_solve_trace`](../../LeanOCO/Chapter05/FullOpt.lean#L52) | Terminal energy, allowing singular matrices |
| Lemma 5.15 | [`full_drift_sum`](../../LeanOCO/Chapter05/FullDrift.lean#L53) | Sum of metric changes |
| Proposition 5.16 | [`full_opt_penalized`](../../LeanOCO/Chapter05/FullOpt.lean#L73) | Positive semidefinite metric optimization |
| Corollary 5.17 | [`full_cost_minimum`](../../LeanOCO/Chapter05/FullOpt.lean#L104) | Optimal fixed comparator cost |
| Algorithm 13 | [`IsRFTLRun`](../../LeanOCO/Chapter05/RFTL.lean#L28) | Regularized follow the leader |
| Algorithm 14 | [`IsAgileOMDRun`](../../LeanOCO/Chapter05/MirrorDescent.lean#L26) | Online mirror descent, lazy variant in Lemma 5.5 |
| Algorithm 15 | [`egPlay`](../../LeanOCO/Chapter05/Exponentiated.lean#L36) | Exponentiated gradient |
| Algorithm 16 | [`mean`](../../LeanOCO/Chapter05/FPL.lean#L138) | Mean perturbed leader for convex costs |
| Algorithm 17 | [`play`](../../LeanOCO/Chapter05/FPL.lean#L134) | Sampled perturbed leader for linear costs |
| Algorithm 18 | [`play`](../../LeanOCO/Chapter05/ExpertFPL.lean#L460) | Perturbed leader for expert advice |
| Algorithm 19 | [`fullAdaGrad`](../../LeanOCO/Chapter05/Full.lean#L86) | AdaGrad, with the diagonal variant in Diagonal.lean |

## Chapter 6

[Bandit convex optimization](Chapter06.md) · [Read Chapter 6](https://www.ehazan.com/oco/OCO-v3.0.pdf#page=123)

| Book item | Lean declaration | What it covers |
| --- | --- | --- |
| Lemma 6.1 | [`regret_le_best`](../../LeanOCO/Chapter06/Explore.lean#L313) | Exploration and projected gradient descent |
| Lemma 6.2 | [`played_le_estimated`](../../LeanOCO/Chapter06/Explore.lean#L117) | Conditional cost of exploration |
| Lemma 6.3 | [`regret_tuned`](../../LeanOCO/Chapter06/Exp3.lean#L241) | Loss-based EXP3 |
| Definition 6.4 | [`play`](../../LeanOCO/Chapter06/Bandit.lean#L28) | First-order strategy as a function of past signals |
| Lemma 6.5 | [`first_order_reduction`](../../LeanOCO/Chapter06/Bandit.lean#L79) | Bandit reduction using unbiased estimates |
| Example 6.6 | [`random_sign_estimate_tendsto`](../../LeanOCO/Chapter06/SphereScalar.lean#L22) | Random sign in one dimension |
| Lemma 6.7 | [`sphere_gradient`](../../LeanOCO/Chapter06/Sphere.lean#L145) | Gradient identity for continuous losses in positive finite dimension |
| Corollary 6.8 | [`gradient`](../../LeanOCO/Chapter06/Ellipsoid.lean#L41) | Corrected. Inverse transpose for general invertible maps |
| Theorem 6.9 | [`regret_tuned`](../../LeanOCO/Chapter06/FKMBound.lean#L150) | Corrected coefficient for FKM |
| Definition 6.10 | [`IsBarrier`](../../LeanOCO/Chapter06/Barrier.lean#L31) | Barrier hypotheses and full rank on bounded domains |
| Lemma 6.11 | [`gauge_bound`](../../LeanOCO/Chapter06/BarrierRadial.lean#L120) | Barrier geometry and Dikin feasibility |
| Lemma 6.12 | [`constrained_distance`](../../LeanOCO/Chapter06/Barrier.lean#L201) | Local distance between constrained minimizers under a linear perturbation |
| Theorem 6.13 | [`IsRun.regret_tuned`](../../LeanOCO/Chapter06/SCRiBLe.lean#L203) | SCRiBLe given a trajectory law with fresh uniform directions and integrability |
| Algorithm 20 | [`expectedLoss`](../../LeanOCO/Chapter06/Explore.lean#L168) | Simple multiarmed bandit with exploration |
| Algorithm 21 | [`expectedLoss`](../../LeanOCO/Chapter06/Exp3.lean#L43) | EXP3 |
| Algorithm 22 | [`first_order_reduction`](../../LeanOCO/Chapter06/Bandit.lean#L79) | First-order reduction to bandit feedback |
| Algorithm 23 | [`regret`](../../LeanOCO/Chapter06/FKM.lean#L78) | FKM with a shrunken decision set |
| Algorithm 24 | [`IsRun`](../../LeanOCO/Chapter06/SCRiBLe.lean#L145) | SCRiBLe with spectral sampling |

## Chapter 7

[Projection-free algorithms](Chapter07.md) · [Read Chapter 7](https://www.ehazan.com/oco/OCO-v3.0.pdf#page=143)

| Book item | Lean declaration | What it covers |
| --- | --- | --- |
| Theorem 7.1 | [`conditionalGradient_rate_on`](../../LeanOCO/Chapter07/Offline.lean#L58) | Frank–Wolfe after at least one update, with bounds on the feasible set. The [calculus variant](../../LeanOCO/Chapter07/Offline.lean#L76) uses global smoothness. |
| Lemma 7.2 | [`offline_rate`](../../LeanOCO/Chapter07/OfflineRate.lean#L42) | Frank–Wolfe recurrence starting after the first update |
| Theorem 7.3 | [`IsOCGRun.regret_le`](../../LeanOCO/Chapter07/OnlineConditionalGradient.lean#L113) | Online conditional gradient with the book’s regret constant 8 |
| Lemma 7.4 | [`IsOCGRun.tracking`](../../LeanOCO/Chapter07/OnlineConditionalGradient.lean#L35) | Tracking an exact leader |
| Algorithm 25 | [`conditionalGradient`](../../LeanOCO/Chapter07/Offline.lean#L28) | Frank–Wolfe based on Lemmata |
| Algorithm 26 | [`matrixCompletion_psd_rate`](../../LeanOCO/Chapter07/MatrixRate.lean#L43) | Matrix completion with symmetric gradients and a fixed trace |
| Algorithm 27 | [`ocg_isRun`](../../LeanOCO/Chapter07/Oracle.lean#L80) | Online conditional gradient |

## Chapter 8

[Games, duality and regret](Chapter08.md) · [Read Chapter 8](https://www.ehazan.com/oco/OCO-v3.0.pdf#page=159)

| Book item | Lean declaration | What it covers |
| --- | --- | --- |
| Theorem 8.1 | [`attained`](../../LeanOCO/Chapter08/Duality.lean#L125) | LP duality with attainment, plus the both-infeasible case |
| Definition 8.2 | [`payoff`](../../LeanOCO/Chapter08/Game.lean#L30) | Finite two-player zero-sum games |
| Theorem 8.3 | [`minimax_eq`](../../LeanOCO/Chapter08/Minimax.lean#L135) | Exact minimax via regret and compactness |
| Lemma 8.4 | [`algorithm28_value`](../../LeanOCO/Chapter08/Algorithm.lean#L123) | Mixed best responses and the bound from Corollary 5.7 |
| Algorithm 28 | [`algorithm28_approx`](../../LeanOCO/Chapter08/Algorithm.lean#L135) | Approximate solution of the game LP with the revised learning rate |

## Chapter 9

[Learning theory and generalization](Chapter09.md) · [Read Chapter 9](https://www.ehazan.com/oco/OCO-v3.0.pdf#page=171)

| Book item | Lean declaration | What it covers |
| --- | --- | --- |
| Theorem 9.1 | [`no_free_lunch`](../../LeanOCO/Chapter09/NoFreeLunch.lean#L100) | Binary targets on a finite domain, deterministic learner |
| Definition 9.2 | [`PAC`](../../LeanOCO/Chapter09/PAC.lean#L27) | Proper learning under realizability |
| Definition 9.3 | [`AgnosticPAC`](../../LeanOCO/Chapter09/PAC.lean#L34) | Proper agnostic learning |
| Theorem 9.4 | [`measure_erm_confidence`](../../LeanOCO/Chapter09/MeasureERM.lean#L84) | Finite class and independent bounded losses for each hypothesis |
| Theorem 9.5 | [`measure_online_to_batch`](../../LeanOCO/Chapter09/MeasureBatch.lean#L95) | Two conditional sampling gaps and convex population risk |
| Definition 9.6 | [`Martingale`](../../LeanOCO/Chapter09/Azuma.lean#L31) | Martingale via testing against the past |
| Theorem 9.7 | [`measure_azuma`](../../LeanOCO/Chapter09/MeasureAzuma.lean#L60) | General filtration with almost surely unit-bounded increments |
| Definition 9.8 | [`Compresses`](../../LeanOCO/Chapter09/Compression.lean#L25) | Finite-law variant allowing ordered tuples with repetitions |
| Theorem 9.9 | [`measure_compression_book`](../../LeanOCO/Chapter09/MeasureCompression.lean#L135) | Measurable compression from distinct i.i.d. sample positions |
| Algorithm 29 | [`batch`](../../LeanOCO/Chapter09/Generalization.lean#L134) | Online-to-batch averaging |

## Chapter 10

[Learning in changing environments](Chapter10.md) · [Read Chapter 10](https://www.ehazan.com/oco/OCO-v3.0.pdf#page=189)

| Book item | Lean declaration | What it covers |
| --- | --- | --- |
| Theorem 10.1 | [`dynamic_tuned`](../../LeanOCO/Chapter10/Dynamic.lean#L103) | Path-dependent dynamic regret |
| Definition 10.2 | [`adaptiveRegret`](../../LeanOCO/Chapter10/Mixture.lean#L67) | Worst interval regret |
| Theorem 10.3 | [`fixed_regret`](../../LeanOCO/Chapter10/FixedShare.lean#L147) | Fixed Share on an arbitrary interval |
| Lemma 10.4 | [`fixed_step`](../../LeanOCO/Chapter10/FixedShare.lean#L101) | Exp-concave mixture and weight update |
| Theorem 10.5 | [`flh_regret`](../../LeanOCO/Chapter10/History.lean#L224) | Follow the Leading History with restarts |
| Theorem 10.6 | [`simple_flh_regret`](../../LeanOCO/Chapter10/FixedShare.lean#L162) | Fixed Share over all restart times |
| Theorem 10.7 | [`flh2_regret_log`](../../LeanOCO/Chapter10/History.lean#L293) | Adaptive regret of FLH2 for T > 2 |
| Proposition 10.8 | [`Schedule.raw_step`](../../LeanOCO/Chapter10/HistoryCheck.lean#L23) | The revised bound adds log(t/(t − 1)) for a continuing expert |
| Lemma 10.9 | [`Schedule.restart_interval`](../../LeanOCO/Chapter10/History.lean#L212) | Comparison over the lifetime of a retained expert |
| Lemma 10.10 | [`flh2_level`](../../LeanOCO/Chapter10/History.lean#L236) | Dyadic covering of an arbitrary interval |
| Algorithm 30 | [`fixedPlay`](../../LeanOCO/Chapter10/FixedShare.lean#L92) | Fixed Share |
| Algorithm 31 | [`historyPlay`](../../LeanOCO/Chapter10/History.lean#L133) | Follow the Leading History |
| Algorithm 32 | [`simple_flh_regret`](../../LeanOCO/Chapter10/FixedShare.lean#L162) | Simple-FLH with feasible predictions for future experts |
| Algorithm 33 | [`flh2_regret_log`](../../LeanOCO/Chapter10/History.lean#L293) | FLH2 with dyadic pruning |

## Chapter 11

[Boosting and regret](Chapter11.md) · [Read Chapter 11](https://www.ehazan.com/oco/OCO-v3.0.pdf#page=205)

| Book item | Lean declaration | What it covers |
| --- | --- | --- |
| Definition 11.1 | [`WeakPAC`](../../LeanOCO/Chapter11/Strong.lean#L165) | Weak PAC learning on finite input domains |
| Theorem 11.2 | [`algorithm34`](../../LeanOCO/Chapter11/Reduction.lean#L245) | Zero training error with probability at least 1 − δ by comparison with each example |
| Algorithm 34 | [`algorithm34`](../../LeanOCO/Chapter11/Reduction.lean#L245) | Boosting via online convex optimization and a [generalization bound](../../LeanOCO/Chapter11/Amplified.lean#L63) for the unweighted vote with EG |
| Algorithm 35 | [`algorithm35`](../../LeanOCO/Chapter11/AdaBoost.lean#L223) | AdaBoost with early stopping at weighted error zero or one |

## Chapter 12

[Online boosting](Chapter12.md) · [Read Chapter 12](https://www.ehazan.com/oco/OCO-v3.0.pdf#page=215)

| Book item | Lean declaration | What it covers |
| --- | --- | --- |
| Definition 12.1 | [`IsWeak`](../../LeanOCO/Chapter12/Weak.lean#L35) | Weak online learner |
| Algorithm 36 | [`OneCall.scaled`](../../LeanOCO/Chapter12/OneCall.lean#L45), [`scaled_causal`](../../LeanOCO/Chapter12/OneCall.lean#L59) | Boosting with one call to the weak learner per round |
| Theorem 12.2 | [`OneCall.regret`](../../LeanOCO/Chapter12/OneCall.lean#L153), [`regret_of_supports`](../../LeanOCO/Chapter12/OneCall.lean#L79) | One-call boosting with feedback chosen after observing the current prediction |
| §12.2.2 | [`fixed_sequence`](../../LeanOCO/Chapter12/SampledHedge.lean#L86), [`quadratic_regret`](../../LeanOCO/Chapter12/TwoExperts.lean#L124), [`linear_regret`](../../LeanOCO/Chapter12/TwoExperts.lean#L146) | Sampled Hedge on fixed linear losses and its regret on a fixed quadratic |
| Definition 12.3 | [`extension`](../../LeanOCO/Chapter12/Extension.lean#L84) | Ball smoothing of the penalized loss |
| Lemma 12.4 | [`extension_error_book`](../../LeanOCO/Chapter12/Extension.lean#L264), [`projection_le_extension`](../../LeanOCO/Chapter12/Extension.lean#L117) | Approximation on the decision set and comparison after projection |
| Theorem 12.5 | [`boost_book`](../../LeanOCO/Chapter12/Boost.lean#L141), [`boost_book_mean`](../../LeanOCO/Chapter12/Product.lean#L133) | Online boosting with leading coefficient 6√d, including the expected bound for independent copies |
| Remark 3 after Theorem 12.5 | [`ball_unbiased`](../../LeanOCO/Chapter12/BallOracle.lean#L90), [`sampled_boost`](../../LeanOCO/Chapter12/Sampled.lean#L34) | One subgradient query per copy and round, with the same expected regret |
| Lemma 12.6 | [`smooth_regret`](../../LeanOCO/Chapter12/Regret.lean#L99), [`smooth_regret_mean`](../../LeanOCO/Chapter12/Product.lean#L98) | Regret on smooth proxy losses and its expectation |
| Algorithm 37 | [`boost`](../../LeanOCO/Chapter12/Boost.lean#L60) | Cascade of weak learners followed by projection |

## Chapter 13

[Blackwell approachability](Chapter13.md) · [Read Chapter 13](https://www.ehazan.com/oco/OCO-v3.0.pdf#page=227)

| Book item | Lean declaration | What it covers |
| --- | --- | --- |
| Definition 13.1 | [`mixed`](../../LeanOCO/Chapter13/VectorGame.lean#L23) | Mixed play for finite vector games |
| Definition 13.2 | [`GeneralizedGame`](../../LeanOCO/Chapter13/Approach.lean#L108) | Generalized game with an arbitrary vector payoff |
| Definition 13.3 | [`Approachable`](../../LeanOCO/Chapter13/Approach.lean#L29) | Approachability by a causal strategy |
| Theorem 13.4 | [`blackwell`](../../LeanOCO/Chapter13/Approach.lean#L282) | Characterization with the payoff hypothesis explicit |
| Lemma 13.5 | [`distance_duality`](../../LeanOCO/Chapter13/Support.lean#L61) | Support-function representation of distance |
| Lemma 13.6 | [`response_iff_separable`](../../LeanOCO/Chapter13/Approach.lean#L324) | A response for each separating direction |
| Theorem 13.7 | [`approach_of_regret`](../../LeanOCO/Chapter13/Support.lean#L105) | Regret to distance for average payoff |
| Lemma 13.8 | [`polar_distance_le`](../../LeanOCO/Chapter13/Polar.lean#L122) | Distance to the polar after recentering at a feasible point |
| Theorem 13.9 | [`approach_to_oco_uniform`](../../LeanOCO/Chapter13/Polar.lean#L338) | Regret bound for all cost sequences and comparators |
| Algorithm 38 | [`oco_to_approach`](../../LeanOCO/Chapter13/Approach.lean#L75) | Causal reduction from OCO to approachability |
| Algorithm 39 | [`approach_to_oco`](../../LeanOCO/Chapter13/Polar.lean#L276) | Approachability to online optimization via supporting gradients |

## Chapter 14

[Regret minimization with an oracle](OracleRegret.md) · [Read Chapter 14](https://www.ehazan.com/oco/OCO-v3.0.pdf#page=239)

| Book item | Lean declaration | What it covers |
| --- | --- | --- |
| Theorem 14.1 | [`hazan_koren_le`](../../LeanOCO/OracleRegret/Probes.lean#L283) | Expected running time with a weighted optimization oracle at average regret at most 1/2 |
| Algorithm 40 | [`play`](../../LeanOCO/OracleRegret/FTPL.lean#L42), [`Oracle`](../../LeanOCO/OracleRegret/Comparison.lean#L26) | Follow the perturbed leader with an exact optimization oracle |
| Theorem 14.2 | [`oracle_ftpl_exact`](../../LeanOCO/OracleRegret/Exact.lean#L24), [`oracle_ftpl`](../../LeanOCO/OracleRegret/FTPL.lean#L156) | Exact Gaussian FTPL and the additive error for approximate minimization |
| Lemma 14.3 | [`gaussian_stability`](../../LeanOCO/OracleRegret/Stability.lean#L113) | One-step stability bound in terms of Gaussian width and oracle error |
| Corollary 14.4 | [`oracle_cube`](../../LeanOCO/OracleRegret/FTPL.lean#L175), [`oracle_cube_half`](../../LeanOCO/OracleRegret/FTPL.lean#L218) | Regret for experts at cube vertices with one perturbed oracle call per round |
| Theorem 14.5 | [`ball_lower`](../../LeanOCO/OracleRegret/Minimax.lean#L153), [`lipschitz_lower`](../../LeanOCO/OracleRegret/Minimax.lean#L124) | Matching lower bound for Lipschitz losses on a Euclidean ball and on a finite packing |

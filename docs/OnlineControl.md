# Introduction to Online Control

Elad Hazan and Karan Singh

[Illustrated book, version 1.2 β](https://www.ehazan.com/control/Online-Control-v1.2-beta.pdf) · [Solutions PDF](https://www.ehazan.com/control/solutions/Control-Solutions.pdf) · [All 67 exercise proofs](ControlSolutions.md)

[Chapters 1–5](OnlineControlFoundations.md) · [Chapters 6–8](#chapters-68) · [Chapters 9–15 and Appendix A](#chapters-915-and-appendix-a)

The [fixed-step regret bound](../LeanOptimization/FirstOrder/Fixed.lean) and
[matrix Azuma inequality](../LeanOptimization/Matrix/MartingaleAzuma.lean) are
also available through `import LeanOptimization`. The v1.2.0 umbrella import
`LeanOptimization.OnlineControl` still works. For a single chapter, replace
the old module prefix with `LeanControl`, for example `import LeanControl.ChapterSix`.
The four matrix concentration modules now use the prefix `LeanOptimization.Matrix`.

Import `LeanControl` and open `LeanOptimization.OnlineControl`. Lean numbers rounds from zero. In algorithms starting at round one, shift the entire trajectory by one. The first **lag** stays one. A disturbance action controller starts at the preceding disturbance, while a disturbance response controller includes the current natural observation.

## Chapters 6–8

| Result | Mathematical content | Lean proof |
| --- | --- | --- |
| 6.1 | Projected gradient descent, including the supremum over loss sequences | [`ChapterSix.ogd_worst_case`](../LeanControl/ChapterSix.lean#L27) |
| 6.3 | Transfer of regret through a single policy chosen before the disturbances | [`ChapterSix.transfer_regret`](../LeanControl/ChapterSix.lean#L47) |
| 6.6 | Stability with arbitrary coefficient radius and input gain | [`ChapterSix.dac_stability`](../LeanControl/ChapterSix.lean#L117) |
| 6.7 | One disturbance filter for all horizons, with a fixed stabilizing controller | [`ChapterSix.dac_approximation`](../LeanControl/ChapterSix.lean#L182) |
| 6.8 | Restore the feedback and bound the resulting state and action errors | [`ChapterSix.restore_feedback`](../LeanControl/ChapterSix.lean#L137) |
| 7.2 | GPC regret against the best fixed policy on its own trajectory | [`GPC.Plant.Run.regret`](../LeanControl/ChapterSeven.lean#L343), [`ShortBounds.gpc_bound`](../LeanControl/ShortBounds.lean#L41) |
| 7.3 | Convexity of the loss under a fixed policy | [`GPC.Plant.Conditions.convex_loss`](../LeanControl/ChapterSeven.lean#L255) |
| 7.4 | Lipschitz continuity and the error from changing policies | [`GPC.Plant.Run.memory_gap`](../LeanControl/ChapterSeven.lean#L304), [`ShortBounds.gpc_bound`](../LeanControl/ShortBounds.lean#L41) |
| 8.1 | Both operator norm errors for the block probe experiment | [`Identification.identify_book`](../LeanControl/IdentificationBounds.lean#L29), [`Identification.identify_azuma`](../LeanControl/ChapterEight.lean#L136), [`ShortBounds.lag_log`](../LeanControl/ShortBounds.lean#L97) |
| 8.2 | Simultaneous moment estimates including lag zero | [`Identification.moments_azuma`](../LeanControl/ChapterEight.lean#L91) |
| 8.3 | Matrix Azuma on a general filtered probability space | [`MatrixAzuma.matrix_azuma_martingale`](../LeanOptimization/Matrix/MartingaleAzuma.lean#L183) |
| 8.4 | Operator norm perturbation for every least-squares minimizer | [`Identification.least_squares_perturbation`](../LeanControl/LeastSquaresPerturbation.lean#L102) |
| 8.5 | Regret on the true plant with a fitted model and observed residuals | [`Identification.fitted_policy_book`](../LeanControl/IdentificationBounds.lean#L83), [`Identification.fitted_policy_regret`](../LeanControl/FittedDAC.lean#L200) |

## How the proofs fit together

The same comparator must work for every disturbance sequence. For linear and disturbance-action policies its trajectory is unchanged by rescaling the costs, as used in [`ChapterSix.transfer_lipschitz`](../LeanControl/ChapterSix.lean#L85). The constant step in Exercise 6.1 is proved in [`ChapterSix.tuned_ogd`](../LeanControl/ChapterSix.lean#L66).

Theorem 7.2 holds for every realization. The supremum over histories is taken in [`GPC.Plant.worst_case`](../LeanControl/ChapterSeven.lean#L358). The support and projection steps are justified in [`GPC.Plant.Conditions.exists_run`](../LeanControl/ChapterSeven.lean#L275). The two parts of Lemma 7.4 are [`GPC.Plant.Conditions.lip_loss`](../LeanControl/ChapterSeven.lean#L261) and the memory bound linked in the table. The block update in [`GPC.Plant.affine_state`](../LeanControl/ChapterSeven.lean#L209) explains the linear dependence on memory for fixed dimensions. The operation count itself is informal.

Theorem 8.1 uses a uniform draw of all probe signs with the disturbances fixed. The proof applies [`MatrixAzuma.rectangular_azuma`](../LeanOptimization/Matrix/Dilation.lean#L127) on each lag, then a union bound and Lemma 8.4. In the code, `n` denotes the number of blocks and `X` and `U` index the state and control coordinates. The simultaneous estimate uses 2304 with k+1 inside the logarithm. The printed bound uses k and follows with the universal constant 4608. A separate proof, [`Identification.identify_operator`](../LeanControl/ProbeAccuracy.lean#L113), uses a vector potential.

Lemma 8.5 uses the printed step size with gradient bound 8Lγb²h. The proof applies the fitted policy estimate with a Lipschitz upper bound between L and 2L. The parameter norm assumption for Frobenius blocks follows from [`GPC.block_bound`](../LeanControl/ChapterSeven.lean#L95). The comparison is with fixed policies on the true dynamics. The exploration schedule and doubling argument in Exercises 8.1 and 8.2 are outside the thirteen results listed here.

## Chapters 9–15 and Appendix A

Each row describes the part checked in Lean under its hypotheses. The index distinguishes exercises from numbered results.

| Result | Mathematical content | Lean proof |
| --- | --- | --- |
| 9.2 | Convert prediction error to cost with the Lipschitz factor | [`prediction_transfer`](../LeanControl/Learning.lean#L40) |
| 9.4 | Truncate the response of a stable system from a zero start | [`FiniteMemory.open_loop`](../LeanControl/FiniteMemory.lean#L183), [`FiniteMemory.coeff_budget`](../LeanControl/FiniteMemory.lean#L86) |
| 9.5 | Cayley–Hamilton applied to the observed sequence | [`Cayley.cayley_hamilton`](../LeanControl/Cayley.lean#L99), [`Cayley.annihilator`](../LeanControl/Cayley.lean#L109) |
| 9.6 | A finite predictor with padded history in the noiseless model | [`Cayley.finite_predictor`](../LeanControl/Cayley.lean#L120) |
| 9.7 | Regret on the same past inputs and observations | [`prediction_regret`](../LeanControl/Learning.lean#L75) |
| 10.2 | Observability and the dual rank test | [`KalmanRank.observable_iff`](../LeanControl/Rank.lean#L139), [`KalmanRank.controllable_iff_observable`](../LeanControl/Rank.lean#L224) |
| 10.3 | Linear optimality and the gain and covariance recursions from centered independent noises under affine feedback | [`Kalman.independent_filter`](../LeanControl/KalmanHistory.lean#L174), [`Kalman.expected_error`](../LeanControl/KalmanHistory.lean#L280), [`Kalman.Moments.gain_unique`](../LeanControl/KalmanHistory.lean#L241), [`Kalman.records_le_history`](../LeanControl/KalmanHistory.lean#L44), [`Kalman.kalman_filter`](../LeanControl/Kalman.lean#L126), [`Quadratic.kalman_covariance_min`](../LeanControl/Quadratic.lean#L124) |
| 10.4 | Combine projections onto orthogonal features row by row | [`Quadratic.orthogonal_regression_rows`](../LeanControl/Quadratic.lean#L280) |
| 10.5 | Orthogonality at an optimum and the formula under invertibility | [`Quadratic.least_squares_iff`](../LeanControl/Quadratic.lean#L299), [`Quadratic.least_squares_solution`](../LeanControl/Quadratic.lean#L341) |
| 10.6 | Truncation for the given steady-state predictor | [`FiniteMemory.kalman`](../LeanControl/FiniteMemory.lean#L197) |
| 10.7 | Gains computed in advance from noise covariances and the conditional mean under Gaussian noise | [`Gaussian.bayes_from_covariances`](../LeanControl/GaussianGain.lean#L206), [`Gaussian.gains_in_advance`](../LeanControl/GaussianGain.lean#L89), [`Gaussian.gain_exists`](../LeanControl/GaussianGain.lean#L46), [`Gaussian.innovation_regression`](../LeanControl/GaussianGain.lean#L151), [`Gaussian.error_covariance`](../LeanControl/GaussianGain.lean#L179), [`Gaussian.innovation_pair`](../LeanControl/Gaussian.lean#L270), [`Gaussian.bayes_filter`](../LeanControl/Gaussian.lean#L308) |
| 10.8 | Conditional Gaussian law and the regression formula with invertible observation covariance | [`Gaussian.conditional_gaussian`](../LeanControl/Gaussian.lean#L156), [`Gaussian.regression_of_inverse`](../LeanControl/Gaussian.lean#L45) |
| 11.1 | Decay of the eigenvalues of the Hilbert matrix | [`Spectral.hilbert_decay`](../LeanControl/Spectral.lean#L332), [`Spectral.theorem_11_1`](../LeanControl/Spectral.lean#L362) |
| 11.3 | Spectral approximation for a scalar pole in [0,1] with a uniform gain bound | [`Spectral.theorem_11_3`](../LeanControl/SpectralPrediction.lean#L259), [`Spectral.summed_approximation`](../LeanControl/SpectralPrediction.lean#L337), [`Spectral.unbounded_gain_sequence`](../LeanControl/SpectralPrediction.lean#L365) |
| 11.4 | Bound the spectral coefficients including at the endpoints | [`Spectral.coeff_energy`](../LeanControl/Eigenfilter.lean#L95), [`Spectral.eigenfilter_bound`](../LeanControl/Eigenfilter.lean#L124) |
| 11.5 | Projected descent against one feasible filter on the observed history | [`filter_regret`](../LeanControl/Learning.lean#L88), [`vector_filter_regret`](../LeanControl/VectorPrediction.lean#L22) |
| 11.6 | Second-order prediction from padded histories with orthonormal filters | [`SquareLoss.spectral_regret`](../LeanControl/SquareLoss.lean#L331), [`SquareLoss.spectral_tuned`](../LeanControl/SquareLoss.lean#L376), [`ShortBounds.spectral_bound`](../LeanControl/ShortBounds.lean#L118), [`ShortBounds.spectral_window`](../LeanControl/ShortBounds.lean#L156) |
| 12.1 | Cyclic-shift lower bound, including randomized prediction | [`Nonlinear.sign_lower_bound`](../LeanControl/Nonlinear.lean#L430), [`randomized_lower_bound`](../LeanControl/VectorPrediction.lean#L43) |
| 12.2 | Multi-output pole placement with conjugate complex pairs | [`PolePlacement.place_poles_multi`](../LeanControl/PolePlacement.lean#L271), [`ComplexPoles.place_complex_poles`](../LeanControl/ComplexPoles.lean#L52) |
| 12.5 | Observer decay, corrected logarithmic threshold and counterexample to the old threshold | [`FiniteMemory.observer_decay`](../LeanControl/FiniteMemory.lean#L272), [`ObserverChecks.burn_in`](../LeanControl/ObserverChecks.lean#L22), [`BurnIn.stable_diagonalization`](../LeanControl/BurnIn.lean#L36), [`BurnIn.counterexample`](../LeanControl/BurnIn.lean#L55), [`DiagonalDecay.observer`](../LeanControl/DiagonalDecay.lean#L32), [`DiagonalDecay.normalized_minimum`](../LeanControl/DiagonalDecay.lean#L51) |
| 12.7 | Compare with a stable observer and sum the initial transient | [`Nonlinear.observer_reduction`](../LeanControl/Nonlinear.lean#L241), [`Nonlinear.geometric_after_start`](../LeanControl/Nonlinear.lean#L208), [`Nonlinear.geometric_transient`](../LeanControl/Nonlinear.lean#L197) |
| Ex. 12.1 | Observability, repeated poles, limiting gain and transient amplification | [`ObserverChecks.observable`](../LeanControl/ObserverChecks.lean#L39), [`ObserverChecks.repeated_pole`](../LeanControl/ObserverChecks.lean#L54), [`ObserverChecks.gain_limit`](../LeanControl/ObserverChecks.lean#L61), [`ObserverChecks.first_step`](../LeanControl/ObserverChecks.lean#L75) |
| Ex. 12.2 | Deadbeat error and injected noise | [`ObserverExercises.deadbeat`](../LeanControl/ObserverExercises.lean#L25), [`ObserverExercises.noise_injection`](../LeanControl/ObserverExercises.lean#L42) |
| Ex. 12.3 | Cyclic observation and a nilpotent observer | [`ObserverExercises.cyclic_observations`](../LeanControl/ObserverExercises.lean#L60), [`ObserverExercises.cyclic_deadbeat`](../LeanControl/ObserverExercises.lean#L93) |
| Ex. 12.4 | A stable pair with an unstable midpoint | [`ObserverExercises.unstable_midpoint`](../LeanControl/ObserverExercises.lean#L132) |
| 13.1 | One-hot lift of a nonexpansive trajectory given a finite net and selector | [`Nonlinear.one_hot`](../LeanControl/Nonlinear.lean#L53), [`Nonlinear.discretization_squared`](../LeanControl/Nonlinear.lean#L115), [`PredictionBounds.grid_size`](../LeanControl/PredictionBounds.lean#L19) |
| Grid example | An unobservable fixed direction from two fixed grid points | [`GridObstruction.two_fixed_points`](../LeanControl/GridObstruction.lean#L75) |
| 13.2 | A linear model for contractions with a bounded initial state, an exact prefix and a geometric uniform tail bound | [`ContractiveModel.approximation`](../LeanControl/ContractiveModel.lean#L23), [`ContractiveTail.corrections`](../LeanControl/ContractiveTail.lean#L39), [`CyclicObserver.exact_prefix`](../LeanControl/CyclicObserver.lean#L144), [`ContractiveTail.tail_error`](../LeanControl/ContractiveTail.lean#L118) |
| Observer after 13.2 | Cancellation, exponential smoothing and the Euclidean bounds for G = √2 | [`CyclicObserver.cancellation`](../LeanControl/CyclicObserver.lean#L79), [`CyclicObserver.smoothing`](../LeanControl/CyclicObserver.lean#L90), [`CyclicGain.stable`](../LeanControl/CyclicGain.lean#L47), [`CyclicGain.input_bound`](../LeanControl/CyclicGain.lean#L40), [`CyclicGain.output_bound`](../LeanControl/CyclicGain.lean#L52) |
| 13.3 | Prediction on the observed history from the observer diagonalization, including the initial transient | [`ObserverGain.theorem_13_3`](../LeanControl/ObserverGain.lean#L38), [`PredictionTransfer.history_gain`](../LeanControl/PredictionTransfer.lean#L45), [`PredictionTransfer.prediction_transfer`](../LeanControl/PredictionTransfer.lean#L81) |
| 13.3, grid | Apply the comparison with the grid error bound | [`Nonlinear.nonlinear_prediction`](../LeanControl/Nonlinear.lean#L331), [`Nonlinear.observed_error`](../LeanControl/Nonlinear.lean#L278), [`History.disagreement`](../LeanControl/History.lean#L136), [`PredictionBounds.prediction_bound`](../LeanControl/PredictionBounds.lean#L34) |
| 13.3, contractions | The explicit gain and a bound on loss beyond regret independent of the horizon | [`CyclicGain.prediction`](../LeanControl/CyclicGain.lean#L65), [`CyclicGain.bounded_excess`](../LeanControl/CyclicGain.lean#L93) |
| Ex. 13.1 | Packing in a normed space and a nearest selector | [`Covering.packing`](../LeanControl/Covering.lean#L23), [`Covering.nearest_net`](../LeanControl/Covering.lean#L105) |
| Ex. 13.2 | Expanding dynamics and a necessary grid scale in an example | [`PredictionExercises.tracking_bound`](../LeanControl/PredictionExercises.lean#L33), [`PredictionExercises.grid_scale`](../LeanControl/PredictionExercises.lean#L81) |
| Ex. 13.3 | The logarithm linearizes squaring on the positive half-line | [`PredictionExercises.log_lift`](../LeanControl/PredictionExercises.lean#L115) |
| Ex. 13.4 | Finite stochastic transition, distribution update and deterministic decoding | [`PredictionExercises.stochastic`](../LeanControl/PredictionExercises.lean#L128), [`PredictionExercises.evolution`](../LeanControl/PredictionExercises.lean#L148), [`PredictionExercises.deterministic`](../LeanControl/PredictionExercises.lean#L154) |
| Ex. 13.5 | On a compact connected space, every sufficiently fine grid for a nonconstant contraction forces a Jordan chain at zero for every gain | [`GridObstruction.rank_obstruction`](../LeanControl/GridObstruction.lean#L24), [`GridRank.missing_successors`](../LeanControl/GridRank.lean#L72), [`GridImages.obstruction`](../LeanControl/GridImages.lean#L130) |
| 14.3 | Block diagonal readout of the observation history | [`stacked_observation`](../LeanControl/Guarantees.lean#L92) |
| 14.5 | Truncation of a dynamic controller with internal decay and stable feedback | [`FiniteMemory.approximate_gloc`](../LeanControl/FiniteMemory.lean#L636), [`FiniteMemory.gloc_tolerance`](../LeanControl/FiniteMemory.lean#L880) |
| 14.7 | Remove the effect of past inputs, with the first lag entering through CB | [`FiniteMemory.nature_output`](../LeanControl/FiniteMemory.lean#L247), [`grc_signal`](../LeanControl/Policies.lean#L117) |
| 14.8 | Truncation for a static output gain under the stated stability and norm bounds | [`FiniteMemory.decay_of_stability`](../LeanControl/FiniteMemory.lean#L717), [`FiniteMemory.approximate_drc`](../LeanControl/FiniteMemory.lean#L488), [`FiniteMemory.drc_horizon`](../LeanControl/FiniteMemory.lean#L832) |
| After 14.8 | Lift the controller memory directly to obtain a logarithmic window and a uniform coefficient budget | [`FiniteMemory.lift_stability`](../LeanControl/LiftStability.lean#L26), [`Lift.dynamic_response`](../LeanControl/DynamicResponse.lean#L35) |
| Ex. 14.2 | Augment with both current noises | [`PartialObservation.augment_noise`](../LeanControl/PartialObservation.lean#L62) |
| Ex. 14.3 | Stack outputs with time-varying sensors | [`stacked_sensors`](../LeanControl/BlockHistory.lean#L18) |
| Ex. 14.5 | Stability including the input and output gains, and a scalar counterexample | [`GRC.drc_stability`](../LeanControl/DRCCorrections.lean#L28), [`GRC.drc_unit_counterexample`](../LeanControl/DRCCorrections.lean#L73) |
| Ex. 14.6 | One delayed measurement suffices for a constant cost while static feedback incurs linear cost | [`MemoryExample.memory_loss`](../LeanControl/MemoryExample.lean#L105), [`MemoryExample.static_loss`](../LeanControl/MemoryExample.lean#L26), [`MemoryExample.static_total`](../LeanControl/MemoryExample.lean#L95) |
| 15.1 | Regret against a single fixed controller on its own trajectory | [`GRC.grc_guarantee`](../LeanControl/DRCCorrections.lean#L93), [`grc_regret`](../LeanControl/Guarantees.lean#L72), [`grc_point`](../LeanControl/Policies.lean#L128), [`ShortBounds.grc_bound`](../LeanControl/ShortBounds.lean#L66) |
| 15.2 | Convexity from the affine replay map | [`Model.convex_unary`](../LeanControl/Controllers.lean#L85) |
| 15.3 | Gradient size and per-round gap for the current and past natural observations | [`Model.Bounds.gap`](../LeanControl/Controllers.lean#L171), [`grc_bounds`](../LeanControl/Policies.lean#L152), [`GRC.grc_guarantee`](../LeanControl/DRCCorrections.lean#L93), [`ShortBounds.grc_bound`](../LeanControl/ShortBounds.lean#L66) |
| Ex. 15.1 | Time-varying impulse expansion using the time of the input | [`PartialObservation.time_response`](../LeanControl/PartialObservation.lean#L86) |
| Ex. 15.2 | Policy-independent filter errors and the separation identity under the stated moment conditions | [`Separation.common_error`](../LeanControl/Separation.lean#L51), [`Separation.separation`](../LeanControl/Separation.lean#L88) |
| A.1 | Projected online Newton bounds for square loss | [`SquareLoss.Projected.regret`](../LeanControl/SquareLoss.lean#L228), [`SquareLoss.Projected.tuned`](../LeanControl/SquareLoss.lean#L289) |
| A.2 | Unconstrained prediction for every positive regularization, including a zero comparator | [`SquareLoss.vaw_regret`](../LeanControl/SquareLoss.lean#L143), [`SquareLoss.vaw_uniform`](../LeanControl/SquareLoss.lean#L155), [`SquareLoss.small_comparator`](../LeanControl/SquareLoss.lean#L307), [`DeterminantRegret.ratio`](../LeanControl/DeterminantRegret.lean#L20), [`DeterminantRegret.unshifted`](../LeanControl/DeterminantRegret.lean#L28) |
| A.3 | Known offsets absorbed in the labels | [`SquareLoss.shifted_regret`](../LeanControl/SquareLoss.lean#L169), [`SquareLoss.shifted_uniform`](../LeanControl/SquareLoss.lean#L179), [`DeterminantRegret.shifted`](../LeanControl/DeterminantRegret.lean#L37) |

## Scope and checks

The formal statements give the hypotheses for each result. The blue headings of the illustrated PDF link to a principal declaration for each of its 59 numbered results. Where a proof uses several steps, the tables list the additional declarations. The tables include selected exercises. The [exercise index](ControlSolutions.md) covers every numbered exercise. The small-comparator example under A.2 explains the correction to an earlier draft.

Theorem 10.3 represents random vectors by their scalar projections in L². Independence and centering imply orthogonality to the affine history. The result includes the gain equations, the covariance recursion and the comparison in each direction. Summing over coordinates gives expected squared error. For Theorem 10.7 the deterministic recursion constructs gains from the system maps and the two covariance operators before seeing any data. The probabilistic theorem applies this recursion to measurable feedback, with fresh noise independent of the current state and previous history. It proves the conditional mean identity and identifies the actual error covariance at each time.

The scalar theorem in Chapter 11 assumes a gain bound. Chapter 14 first treats a static gain, then augments the state with the previous controller memory. The latter uses the maximum norm on pairs and the induced operator norm for the lifted maps. Exercises 14.1 and 14.4 refer to Lemmas 14.7 and 14.5. Exercise 15.3 uses the time-varying result linked under 15.1.

In Chapter 13 the net construction and the nearest selector are separate results. Theorem 13.3 derives all three observer bounds from a diagonalization as in Theorem 12.5 and compares to the class on the measured history. Any eigenbasis works, including a best-conditioned one. For contractions the proof constructs the linear trajectory and proves these observer bounds. The last result assumes T r^(2m) ≤ 1 and gives an explicit constant depending on the contraction and initial data. Exercise 13.5 proves the obstruction by exhibiting a vector killed by the square of the observer matrix but not by the matrix itself.

The [companion for 14.6](ControlSolutions.md#ex-14.6) derives the moment identities used here from independent standard Gaussian draws. For [15.2](ControlSolutions.md#ex-15.2) it proves separate results on Gaussian filtering, the Riccati recursion and the expected cost gap. The written solution explains how a causal policy of finite cost satisfies the hypotheses of the comparison.

Run `bash scripts/check.sh` from the repository root with the pinned toolchain. The test files check [Chapters 1–5](../tests/ControlFoundations.lean), [Gaussian detailed balance](../tests/GaussianBalance.lean), [Chapters 6–8](../tests/OnlineControl.lean) and [prediction, control and square loss](../tests/ControlNotation.lean). The audit allows only propositional extensionality, classical choice and quotient soundness.

# Introduction to Online Control

Elad Hazan and Karan Singh

[Chapters 1–5](OnlineControlFoundations.md) · [Chapters 6–8](#chapters-68) · [Chapters 9–15 and Appendix A](#chapters-915-and-appendix-a)

Import `LeanOptimization.OnlineControl` and open `LeanOptimization.OnlineControl`. Lean numbers rounds from zero. In algorithms starting at round one, shift the entire trajectory by one. The first **lag** stays one. A disturbance action controller starts at the preceding disturbance, while a disturbance response controller includes the current natural observation.

## Chapters 6–8

| Result | Mathematical content | Lean proof |
| --- | --- | --- |
| 6.1 | Projected gradient descent, including the supremum over loss sequences | [`ChapterSix.ogd_worst_case`](../LeanOptimization/OnlineControl/ChapterSix.lean#L27) |
| 6.3 | Transfer of regret through a single policy chosen before the disturbances | [`ChapterSix.transfer_regret`](../LeanOptimization/OnlineControl/ChapterSix.lean#L47) |
| 6.6 | Stability with arbitrary coefficient radius and input gain | [`ChapterSix.dac_stability`](../LeanOptimization/OnlineControl/ChapterSix.lean#L117) |
| 6.7 | One disturbance filter for all horizons, with a fixed stabilizing controller | [`ChapterSix.dac_approximation`](../LeanOptimization/OnlineControl/ChapterSix.lean#L182) |
| 6.8 | Restore the feedback and bound the resulting state and action errors | [`ChapterSix.restore_feedback`](../LeanOptimization/OnlineControl/ChapterSix.lean#L137) |
| 7.2 | GPC regret against the best fixed policy on its own trajectory | [`GPC.Plant.Run.regret`](../LeanOptimization/OnlineControl/ChapterSeven.lean#L343) |
| 7.3 | Convexity of the loss under a fixed policy | [`GPC.Plant.Conditions.convex_loss`](../LeanOptimization/OnlineControl/ChapterSeven.lean#L255) |
| 7.4 | Lipschitz continuity and the error from changing policies | [`GPC.Plant.Run.memory_gap`](../LeanOptimization/OnlineControl/ChapterSeven.lean#L304) |
| 8.1 | Both operator norm errors for the block probe experiment | [`Identification.identify_azuma`](../LeanOptimization/OnlineControl/ChapterEight.lean#L136) |
| 8.2 | Simultaneous moment estimates including lag zero | [`Identification.moments_azuma`](../LeanOptimization/OnlineControl/ChapterEight.lean#L91) |
| 8.3 | Matrix Azuma on a general filtered probability space | [`MatrixAzuma.matrix_azuma_martingale`](../LeanOptimization/OnlineControl/MartingaleAzuma.lean#L183) |
| 8.4 | Operator norm perturbation for every least-squares minimizer | [`Identification.least_squares_perturbation`](../LeanOptimization/OnlineControl/LeastSquaresPerturbation.lean#L102) |
| 8.5 | Regret on the true plant with a fitted model and observed residuals | [`Identification.fitted_policy_regret`](../LeanOptimization/OnlineControl/FittedDAC.lean#L200) |

## How the proofs fit together

The same comparator must work for every disturbance sequence. For linear and disturbance-action policies its trajectory is unchanged by rescaling the costs, as used in [`ChapterSix.transfer_lipschitz`](../LeanOptimization/OnlineControl/ChapterSix.lean#L85). The constant step in Exercise 6.1 is proved in [`ChapterSix.tuned_ogd`](../LeanOptimization/OnlineControl/ChapterSix.lean#L66).

Theorem 7.2 holds for every realization. The supremum over histories is taken in [`GPC.Plant.worst_case`](../LeanOptimization/OnlineControl/ChapterSeven.lean#L358). The support and projection steps are justified in [`GPC.Plant.Conditions.exists_run`](../LeanOptimization/OnlineControl/ChapterSeven.lean#L275). The two parts of Lemma 7.4 are [`GPC.Plant.Conditions.lip_loss`](../LeanOptimization/OnlineControl/ChapterSeven.lean#L261) and the memory bound linked in the table. The block update in [`GPC.Plant.affine_state`](../LeanOptimization/OnlineControl/ChapterSeven.lean#L209) explains the linear dependence on memory for fixed dimensions. The operation count itself is informal.

Theorem 8.1 uses a uniform draw of all probe signs with the disturbances fixed. The proof applies [`MatrixAzuma.rectangular_azuma`](../LeanOptimization/OnlineControl/Dilation.lean#L127) on each lag, then a union bound and Lemma 8.4. In the code, `n` denotes the number of blocks and `X` and `U` index the state and control coordinates. The constant 2304 suffices for the sample size in the text. A separate proof, [`Identification.identify_operator`](../LeanOptimization/OnlineControl/ProbeAccuracy.lean#L113), uses a vector potential.

Lemma 8.5 gives an explicit bound for any run of the stated projected algorithm. The parameter norm assumption for Frobenius blocks follows from [`GPC.block_bound`](../LeanOptimization/OnlineControl/ChapterSeven.lean#L95). The comparison is with fixed policies on the true dynamics. The exploration schedule and doubling argument in Exercises 8.1 and 8.2 are outside the thirteen results listed here.

## Chapters 9–15 and Appendix A

Each row describes the part checked in Lean under its hypotheses. The index distinguishes exercises from numbered results.

| Result | Mathematical content | Lean proof |
| --- | --- | --- |
| 9.2 | Convert prediction error to cost with the Lipschitz factor | [`prediction_transfer`](../LeanOptimization/OnlineControl/Learning.lean#L40) |
| 9.4 | Truncate the response of a stable system from a zero start | [`FiniteMemory.open_loop`](../LeanOptimization/OnlineControl/FiniteMemory.lean#L183), [`FiniteMemory.coeff_budget`](../LeanOptimization/OnlineControl/FiniteMemory.lean#L86) |
| 9.5 | Cayley–Hamilton applied to the observed sequence | [`Cayley.cayley_hamilton`](../LeanOptimization/OnlineControl/Cayley.lean#L99), [`Cayley.annihilator`](../LeanOptimization/OnlineControl/Cayley.lean#L109) |
| 9.6 | A finite predictor with padded history in the noiseless model | [`Cayley.finite_predictor`](../LeanOptimization/OnlineControl/Cayley.lean#L120) |
| 9.7 | Regret on the same past inputs and observations | [`prediction_regret`](../LeanOptimization/OnlineControl/Learning.lean#L75) |
| 10.2 | Observability and the dual rank test | [`KalmanRank.observable_iff`](../LeanOptimization/OnlineControl/Rank.lean#L139), [`KalmanRank.controllable_iff_observable`](../LeanOptimization/OnlineControl/Rank.lean#L224) |
| 10.3 | Recursive least squares with orthogonal innovations and nonsingular innovation covariance | [`Kalman.kalman_filter`](../LeanOptimization/OnlineControl/Kalman.lean#L126), [`Quadratic.kalman_covariance_min`](../LeanOptimization/OnlineControl/Quadratic.lean#L114) |
| 10.4 | Combine projections onto orthogonal features row by row | [`Quadratic.orthogonal_regression_rows`](../LeanOptimization/OnlineControl/Quadratic.lean#L270) |
| 10.5 | Orthogonality at an optimum and the formula under invertibility | [`Quadratic.least_squares_iff`](../LeanOptimization/OnlineControl/Quadratic.lean#L289), [`Quadratic.least_squares_solution`](../LeanOptimization/OnlineControl/Quadratic.lean#L331) |
| 10.6 | Truncation for the given steady-state predictor | [`FiniteMemory.kalman`](../LeanOptimization/OnlineControl/FiniteMemory.lean#L197) |
| 10.7 | Bayesian update for fresh Gaussian noise and gains satisfying the covariance equations | [`Gaussian.innovation_pair`](../LeanOptimization/OnlineControl/Gaussian.lean#L270), [`Gaussian.bayes_filter`](../LeanOptimization/OnlineControl/Gaussian.lean#L308) |
| 10.8 | Conditional Gaussian law and the regression formula with invertible observation covariance | [`Gaussian.conditional_gaussian`](../LeanOptimization/OnlineControl/Gaussian.lean#L156), [`Gaussian.regression_of_inverse`](../LeanOptimization/OnlineControl/Gaussian.lean#L45) |
| 11.1 | Decay of the eigenvalues of the Hilbert matrix | [`Spectral.hilbert_decay`](../LeanOptimization/OnlineControl/Spectral.lean#L332), [`Spectral.theorem_11_1`](../LeanOptimization/OnlineControl/Spectral.lean#L362) |
| 11.3 | Spectral approximation for a scalar pole in [0,1] with a uniform gain bound | [`Spectral.theorem_11_3`](../LeanOptimization/OnlineControl/SpectralPrediction.lean#L259), [`Spectral.summed_approximation`](../LeanOptimization/OnlineControl/SpectralPrediction.lean#L337), [`Spectral.unbounded_gain_sequence`](../LeanOptimization/OnlineControl/SpectralPrediction.lean#L365) |
| 11.4 | Bound the spectral coefficients including at the endpoints | [`Spectral.coeff_energy`](../LeanOptimization/OnlineControl/Eigenfilter.lean#L95), [`Spectral.eigenfilter_bound`](../LeanOptimization/OnlineControl/Eigenfilter.lean#L124) |
| 11.5 | Projected descent against one feasible filter on the observed history | [`filter_regret`](../LeanOptimization/OnlineControl/Learning.lean#L88), [`vector_filter_regret`](../LeanOptimization/OnlineControl/VectorPrediction.lean#L22) |
| 11.6 | Second-order prediction from padded histories with orthonormal filters | [`SquareLoss.spectral_regret`](../LeanOptimization/OnlineControl/SquareLoss.lean#L332), [`SquareLoss.spectral_tuned`](../LeanOptimization/OnlineControl/SquareLoss.lean#L377) |
| 12.1 | Cyclic-shift lower bound, including randomized prediction | [`Nonlinear.sign_lower_bound`](../LeanOptimization/OnlineControl/Nonlinear.lean#L430), [`randomized_lower_bound`](../LeanOptimization/OnlineControl/VectorPrediction.lean#L43) |
| 12.2 | Multi-output pole placement with conjugate complex pairs | [`PolePlacement.place_poles_multi`](../LeanOptimization/OnlineControl/PolePlacement.lean#L271), [`ComplexPoles.place_complex_poles`](../LeanOptimization/OnlineControl/ComplexPoles.lean#L52) |
| 12.5 | Observer decay, corrected logarithmic threshold and counterexample to the old threshold | [`FiniteMemory.observer_decay`](../LeanOptimization/OnlineControl/FiniteMemory.lean#L272), [`ObserverChecks.burn_in`](../LeanOptimization/OnlineControl/ObserverChecks.lean#L22), [`BurnIn.stable_diagonalization`](../LeanOptimization/OnlineControl/BurnIn.lean#L36), [`BurnIn.counterexample`](../LeanOptimization/OnlineControl/BurnIn.lean#L55), [`DiagonalDecay.observer`](../LeanOptimization/OnlineControl/DiagonalDecay.lean#L32), [`DiagonalDecay.normalized_minimum`](../LeanOptimization/OnlineControl/DiagonalDecay.lean#L51) |
| 12.7 | Compare with a stable observer and sum the initial transient | [`Nonlinear.observer_reduction`](../LeanOptimization/OnlineControl/Nonlinear.lean#L241), [`Nonlinear.geometric_after_start`](../LeanOptimization/OnlineControl/Nonlinear.lean#L208), [`Nonlinear.geometric_transient`](../LeanOptimization/OnlineControl/Nonlinear.lean#L197) |
| Ex. 12.1 | Observability, repeated poles, limiting gain and transient amplification | [`ObserverChecks.observable`](../LeanOptimization/OnlineControl/ObserverChecks.lean#L39), [`ObserverChecks.repeated_pole`](../LeanOptimization/OnlineControl/ObserverChecks.lean#L54), [`ObserverChecks.gain_limit`](../LeanOptimization/OnlineControl/ObserverChecks.lean#L61), [`ObserverChecks.first_step`](../LeanOptimization/OnlineControl/ObserverChecks.lean#L75) |
| Ex. 12.2 | Deadbeat error and injected noise | [`ObserverExercises.deadbeat`](../LeanOptimization/OnlineControl/ObserverExercises.lean#L25), [`ObserverExercises.noise_injection`](../LeanOptimization/OnlineControl/ObserverExercises.lean#L42) |
| Ex. 12.3 | Cyclic observation and a nilpotent observer | [`ObserverExercises.cyclic_observations`](../LeanOptimization/OnlineControl/ObserverExercises.lean#L60), [`ObserverExercises.cyclic_deadbeat`](../LeanOptimization/OnlineControl/ObserverExercises.lean#L93) |
| Ex. 12.4 | A stable pair with an unstable midpoint | [`ObserverExercises.unstable_midpoint`](../LeanOptimization/OnlineControl/ObserverExercises.lean#L132) |
| 13.1 | One-hot lift of a nonexpansive trajectory given a finite net and selector | [`Nonlinear.one_hot`](../LeanOptimization/OnlineControl/Nonlinear.lean#L53), [`Nonlinear.discretization_squared`](../LeanOptimization/OnlineControl/Nonlinear.lean#L115), [`PredictionBounds.grid_size`](../LeanOptimization/OnlineControl/PredictionBounds.lean#L19) |
| 13.3 | Charge the sensitivity to the actual observations in the regret comparison | [`Nonlinear.nonlinear_prediction`](../LeanOptimization/OnlineControl/Nonlinear.lean#L331), [`Nonlinear.observed_error`](../LeanOptimization/OnlineControl/Nonlinear.lean#L278), [`History.disagreement`](../LeanOptimization/OnlineControl/History.lean#L136), [`PredictionBounds.prediction_bound`](../LeanOptimization/OnlineControl/PredictionBounds.lean#L34) |
| Ex. 13.1 | Packing in a normed space and a nearest selector | [`Covering.packing`](../LeanOptimization/OnlineControl/Covering.lean#L23), [`Covering.nearest_net`](../LeanOptimization/OnlineControl/Covering.lean#L105) |
| Ex. 13.2 | Expanding dynamics and a necessary grid scale in an example | [`PredictionExercises.tracking_bound`](../LeanOptimization/OnlineControl/PredictionExercises.lean#L33), [`PredictionExercises.grid_scale`](../LeanOptimization/OnlineControl/PredictionExercises.lean#L81) |
| Ex. 13.3 | The logarithm linearizes squaring on the positive half-line | [`PredictionExercises.log_lift`](../LeanOptimization/OnlineControl/PredictionExercises.lean#L115) |
| Ex. 13.4 | Finite stochastic transition, distribution update and deterministic decoding | [`PredictionExercises.stochastic`](../LeanOptimization/OnlineControl/PredictionExercises.lean#L128), [`PredictionExercises.evolution`](../LeanOptimization/OnlineControl/PredictionExercises.lean#L148), [`PredictionExercises.deterministic`](../LeanOptimization/OnlineControl/PredictionExercises.lean#L154) |
| 14.3 | Block diagonal readout of the observation history | [`stacked_observation`](../LeanOptimization/OnlineControl/Guarantees.lean#L92) |
| 14.5 | Truncation of a dynamic controller with internal decay and stable feedback | [`FiniteMemory.approximate_gloc`](../LeanOptimization/OnlineControl/FiniteMemory.lean#L636), [`FiniteMemory.gloc_tolerance`](../LeanOptimization/OnlineControl/FiniteMemory.lean#L880) |
| 14.7 | Remove the effect of past inputs, with the first lag entering through CB | [`FiniteMemory.nature_output`](../LeanOptimization/OnlineControl/FiniteMemory.lean#L247), [`grc_signal`](../LeanOptimization/OnlineControl/Policies.lean#L117) |
| 14.8 | Truncation for a static output gain under the stated stability and norm bounds | [`FiniteMemory.decay_of_stability`](../LeanOptimization/OnlineControl/FiniteMemory.lean#L717), [`FiniteMemory.approximate_drc`](../LeanOptimization/OnlineControl/FiniteMemory.lean#L488), [`FiniteMemory.drc_horizon`](../LeanOptimization/OnlineControl/FiniteMemory.lean#L832) |
| After 14.8 | Lift the controller memory directly to obtain a logarithmic window and a uniform coefficient budget | [`FiniteMemory.lift_stability`](../LeanOptimization/OnlineControl/LiftStability.lean#L26), [`Lift.dynamic_response`](../LeanOptimization/OnlineControl/DynamicResponse.lean#L35) |
| Ex. 14.2 | Augment with both current noises | [`PartialObservation.augment_noise`](../LeanOptimization/OnlineControl/PartialObservation.lean#L62) |
| Ex. 14.3 | Stack outputs with time-varying sensors | [`stacked_sensors`](../LeanOptimization/OnlineControl/BlockHistory.lean#L18) |
| Ex. 14.5 | Stability including the input and output gains, and a scalar counterexample | [`GRC.drc_stability`](../LeanOptimization/OnlineControl/DRCCorrections.lean#L28), [`GRC.drc_unit_counterexample`](../LeanOptimization/OnlineControl/DRCCorrections.lean#L73) |
| Ex. 14.6 | One delayed measurement suffices for a constant cost while static feedback incurs linear cost | [`MemoryExample.memory_loss`](../LeanOptimization/OnlineControl/MemoryExample.lean#L105), [`MemoryExample.static_loss`](../LeanOptimization/OnlineControl/MemoryExample.lean#L26), [`MemoryExample.static_total`](../LeanOptimization/OnlineControl/MemoryExample.lean#L95) |
| 15.1 | Regret against a single fixed controller on its own trajectory | [`GRC.grc_guarantee`](../LeanOptimization/OnlineControl/DRCCorrections.lean#L93), [`grc_regret`](../LeanOptimization/OnlineControl/Guarantees.lean#L72), [`grc_point`](../LeanOptimization/OnlineControl/Policies.lean#L128) |
| 15.2 | Convexity from the affine replay map | [`Model.convex_unary`](../LeanOptimization/OnlineControl/Controllers.lean#L85) |
| 15.3 | Gradient size and per-round gap for the current and past natural observations | [`Model.Bounds.gap`](../LeanOptimization/OnlineControl/Controllers.lean#L171), [`grc_bounds`](../LeanOptimization/OnlineControl/Policies.lean#L152), [`GRC.grc_guarantee`](../LeanOptimization/OnlineControl/DRCCorrections.lean#L93) |
| Ex. 15.1 | Time-varying impulse expansion using the time of the input | [`PartialObservation.time_response`](../LeanOptimization/OnlineControl/PartialObservation.lean#L86) |
| Ex. 15.2 | Policy-independent filter errors and the separation identity under the stated moment conditions | [`Separation.common_error`](../LeanOptimization/OnlineControl/Separation.lean#L51), [`Separation.separation`](../LeanOptimization/OnlineControl/Separation.lean#L88) |
| A.1 | Projected online Newton bounds for square loss | [`SquareLoss.Projected.regret`](../LeanOptimization/OnlineControl/SquareLoss.lean#L229), [`SquareLoss.Projected.tuned`](../LeanOptimization/OnlineControl/SquareLoss.lean#L290) |
| A.2 | Unconstrained prediction for every positive regularization, including a zero comparator | [`SquareLoss.vaw_regret`](../LeanOptimization/OnlineControl/SquareLoss.lean#L144), [`SquareLoss.vaw_uniform`](../LeanOptimization/OnlineControl/SquareLoss.lean#L156), [`SquareLoss.small_comparator`](../LeanOptimization/OnlineControl/SquareLoss.lean#L308), [`DeterminantRegret.ratio`](../LeanOptimization/OnlineControl/DeterminantRegret.lean#L20), [`DeterminantRegret.unshifted`](../LeanOptimization/OnlineControl/DeterminantRegret.lean#L28) |
| A.3 | Known offsets absorbed in the labels | [`SquareLoss.shifted_regret`](../LeanOptimization/OnlineControl/SquareLoss.lean#L170), [`SquareLoss.shifted_uniform`](../LeanOptimization/OnlineControl/SquareLoss.lean#L180), [`DeterminantRegret.shifted`](../LeanOptimization/OnlineControl/DeterminantRegret.lean#L37) |

## Scope and checks

The formal statements give the hypotheses for each result. In particular, Chapter 10 works with the given probability model, orthogonality and covariance conditions. The scalar theorem in Chapter 11 assumes a gain bound. Chapter 13 constructs a finite net separately and assumes the specified bounds on the observer. Chapter 14 first treats a static gain, then augments the state with the previous controller memory. The latter uses the maximum norm on pairs and the induced operator norm for the lifted maps. Exercises 14.1 and 14.4 refer to Lemmas 14.7 and 14.5. Exercise 15.3 uses the time-varying result linked under 15.1.

For Exercise 14.6 the random variables enter through their second moments. For Exercise 15.2 the excess-cost identity assumes the Riccati relations and orthogonality of the noise and estimation errors to the appropriate quantities. The Gaussian probability model, the identification of its conditional moments with these abstract inputs, and operation counts are outside these checks. The exercise links identify the mathematical steps proved in Lean.

Run `bash scripts/check.sh` from the repository root with the pinned toolchain. The test files check [Chapters 1–5](../tests/ControlFoundations.lean), [Gaussian detailed balance](../tests/GaussianBalance.lean), [Chapters 6–8](../tests/OnlineControl.lean) and [prediction, control and square loss](../tests/ControlNotation.lean). The audit allows only propositional extensionality, classical choice and quotient soundness.

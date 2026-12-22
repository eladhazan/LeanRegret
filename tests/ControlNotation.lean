import LeanOptimization.OnlineControl
import Lean.Util.CollectAxioms

open Lean LeanOptimization.OnlineControl

/- Exercise 3.1 uses the stationary row from Theorem 3.2.
   The remaining declarations follow the prediction, control and appendix index. -/
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let checked := [
    ``Bellman.Markov.convergence,
    ``prediction_transfer,
    ``FiniteMemory.open_loop,
    ``FiniteMemory.coeff_budget,
    ``Cayley.cayley_hamilton,
    ``Cayley.annihilator,
    ``Cayley.finite_predictor,
    ``prediction_regret,
    ``KalmanRank.observable_iff,
    ``KalmanRank.controllable_iff_observable,
    ``Kalman.kalman_filter,
    ``Quadratic.kalman_covariance_min,
    ``Quadratic.orthogonal_regression_rows,
    ``Quadratic.least_squares_iff,
    ``Quadratic.least_squares_solution,
    ``FiniteMemory.kalman,
    ``Gaussian.innovation_pair,
    ``Gaussian.bayes_filter,
    ``Gaussian.conditional_gaussian,
    ``Gaussian.regression_of_inverse,
    ``Spectral.hilbert_decay,
    ``Spectral.theorem_11_1,
    ``Spectral.theorem_11_3,
    ``Spectral.summed_approximation,
    ``Spectral.unbounded_gain_sequence,
    ``Spectral.coeff_energy,
    ``Spectral.eigenfilter_bound,
    ``filter_regret,
    ``vector_filter_regret,
    ``SquareLoss.spectral_regret,
    ``SquareLoss.spectral_tuned,
    ``Nonlinear.sign_lower_bound,
    ``randomized_lower_bound,
    ``PolePlacement.place_poles_multi,
    ``ComplexPoles.place_complex_poles,
    ``FiniteMemory.observer_decay,
    ``ObserverChecks.burn_in,
    ``BurnIn.stable_diagonalization,
    ``BurnIn.counterexample,
    ``Nonlinear.observer_reduction,
    ``Nonlinear.geometric_after_start,
    ``Nonlinear.geometric_transient,
    ``ObserverChecks.observable,
    ``ObserverChecks.repeated_pole,
    ``ObserverChecks.gain_limit,
    ``ObserverChecks.first_step,
    ``Nonlinear.one_hot,
    ``Nonlinear.discretization_squared,
    ``Nonlinear.nonlinear_prediction,
    ``Nonlinear.observed_error,
    ``History.disagreement,
    ``stacked_observation,
    ``FiniteMemory.approximate_gloc,
    ``FiniteMemory.gloc_tolerance,
    ``FiniteMemory.nature_output,
    ``grc_signal,
    ``FiniteMemory.decay_of_stability,
    ``FiniteMemory.approximate_drc,
    ``FiniteMemory.drc_horizon,
    ``GRC.drc_stability,
    ``GRC.drc_unit_counterexample,
    ``GRC.grc_guarantee,
    ``grc_regret,
    ``grc_point,
    ``Model.convex_unary,
    ``Model.Bounds.gap,
    ``grc_bounds,
    ``SquareLoss.Projected.regret,
    ``SquareLoss.Projected.tuned,
    ``SquareLoss.vaw_regret,
    ``SquareLoss.vaw_uniform,
    ``SquareLoss.small_comparator,
    ``SquareLoss.shifted_regret,
    ``SquareLoss.shifted_uniform]
  for name in checked do
    unless (env.find? name).any (·.isTheorem) do
      throwError "Missing theorem {name}"
    let extra := (← collectAxioms name).filter fun a => !allowed.contains a
    unless extra.isEmpty do throwError "{name} depends on additional axioms {extra}"
  logInfo m!"Checked {checked.length} declarations for Exercise 3.1 and Chapters 9–15 with Appendix A."

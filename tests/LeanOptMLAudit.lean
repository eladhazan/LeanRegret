import LeanOptML
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, info) in env.constants do
    if (`LeanOptML).isPrefixOf name && info.isTheorem && !name.isInternal then
      let axioms ← collectAxioms name
      let extra := axioms.filter fun a => !allowed.contains a
      unless extra.isEmpty do
        throwError "{name} depends on unexpected axioms {extra}"
      count := count + 1
  if count < 250 then throwError "Incomplete LeanOptML API"
  let shared : List Name := [
    ``LeanOCO.Chapter03.measure_expected_regret_lower_bound,
    ``LeanOCO.Chapter01.deterministic_lower_bound, ``LeanOCO.Chapter01.expert_guarantees,
    ``LeanOCO.Chapter01.weighted_majority, ``LeanOCO.Chapter01.rwm, ``LeanOCO.Chapter01.hedge]
  for name in shared do
    let axioms ← collectAxioms name
    let extra := axioms.filter fun a => !allowed.contains a
    unless extra.isEmpty do
      throwError "{name} depends on unexpected axioms {extra}"
  logInfo m!"Audited {shared.length} shared LeanOCO theorems."
  logInfo m!"Audited {count} public LeanOptML theorems."

#print axioms LeanOptML.Chapter02.polyak_rates

#print axioms LeanOptML.strong_lower_of_subgradient
#print axioms LeanOptML.Chapter02.sequence_rates

#print axioms LeanOptML.Chapter01.maxCut_reduction

#print axioms LeanOptML.Chapter03.sgd_stationarity
#print axioms LeanOptML.Chapter04.random_iterate
#print axioms LeanOptML.Chapter05.agile_regret
#print axioms LeanOptML.Chapter06.full_adagrad
#print axioms LeanOptML.Chapter06.diagonal_adagrad

#print axioms LeanOptML.Chapter02.polyak_book_rates
#print axioms LeanOptML.Chapter03.Backprop.backpropagation
#print axioms LeanOptML.Chapter03.Backprop.empirical_gradient
#print axioms LeanOptML.Chapter04.strongly_convex
#print axioms LeanOCO.Chapter03.measure_expected_regret_lower_bound
#print axioms LeanOCO.Chapter01.deterministic_lower_bound
#print axioms LeanOCO.Chapter01.expert_guarantees
#print axioms LeanOCO.Chapter01.weighted_majority
#print axioms LeanOCO.Chapter01.rwm
#print axioms LeanOCO.Chapter01.hedge

#print axioms LeanOptML.Chapter01.additive_hardness_transfer
#print axioms LeanOptML.Chapter01.uncut_regular
#print axioms LeanOptML.Chapter01.additive_maxCut
#print axioms LeanOptML.Chapter07.gd_linear
#print axioms LeanOptML.Chapter07.azuma
#print axioms LeanOptML.Chapter07.epoch_contraction
#print axioms LeanOptML.Chapter07.epochGD_rate
#print axioms LeanOptML.Chapter08.acceleration
#print axioms LeanOptML.Chapter09.conditionalGradient_rate_on
#print axioms LeanOptML.Chapter09.completion_nonattainment

#print axioms LeanOptML.Chapter10.least_squares_newton
#print axioms LeanOptML.Chapter10.hessian_comparison_of_diagonal
#print axioms LeanOptML.Chapter10.NewtonModel.local_distance
#print axioms LeanOptML.Chapter10.good_of_error
#print axioms LeanOptML.Chapter10.good_of_sandwich
#print axioms LeanOptML.Chapter10.robustNewton_bound
#print axioms LeanOptML.Chapter10.robustNewton_ceiling
#print axioms LeanOptML.Chapter10.preconditioned_hessian_rate
#print axioms LeanOptML.Chapter10.scaled_inverse_series
#print axioms LeanOptML.Chapter10.singleEstimator_mean
#print axioms LeanOptML.Chapter10.singleEstimator_integrable
#print axioms LeanOptML.Chapter10.recursiveEstimator_mean
#print axioms LeanOptML.Chapter10.batch_variance
#print axioms LeanOptML.Chapter10.randomNewton_rate
#print axioms LeanOptML.Chapter10.sampled_newton_rate
#print axioms LeanOptML.Chapter11.fourier_expansion
#print axioms LeanOptML.Chapter11.terms_card
#print axioms LeanOptML.Chapter11.restricted_minimizer
#print axioms LeanOptML.Chapter11.parity_obstruction
#print axioms LeanOptML.Chapter11.penalized_convex
#print axioms LeanOptML.Chapter11.sparse_recovery
#print axioms LeanOptML.Chapter11.stable_of_sparse
#print axioms LeanOptML.Chapter11.noisy_walsh_recovery
#print axioms LeanOptML.Chapter11.coherence_probability
#print axioms LeanOptML.Chapter11.harmonica_exists
#print axioms LeanOptML.Chapter11.harmonica_probability

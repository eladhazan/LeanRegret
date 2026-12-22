import LeanOptimization
import LeanControl
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Run after building the library. Check the public interface and ensure
the main bounds still use the shared proofs. -/

open Lean LeanOptimization

private partial def reliesOn (env : Environment) (root target : Name) : Bool := Id.run do
  let mut seen : NameSet := {}
  let mut todo := [root]
  while !todo.isEmpty do
    let name :: rest := todo | return false
    todo := rest
    if name == target then return true
    if seen.contains name then continue
    seen := seen.insert name
    if let some info := env.find? name then
      for dep in info.getUsedConstantsAsSet do
        if (`LeanOptimization).isPrefixOf (privateToUserName dep) then todo := dep :: todo
  return false

run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for (name, info) in env.constants do
    if (`LeanOptimization).isPrefixOf name && !name.isInternal then
      let extra := (← collectAxioms name).filter fun a => !allowed.contains a
      unless extra.isEmpty do throwError "{name} depends on unexpected axioms {extra}"
      if info.isTheorem then checked := checked + 1
  let bounds := [``IsProjectedRun.fixed_regret, ``IsProjectedRun.convex_regret, ``IsProjectedRun.strong_observed,
    ``IsProjectedRun.strong_regret, ``IsProjectedRun.linearAverage_bound,
    ``linearAverage_expected_bound, ``uniformAverage_expected_bound]
  for name in bounds do
    unless reliesOn env name ``IsProjectedRun.weighted do
      throwError "{name} no longer uses the common weighted inequality"
  let shared := [
    (``OnlineControl.Identification.residual_bound,
      ``OnlineControl.Identification.residual_bound_of_initial_bound),
    (``OnlineControl.Identification.fitted_regret,
      ``OnlineControl.Identification.fitted_regret_of_initial_bound),
    (``OnlineControl.Identification.fitted_regret_of_initial_bound,
      ``OnlineControl.Identification.residual_bound_of_initial_bound),
    (``OnlineControl.Identification.identify_azuma,
      ``OnlineControl.Identification.momentRadius_tolerance),
    (``OnlineControl.Identification.identify_azuma,
      ``OnlineControl.Identification.norm_le_of_gain),
    (``OnlineControl.Identification.norm_le_of_gain,
      ``OnlineControl.Identification.OperatorBound.norm_le),
    (``IsProjectedRun.stronglyMeasurable, ``IsProjectedRun.stronglyMeasurable_of_step),
    (``IsProjectedRun.stronglyMeasurable_of_step, ``IsProjection.nonexpansive),
    (``uniformAverage_conditional_bound, ``integral_inner_sub_condExp_eq_zero),
    (``uniformAverage_conditional_bound, ``uniformAverage_expected_bound),
    (``IsProjectedRun.weighted, ``potential_bound),
    (``Adaptive.IsMetricRun.regret_le_drift, ``Adaptive.IsWeightedProjection.potential),
    (``Adaptive.IsWeightedProjection.potential, ``potential_bound),
    (``OnlineNewton.Run.potential, ``potential_bound),
    (``OnlineControl.SquareLoss.vaw_potential, ``potential_bound),
    (``OnlineControl.SquareLoss.Projected.potential, ``potential_bound),
    (``OnlineControl.projected_control_regret, ``IsProjectedRun.fixed_regret),
    (``UnknownScales.unknown_scales_energy, ``UnknownScales.find_bound),
    (``UnknownScales.unknown_scales_energy, ``UnknownScales.energy_regret),
    (``UnknownScales.unknown_scales, ``UnknownScales.regret),
    (``Adaptive.trace_budget, ``Adaptive.trace_solve_gap),
    (``Adaptive.optimal_trace_budget, ``Adaptive.trace_budget),
    (``Adaptive.PSD.optimal_trace_budget, ``Adaptive.trace_budget),
    (``Adaptive.exists_psd_inverse, ``Adaptive.PSD.exists_pinv),
    (``Adaptive.PSD.trace_optimum, ``Adaptive.trace_optimum),
    (``Adaptive.PSD.trace_optimum, ``Adaptive.PSD.pinv_spec),
    (``Adaptive.PSD.trace_increment, ``Adaptive.trace_increment),
    (``MatrixTheory.nuclear_trace, ``MatrixTheory.gram_root_traces),
    (``Nuclear.topK, ``Nuclear.truncatedSVD),
    (``Nuclear.leadingPair, ``Nuclear.rectangular_oracle),
    (``MirrorRun.regret_forward, ``mirror_step),
    (``MirrorRun.regret_reverse, ``mirror_step),
    (``LeaderRun.regret, ``LeaderRun.be_the_leader),
    (``LeaderRun.regret, ``movement_bound),
    (``Adaptive.OracleModel.full, ``Adaptive.IsFullRun.regret_le),
    (``Adaptive.OracleModel.diagonal, ``Adaptive.IsDiagRun.regret_le),
    (``Adaptive.OracleModel.full, ``Adaptive.IsMetricRun.regret_le_drift),
    (``Adaptive.OracleModel.diagonal, ``Adaptive.IsMetricRun.regret_le_drift),
    (``Adaptive.OracleModel.full, ``Oracle.expected),
    (``Adaptive.OracleModel.diagonal, ``Oracle.expected),
    (``Oracle.expected, ``centerMass_gap),
    (``OnlineToBatch.random_iterate, ``OnlineToBatch.expected_random_iterate),
    (``OnlineToBatch.expected_average, ``OnlineToBatch.expected_random_iterate),
    (``OnlineToBatch.tail, ``centerMass_gap),
    (``OnlineToBatch.bounded_confidence, ``OnlineToBatch.tail),
    (``OnlineToBatch.bounded_confidence, ``OnlineToBatch.BoundedNoise.weighted_mgf),
    (``OnlineNewton.Run.regret_logdet, ``Adaptive.IsWeightedProjection.step),
    (``OnlineNewton.Run.regret_logdet, ``OnlineNewton.leverage_with_square),
    (``OnlineNewton.Run.regret_exp, ``OnlineNewton.Run.regret_logdet),
    (``Newton.LocalModel.rate, ``Newton.LocalModel.progress),
    (``Preconditioned.product_rate, ``Preconditioned.Step.contraction),
    (``FrankWolfe.Run.inexact_rate, ``FrankWolfe.Run.progress),
    (``FrankWolfe.Run.inexact_rate, ``FrankWolfe.rate_of_coefficient),
    (``FrankWolfe.Run.certificate, ``FrankWolfe.unit_certificate),
    (``Acceleration.IsRestarted.cost_bound, ``Acceleration.coupled_step),
    (``Acceleration.expected, ``Acceleration.coupled_step),
    (``Acceleration.IsFastRun.exact_bound, ``Acceleration.IsFastRun.defect),
    (``VarianceReduction.epoch_pathwise, ``IsProjectedRun.pythagorean),
    (``VarianceReduction.Model.geometric, ``VarianceReduction.IsMean.variance_identity),
    (``VarianceReduction.Model.geometric, ``VarianceReduction.Model.contraction),
    (``Sampling.ControlRun.budget, ``Acceleration.IsFastRun.inexact),
    (``Sampling.ControlRun.budget, ``VarianceReduction.IsMean.variance_identity),
    (``Sampling.ControlRun.budget, ``Sampling.resample),
    (``Sampling.ControlRun.budget, ``Sampling.ControlRun.predictable),
    (``FrankWolfe.Run.delayed_rate, ``FrankWolfe.Run.inexact_rate),
    (``FrankWolfe.Run.delayed_rate, ``FrankWolfe.Run.delay_distance),
    (``OnlineControl.ChapterSix.dac_approximation, ``OnlineControl.Baseline.common_baseline),
    (``OnlineControl.GPC.Plant.Run.regret, ``OnlineControl.projected_control_regret),
    (``OnlineControl.Identification.identify_azuma, ``OnlineControl.Identification.moments_azuma),
    (``OnlineControl.Identification.identify_azuma, ``LeanOptimization.MatrixAzuma.matrix_azuma),
    (``OnlineControl.Identification.identify_azuma, ``OnlineControl.Identification.least_squares_perturbation),
    (``LeanOptimization.MatrixAzuma.matrix_azuma_martingale, ``LeanOptimization.MatrixAzuma.matrix_azuma_integral),
    (``OnlineControl.Identification.fitted_policy_regret, ``OnlineControl.Identification.transfer_regret)]
  for (name, dep) in shared do
    unless reliesOn env name dep do
      throwError "{name} no longer uses {dep}"
  logInfo m!"Audited {checked} LeanOptimization theorems and {bounds.length + shared.length} proof dependencies."

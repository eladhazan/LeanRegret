import LeanOptimization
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
        if (`LeanOptimization).isPrefixOf dep then todo := dep :: todo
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
  let bounds := [``IsProjectedRun.convex_regret, ``IsProjectedRun.strong_observed,
    ``IsProjectedRun.strong_regret, ``IsProjectedRun.linearAverage_bound,
    ``linearAverage_expected_bound, ``uniformAverage_expected_bound]
  for name in bounds do
    unless reliesOn env name ``IsProjectedRun.weighted do
      throwError "{name} no longer uses the common weighted inequality"
  let shared := [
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
    (``OnlineControl.gpc_regret, ``OnlineControl.Model.Bounds.regret),
    (``OnlineControl.grc_regret, ``OnlineControl.Model.Bounds.regret),
    (``OnlineControl.Model.Bounds.regret, ``OnlineControl.projected_control_regret),
    (``OnlineControl.projected_control_regret, ``IsProjectedRun.weighted),
    (``OnlineControl.Identification.sample_bound, ``OnlineControl.Concentration.moment_tail),
    (``OnlineControl.Identification.sample_bound, ``OnlineControl.Identification.reconstruct),
    (``OnlineControl.Identification.fitted_regret, ``OnlineControl.Model.Bounds.regret),
    (``OnlineControl.Identification.fitted_regret, ``OnlineControl.Identification.transfer_regret),
    (``OnlineControl.Spectral.theorem_11_3, ``OnlineControl.Spectral.eigenfilter_bound),
    (``OnlineControl.Spectral.theorem_11_3, ``OnlineControl.Spectral.hilbert_decay)]
  for (name, dep) in shared do
    unless reliesOn env name dep do
      throwError "{name} no longer uses {dep}"
  logInfo m!"Audited {checked} LeanOptimization theorems and {bounds.length + shared.length} proof dependencies."

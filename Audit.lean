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
    (``OnlineToBatch.bounded_confidence, ``OnlineToBatch.BoundedNoise.weighted_mgf)]
  for (name, dep) in shared do
    unless reliesOn env name dep do
      throwError "{name} no longer uses {dep}"
  logInfo m!"Audited {checked} LeanOptimization theorems and {bounds.length + shared.length} proof dependencies."

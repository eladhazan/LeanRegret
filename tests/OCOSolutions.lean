import OCOSolutions
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Resolve every exercise reference and inspect the transitive dependencies
of every public theorem in the exercise namespace, including unlisted helpers. -/
open Lean in
run_cmd do
  let env ← getEnv
  let rows := (← IO.FS.readFile "docs/OCOSolutions/exercises.tsv").trimAscii.toString.splitOn "\n"
  let mut seen : NameSet := {}
  let mut checked : NameSet := {}
  let mut references : Nat := 0
  for row in rows do
    let [id, _, names, _, _, _] := row.splitOn "\t"
      | throwError "Malformed verification record"
    let mut hasTheorem := false
    for ref in names.splitOn " " do
      let n := ("OCOSolutions." ++ ref).toName
      let some info := env.find? n | throwError "Unknown declaration {n} in {id}"
      if info.isTheorem then
        hasTheorem := true
        seen := seen.insert n
      references := references + 1
    unless hasTheorem do throwError "No theorem for exercise {id}"
  unless rows.length == 79 do throwError "Unexpected number of records"
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for (n, info) in env.constants do
    if (`OCOSolutions).isPrefixOf n && info.isTheorem && !n.isInternal then
      let extra := (← collectAxioms n).filter fun a => !allowed.contains a
      unless extra.isEmpty do throwError "{n} depends on {extra}"
      checked := checked.insert n
  for n in seen do
    unless checked.contains n do throwError "Unaudited reference {n}"
  logInfo m!"{rows.length} exercises, {references} references, {seen.toList.length} distinct indexed theorems. Audited {checked.toList.length} public theorem declarations."

/- Check proof reuse as well as statement availability. Follow exercise helpers up to
the first shared theorem. An unused import cannot satisfy these checks. -/
open Lean in
private partial def usesShared (env : Environment) (root target : Name) : Bool := Id.run do
  let mut todo := [root]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    if let some info := env.find? n then
      for dep in info.getUsedConstantsAsSet do
        if dep == target then return true
        if (`OCOSolutions).isPrefixOf (privateToUserName dep) then todo := dep :: todo
  return false

open Lean OCOSolutions in
run_cmd do
  let env ← getEnv
  let required := [
    (``Foundations.simplex_mass, ``LeanOptimization.Simplex.mass_eq),
    (``Foundations.simplex_projection, ``LeanOptimization.Simplex.pythagorean),
    (``Regularization.rootMonotone, ``LeanOptimization.Adaptive.PSD.sqrt_mono),
    (``Regularization.rootTraceInequality, ``LeanOptimization.Adaptive.trace_sqrt_tangent),
    (``Regularization.optimalTraceBudget, ``LeanOptimization.Adaptive.optimal_trace_budget),
    (``Triangle.mixed_feedback_lower_bound, ``LeanOptimization.Sampling.sum_sq_forecast_le),
    (``Triangle.mixed_feedback_lower_bound, ``Triangle.light_arm),
    (``Triangle.mixed_feedback_lower_bound, ``Triangle.average_le),
    (``EntropyCoin.entropy_lower_bound, ``EntropyCoin.entropy_light_arm),
    (``EntropyCoin.entropy_lower_bound, ``Triangle.lower_bound_of_light_arm),
    (``EntropyCoin.entropy_lower_bound, ``Triangle.average_le),
    (``Regularization.gramRootTraces, ``LeanOptimization.MatrixTheory.gram_root_traces),
    (``Regularization.nuclearTraceAll, ``LeanOptimization.MatrixTheory.nuclear_trace),
    (``Geometry.radius_derivative, ``LeanOCO.Chapter06.FKM.ballSmooth_radius_deriv),
    (``Geometry.log_free_regret, ``LeanOCO.Chapter06.FKM.two_radius_bound),
    (``Geometry.estimator_variance, ``LeanOCO.Chapter06.FKM.centeredEstimate_variance),
    (``Geometry.two_query_regret, ``LeanOCO.Chapter06.FKM.centeredEstimate_unbiased),
    (``Oracle.coordinate_query, ``LeanOCO.OracleRegret.coordinate_query),
    (``Oracle.block_perturbation, ``LeanOCO.OracleRegret.block_perturbation),
    (``Oracle.block_oracle_iff, ``LeanOCO.OracleRegret.block_oracle_iff),
    (``Oracle.game_lower_bound, ``LeanOCO.OracleRegret.game_lower_bound),
    (``Oracle.oracle_finite, ``LeanOCO.OracleRegret.oracle_finite)]
  for (root, target) in required do
    unless usesShared env root target do
      throwError "{root} no longer uses {target}"
  if usesShared env ``EntropyCoin.entropy_lower_bound ``Triangle.light_arm then
    throwError "The entropy argument must establish its own light-arm bound"
  logInfo m!"Checked {required.length} proof dependencies and independence of the entropy argument."

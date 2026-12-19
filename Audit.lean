import LeanOptimization
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Run after building the library. Check the public interface and ensure
the high-level bounds still use the shared weighted proof. -/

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
  logInfo m!"Audited LeanOptimization including {checked} theorems. All {bounds.length} bounds use the weighted inequality."

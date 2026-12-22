import ControlSolutions
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Resolve the names in the public exercise index and check their transitive axioms.
Also audit public supporting theorems that have no separate link in the guide. -/
open Lean LeanOptimization.OnlineControl ControlSolutions in
run_cmd do
  let env ← getEnv
  -- Both specializations must still invoke the common finite-horizon estimates.
  for (name, dep) in [
      (``WarmStart.prepend, ``Identification.gain_with_initial_state),
      (``WarmStart.warm_residual, ``Identification.residual_bound_of_initial_bound),
      (``WarmStart.warm_regret, ``Identification.fitted_regret_of_initial_bound),
      (``WarmProbe.perturbed_azuma, ``Identification.norm_le_of_gain)] do
    let some decl := env.find? name | throwError "Missing theorem {name}"
    unless decl.getUsedConstantsAsSet.contains dep do throwError "{name} no longer uses {dep}"
  let docs ← IO.FS.readFile "docs/ControlSolutions.md"
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  let mut checked : NameSet := {}
  let mut exercises : Nat := 0
  for row in (docs.splitOn "<a name=\"ex-").drop 1 do
    let mut refs : Nat := 0
    for line in row.splitOn "\n" do
      if !line.startsWith "- [`" then continue
      let [_, label, url] := line.splitOn "`"
        | throwError "Malformed exercise link {line}"
      let ns := if url.startsWith "](../ControlSolutions/" then "ControlSolutions."
                else "LeanOptimization.OnlineControl."
      let n := (ns ++ label).toName
      let some info := env.find? n | throwError "Unknown declaration {n}"
      unless info.isTheorem do throwError "Expected theorem {n}"
      seen := seen.insert n
      refs := refs + 1
    unless refs > 0 do throwError "Missing references in {row}"
    exercises := exercises + 1
  unless exercises == 67 do throwError "Expected 67 exercises, found {exercises}"
  for (n, info) in env.constants do
    if seen.contains n || (`ControlSolutions).isPrefixOf n && info.isTheorem && !n.isInternal then
      let extra := (← collectAxioms n).filter fun a => !allowed.contains a
      unless extra.isEmpty do throwError "{n} depends on {extra}"
      checked := checked.insert n
  for n in seen do
    unless checked.contains n do throwError "Unaudited reference {n}"
  logInfo m!"{exercises} control exercises, {seen.toList.length} distinct indexed theorems, {checked.toList.length} declarations audited."

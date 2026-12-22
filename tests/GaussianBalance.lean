import LeanControl
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let name := ``LeanOptimization.OnlineControl.GaussianBalance.reversible_iff
  let extra := (← collectAxioms name).filter fun a => !allowed.contains a
  unless extra.isEmpty do throwError "{name} depends on additional axioms {extra}"
  logInfo "Checked the normalized Gaussian detailed balance criterion for Exercise 4.4."

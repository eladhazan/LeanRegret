import LeanOCO
import LeanOptML
import Lean.Util.CollectAxioms

/-! Inspect the union of both complete book environments, including the
MAX-CUT import outside LeanOCO’s root. Counts include generated lemmas. -/

open Lean in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut oco : Nat := 0
  let mut opt : Nat := 0
  let mut maxcut : Nat := 0
  let mut allCount : Nat := 0
  for (name, info) in env.constants do
    if ((`LeanOCO).isPrefixOf name || (`LeanOptML).isPrefixOf name) && !name.isInternal then
      let axioms ← collectAxioms name
      let extra := axioms.filter fun a => !allowed.contains a
      unless extra.isEmpty do
        throwError "{name} depends on unexpected axioms {extra}"
      allCount := allCount + 1
      if info.isTheorem then
        if (`LeanOCO.Chapter14.MaxCut).isPrefixOf name then
          maxcut := maxcut + 1
        else if (`LeanOCO).isPrefixOf name then
          oco := oco + 1
        else opt := opt + 1
  logInfo m!"Checked {allCount} public declarations, including {oco + maxcut + opt} theorem declarations."
  logInfo m!"LeanOCO root {oco}, additional MAX-CUT {maxcut}, LeanOptML {opt}."

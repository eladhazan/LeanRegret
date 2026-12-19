import LeanOCO.OracleRegret
import Lean.Util.CollectAxioms

/-! Audit the forthcoming chapter separately from the two released book interfaces. -/

open Lean LeanOCO.OracleRegret

#check hazan_koren
#check play
#check gaussian_comparison
#check regret_width
#check oracle_ftpl
#check oracle_cube
#check oracle_ftpl_one_draw
#check cube_input_work
#check expertFTL_regret
#check training_gap
#check training_gradient
#check training_error
#check training_budget

run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, info) in env.constants do
    if (`LeanOCO.OracleRegret).isPrefixOf name && !name.isInternal then
      let extra := (← collectAxioms name).filter fun a => !allowed.contains a
      unless extra.isEmpty do
        throwError "{name} depends on unexpected axioms {extra}"
      if info.isTheorem then count := count + 1
  logInfo m!"Audited {count} theorem declarations for oracle regret."

import LeanOCO.OracleRegret
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Audit the forthcoming chapter separately from the two released book interfaces. -/

open Lean LeanOCO.OracleRegret

#check hazan_koren
#check play
#check gaussian_comparison
#check exists_leader_cost
#check perturbed_be_the_leader
#check expected_btl
#check stability_swap
#check gaussian_stability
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

/- Both chapters use the same BTL inequality. Guard the proof of Theorem 14.2
against accidentally bypassing either that lemma or the stability bound. -/
run_cmd do
  let env ← getEnv
  let steps := [
    (``LeanOptimization.LeaderRun.be_the_leader, ``LeanOptimization.be_the_leader),
    (``perturbed_be_the_leader, ``LeanOptimization.be_the_leader),
    (``expected_btl, ``perturbed_be_the_leader),
    (``regret_width, ``expected_btl),
    (``regret_width, ``gaussian_stability),
    (``oracle_ftpl, ``regret_width)]
  for (name, dep) in steps do
    let some info := env.find? name | throwError "Missing {name}"
    unless info.getUsedConstantsAsSet.contains dep do
      throwError "{name} no longer uses {dep}"
  logInfo m!"Checked {steps.length} FTL–BTL and stability proof dependencies."

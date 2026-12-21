import LeanOCO.OracleRegret
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Check the proofs and dependencies of Chapter 14, including its exercises. -/

open Lean LeanOCO.OracleRegret

#check marked_loss
#check perturbation_changes_leader
#check cube_hedge_half
#check cube_hedge_updates
#check cube_oracle_work
#check repeated_cost
#check probe_tradeoff
#check hazan_koren_le
#check hazan_koren
#check cube_card
#check cube_eq_indexed
#check bit_perturbation
#check first_example_identifies
#check first_example_total
#check play
#check gaussian_comparison
#check exists_leader_cost
#check perturbed_be_the_leader
#check expected_btl
#check stability_swap
#check gaussian_stability
#check regret_width
#check oracle_ftpl
#check oracle_ftpl_exact
#check oracle_ftpl_width
#check regret_cap
#check expert_packing
#check expert_packing_ball
#check odd_extension
#check packed_lower
#check ball_lower
#check sign_blocks
#check capped_rate
#check lipschitz_lower
#check oracle_cube
#check cube_diameter_attained
#check cube_half_eq
#check oracle_cube_half
#check oracle_ftpl_one_draw
#check cube_input_work
#check expertFTL_regret
#check training_gap
#check training_gradient
#check training_error
#check training_budget
#check augmentedCost_mem
#check coordinate_query
#check block_perturbation
#check block_oracle_iff
#check finite_width
#check oracle_finite
#check game_lower_bound
#check game_time_lower
#check game_saddle
#check game_best_responses
#check game_binary
#check response_lt
#check GameRun.same_replies
#check GameRun.indistinguishable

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

/- Check the shared BTL proof, both sides of the comparison at 1/2,
and the exercise proofs that specialize the chapter's results. -/
run_cmd do
  let env ← getEnv
  let steps := [
    (``LeanOptimization.LeaderRun.be_the_leader, ``LeanOptimization.be_the_leader),
    (``perturbed_be_the_leader, ``LeanOptimization.be_the_leader),
    (``expected_btl, ``perturbed_be_the_leader),
    (``regret_width, ``expected_btl),
    (``regret_width, ``gaussian_stability),
    (``oracle_ftpl, ``regret_width),
    (``oracle_ftpl_exact, ``oracle_ftpl),
    (``oracle_ftpl_width, ``regret_width),
    (``lipschitz_lower, ``expert_packing),
    (``lipschitz_lower, ``packed_lower),
    (``ball_lower, ``packed_lower),
    (``ball_lower, ``expert_packing_ball),
    (``packed_lower, ``odd_extension),
    (``packed_lower, ``extended_total),
    (``packed_lower, ``sign_blocks),
    (``packed_lower, ``capped_rate),
    (``game_lower_bound, ``game_time_lower),
    (``game_time_lower, ``GameRun.sum_game_charge),
    (``GameRun.sum_game_charge, ``GameRun.indistinguishable),
    (``GameRun.indistinguishable, ``ProbeRun.few_guesses),
    (``GameRun.indistinguishable, ``GameRun.same_replies),
    (``hazan_koren_le, ``probe_tradeoff),
    (``oracle_cube, ``oracle_ftpl),
    (``oracle_cube_half, ``oracle_cube),
    (``oracle_cube_half, ``cube_half_eq),
    (``block_perturbation, ``bit_perturbation),
    (``block_oracle_iff, ``block_gap),
    (``oracle_finite, ``finite_width),
    (``oracle_finite, ``regret_width),
    (``cube_hedge_half, ``LeanOCO.Chapter01.hedge),
    (``cube_hedge_updates, ``cube_card),
    (``cube_oracle_work, ``cube_input_work)]
  for (name, dep) in steps do
    let some info := env.find? name | throwError "Missing {name}"
    unless info.getUsedConstantsAsSet.contains dep do
      throwError "{name} no longer uses {dep}"
  logInfo m!"Checked {steps.length} oracle regret proof dependencies."

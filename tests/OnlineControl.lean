import LeanOptimization.OnlineControl.StableRegret
import Lean.Util.CollectAxioms

open Lean LeanOptimization.OnlineControl

/- At F = 0, an input at t affects the state at t+1. A comparison that
silently reuses the actual state for the comparator would give zero. -/
example (x : ℕ → ℝ) (t : ℕ) :
    response (fun _ => 0) (fun _ m => m) x (t+1) -
      replay (fun _ => 0) (fun _ m => m) (x (t+1)) (t+1) = x t - x (t+1) := by
  simp [replay, response]

/- A one-step trajectory starts with identical states. There need be
no constraint on the update after the last action. -/
example (x : ℕ → ℝ) (b : ℕ → ℝ → ℝ) (F : ℕ → ℝ →+ ℝ) :
    response F b x 0 = replay F b (x 0) 0 := rfl

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let statements := [``gain_of_contraction, ``remove_inputs, ``recover_disturbance,
    ``replay_le, ``tracking_le, ``control_regret, ``projected_move,
    ``fixed_regret, ``projected_control_regret]
  for name in statements do
    let axs ← collectAxioms name
    let extra := axs.filter fun a => !allowed.contains a
    unless extra.isEmpty do throwError "{name} depends on unexpected axioms {extra}"
    logInfo m!"Checked {name} with {axs}"

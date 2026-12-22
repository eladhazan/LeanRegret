import LeanControl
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

/- At round zero GPC sees no previous disturbance, whereas GRC
can already use the current natural observation. -/
example (z : ℕ → ℝ) : delay z 1 0 0 = 0 ∧ delay z 0 0 0 = z 0 := by
  simp [delay]

example (z : ℕ → ℝ) (t : ℕ) : delay z 1 (t+1) 0 = z t := by
  simp [delay]

/- A book entry must resolve to a theorem with only the standard axioms. -/
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let results := [
    ``ChapterSix.ogd_worst_case,
    ``ChapterSix.transfer_regret,
    ``ChapterSix.dac_stability,
    ``ChapterSix.dac_approximation,
    ``ChapterSix.restore_feedback,
    ``GPC.Plant.Run.regret,
    ``GPC.Plant.Conditions.convex_loss,
    ``GPC.Plant.Run.memory_gap,
    ``Identification.identify_book,
    ``Identification.identify_azuma,
    ``Identification.moments_azuma,
    ``LeanOptimization.MatrixAzuma.matrix_azuma_martingale,
    ``Identification.least_squares_perturbation,
    ``Identification.fitted_policy_book,
    ``Identification.fitted_policy_regret]
  for name in results do
    unless (env.find? name).any (·.isTheorem) do
      throwError "Missing theorem {name}"
    let extra := (← collectAxioms name).filter fun a => !allowed.contains a
    unless extra.isEmpty do throwError "{name} depends on unexpected axioms {extra}"
  logInfo m!"Checked {results.length} declarations for the 13 results in Chapters 6–8."

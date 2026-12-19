import LeanOptimization.Acceleration.Restart
import LeanOptimization.Acceleration.Stochastic
import LeanOptML.Chapter08
import Lean.Util.CollectAxioms

/-!
# Linear coupling at the original Chapter 8 signatures

The book's original recursive trajectories witness the shared run
specification by definitional equality. The restart proof uses m = 6.
-/

namespace AccelerationTests

open LeanOptimization.Acceleration LeanOCO.Chapter02
open LeanOptML.Chapter08 (states phase accelerated)

universe w

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {g : E → E}

private theorem support (hc : LowerModel f g 0) :
    ∀ a b, f a + inner ℝ (g a) (b - a) ≤ f b := by
  simpa [LowerModel] using hc

theorem phase_run (g : E → E) (η β : ℝ) (y z : E) (T : ℕ) :
    IsPhase g η β y z T (phase g η β y z T) :=
  ⟨states g η β y z, rfl, fun _ _ => rfl, rfl⟩

theorem restarted_run (g : E → E) (β : ℝ) (z : E) :
    IsRestarted g β 6 z (accelerated g β z) :=
  ⟨rfl, fun r => phase_run g (2^r / β) β (accelerated g β z r) z (6 * 2^r)⟩

theorem decrease : type_of% (@LeanOptML.Chapter08.descent.{w}) := by
  intro E _ _ f g β hs hb x
  exact descent hb (hs x _)

theorem distance : type_of% (@LeanOptML.Chapter08.distance_step.{w}) := by
  intro E _ _ f g η β hs hb _ x z u
  exact (distance_step (δ := 0) (z := z) (u := u) (η := η) (d := g x)
    le_rfl (by rw [add_zero]; exact descent hb (hs x _))).trans_eq (by ring)

theorem interpolate : type_of% (@LeanOptML.Chapter08.interpolation.{w}) := by
  intro E _ _ η β hb hη s v
  exact interpolation (mul_nonneg hη.le hb.le) s v

theorem coupled : type_of% (@LeanOptML.Chapter08.coupled_step.{w}) := by
  intro E _ _ f g η β hc hs hb hη s u
  exact fixed_step (support hc) hs hb hη s u

theorem bound : type_of% (@LeanOptML.Chapter08.phase_bound.{w}) := by
  intro E _ _ f g η β T u hc hs hb hη hm y z hT
  exact (phase_run g η β y z T).bound (support hc) hs hb hη hm hT

theorem restarted : type_of% (@LeanOptML.Chapter08.restarted_rate.{w}) := by
  intro E _ _ f g β u hc hs hb hm z R
  simpa only [one_mul] using (restarted_run g β z).rate (C := 1) (support hc) hs hb hm
    (by decide) (by norm_num) (by norm_num) R

theorem count : type_of% (@LeanOptML.Chapter08.evaluations_eq) :=
  evaluations_eq 6

theorem rate : type_of% (@LeanOptML.Chapter08.acceleration.{w}) := by
  intro E _ _ f g β u hc hs hb hm z R
  convert (restarted_run g β z).cost_bound (C := 1) (support hc) hs hb hm
    (by decide) (by norm_num) (by norm_num) R using 1
  norm_num [LeanOptML.Chapter08.evaluations, evaluations]

open Lean in
run_cmd do
  let results := [``decrease, ``distance, ``interpolate, ``coupled, ``bound, ``restarted, ``count, ``rate]
  for name in results ++ [``phase_run, ``restarted_run] do
    let axs ← collectAxioms name
    unless axs.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "{name} uses unexpected axioms in {axs}"
  logInfo m!"Checked {results.length} Chapter 8 signatures and both recursive trajectories."

end AccelerationTests

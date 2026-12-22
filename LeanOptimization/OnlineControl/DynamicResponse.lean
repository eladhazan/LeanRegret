module

public import LeanOptimization.OnlineControl.LiftMaps
public import LeanOptimization.OnlineControl.LiftStability
public import LeanOptimization.OnlineControl.PartialObservation

/-!
# Dynamic feedback by a single application of the static approximation

Use the previous controller memory as one extra state block. This avoids
truncating the dynamic controller before applying the response lemma.
The coefficient budget is independent of the desired accuracy.
-/

@[expose] public section
namespace LeanOptimization.OnlineControl.Lift
open Finset FiniteMemory PartialObservation
noncomputable section

variable {S U Y V : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The output action of the lifted controller before applying O. -/
def response (A : S →L[ℝ] S) (B : U →L[ℝ] S) (C : S →L[ℝ] Y)
    (F : V →L[ℝ] V) (I : Y →L[ℝ] V) (O : V →L[ℝ] U)
    (y : ℕ → Y) (h : ℕ) : ℕ → V :=
  drc (plant V A) (drive B O) (readout V C) (feedback F I) (fun j => (y j, 0)) h

/-- The dynamic comparator has zero initial memory and the internal
decay from Chapter 14. The two trajectories have the same disturbances.
The resulting filter works simultaneously at every round. -/
theorem dynamic_response (A : S →L[ℝ] S) (B : U →L[ℝ] S) (C : S →L[ℝ] Y)
    (F : V →L[ℝ] V) (I : Y →L[ℝ] V) (O : V →L[ℝ] U)
    {γ κ δ ε : ℝ} {t h : ℕ}
    (hg : 1 ≤ γ) (hb : ‖B‖ ≤ γ) (hc : ‖C‖ ≤ γ)
    (hk : 1 ≤ κ) (hd : 0 < δ) (hd1 : δ ≤ 1) (size : κ/δ ≤ γ)
    (params : ‖I‖ + ‖O‖ ≤ κ) (decay : ∀ i : ℕ, ‖F ^ i‖ ≤ κ * (1-δ) ^ i)
    (stable : ∀ n ≤ t, ∀ y : ℕ → S, ‖y 0‖ ≤ 1 →
      (∀ j < n, ‖y (j+1) - A (y j)‖ ≤ 1) → ‖y n‖ ≤ γ)
    (closed : ∀ (n : ℕ) (x : ℕ → S) (s : ℕ → V), s 0 = 0 →
      (∀ j < n, s (j+1) = F (s j) + I (C (x j))) → ‖x 0‖ ≤ 1 →
      (∀ j < n, ‖x (j+1) - (A (x j) + B (O (s (j+1))))‖ ≤ 1) → ‖x n‖ ≤ γ)
    {x x₀ z w : ℕ → S} {s : ℕ → V}
    (hw : ∀ j < t, ‖w j‖ ≤ 1) (init : ‖x₀ 0‖ ≤ 1)
    (base : ∀ j, x₀ (j+1) = A (x₀ j) + w j) (start : x 0 = x₀ 0)
    (mem : s 0 = 0) (update : ∀ j, s (j+1) = F (s j) + I (C (x j)))
    (step : ∀ j, x (j+1) = A (x j) + B (O (s (j+1))) + w j)
    (zero : z 0 = x 0)
    (run : ∀ j < t, z (j+1) = A (z j) + B (O (response A B C F I O (C ∘ x₀) h j)) + w j)
    (he : 0 < ε)
    (cut : (3 * γ^8) * Real.log ((3 * γ^8)^11 / (ε/γ)) ≤ (h : ℝ)) :
    let L := feedback F I
    let W := coeff (plant V A + ((drive B O).comp L).comp (readout V C))
      ((drive B O).comp L) (L.comp (readout V C))
    let y := C ∘ x₀
    ‖tap O L‖ + (∑ i ∈ range h, ‖tap O (W i)‖) ≤ γ * (2 * (3 * γ^8)^6) ∧
    ‖C (x t) - C (z t)‖ ≤ ε ∧
    ‖O (s (t+1)) - (tap O L (y t) + window (fun i => tap O (W i)) y h t)‖ ≤ ε := by
  intro L W y
  let Γ := 3 * γ^8
  have hp := zero_lt_one.trans_le hg
  have k := ((div_le_iff₀ hd).mp size).trans (mul_le_of_le_one_right hp.le hd1)
  have hi : ‖I‖ ≤ γ := (le_add_of_nonneg_right (norm_nonneg O)).trans (params.trans k)
  have ho : ‖O‖ ≤ γ := (le_add_of_nonneg_left (norm_nonneg I)).trans (params.trans k)
  obtain ⟨hf, internal⟩ := internal_gain hk hd hd1 size decay
  have h8 := le_self_pow₀ hg (by decide : 8 ≠ 0)
  have large : γ ≤ Γ := by unfold Γ; linarith only [h8, hp]
  have driveBound : ‖drive B O‖ ≤ Γ := by
    refine (norm_drive B O).trans (max_le ?_ (hg.trans large))
    refine (mul_le_mul hb ho (norm_nonneg _) hp.le).trans ?_
    rw [← sq]
    exact (pow_le_pow_right₀ hg (by decide : 2 ≤ 8)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 3))
  have outputBound := (norm_readout V C).trans ((max_le hc hg).trans large)
  have feedbackBound : ‖feedback F I‖ ≤ Γ := by
    refine (norm_feedback F I).trans ?_
    unfold Γ
    linarith only [hi, hf, hp, h8]
  let v := response A B C F I O y h
  let m : ℕ → V := Nat.rec 0 (fun j _ => v j)
  have lifted := drc_horizon (plant V A) (drive B O) (readout V C) (feedback F I)
    (t := t) (h := h) (γ := Γ) (x := fun j => (x j, s j)) (x₀ := fun j => (x₀ j, 0))
    (z := fun j => (z j, m j)) (w := fun j => (w j, 0)) (hg.trans large)
    driveBound outputBound feedbackBound
    (fun n hn a ha ha' => (open_stable V A hg stable n hn a ha ha').trans large)
    (by
      intro n a ha ha'
      apply lift_stability A B C F I O hg hb hc hf hi ho internal closed n a ha
      intro j hj
      simpa only [closed_apply] using ha' j hj)
    (by
      intro j hj
      rw [Prod.norm_def]
      exact max_le (hw j hj) (by simp))
    (by rw [Prod.norm_def]; exact max_le init (by simp))
    (by
      intro j
      apply Prod.ext
      · exact base j
      · exact (zero_add (0 : V)).symm)
    (by rw [start, mem])
    (by
      intro j
      apply Prod.ext
      · change x (j+1) = A (x j) + B (O (F (s j) + I (C (x j)))) + w j
        rw [step j, update j]
      · change s (j+1) = 0 + (F (s j) + I (C (x j))) + 0
        rw [update j, zero_add, add_zero])
    (by
      change (z 0, (0:V)) = (x 0, s 0)
      rw [zero, mem])
    (by
      intro j hj
      change (z (j+1), v j) =
        (A (z j), (0:V)) + (B (O (v j)), v j) + (w j, (0:V))
      apply Prod.ext
      · exact run j hj
      · change v j = 0 + v j + 0
        rw [zero_add, add_zero])
    (div_pos he hp) cut
  obtain ⟨mass, act, obs⟩ := lifted
  refine ⟨(tap_mass O L W h).trans (mul_le_mul ho mass (by positivity) hp.le), ?_⟩
  have pair := transfer hg he O ho _ _ _ _ obs act
  refine ⟨pair.1, ?_⟩
  rw [tap_response, update t]
  exact pair.2

end
end LeanOptimization.OnlineControl.Lift

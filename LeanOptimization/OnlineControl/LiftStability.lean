module

public import LeanOptimization.OnlineControl.FiniteMemory

/-!
# Stability of the direct lift of a linear dynamic controller

The lifted state consists of the plant state and the controller memory
before the observation is processed. The new action is the updated memory.
The proof allows disturbances in both blocks of the lifted state.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.FiniteMemory

variable {S U Y V : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Closed-loop stability for the product norm. The memory error follows
the internal dynamics alone, so that its effect on the plant is bounded
by the two separate stability assumptions of Chapter 14. -/
theorem lift_stability (A : S →L[ℝ] S) (B : U →L[ℝ] S) (C : S →L[ℝ] Y)
    (F : V →L[ℝ] V) (I : Y →L[ℝ] V) (O : V →L[ℝ] U)
    {γ : ℝ} (hg : 1 ≤ γ) (hb : ‖B‖ ≤ γ) (hc : ‖C‖ ≤ γ)
    (hf : ‖F‖ ≤ γ) (hi : ‖I‖ ≤ γ) (ho : ‖O‖ ≤ γ)
    (internal : ∀ (n : ℕ) (r : ℕ → V), ‖r 0‖ ≤ 1 →
      (∀ j < n, ‖r (j+1) - F (r j)‖ ≤ 1) → ‖r n‖ ≤ γ)
    (closed : ∀ (n : ℕ) (x : ℕ → S) (s : ℕ → V), s 0 = 0 →
      (∀ j < n, s (j+1) = F (s j) + I (C (x j))) → ‖x 0‖ ≤ 1 →
      (∀ j < n, ‖x (j+1) - (A (x j) + B (O (s (j+1))))‖ ≤ 1) → ‖x n‖ ≤ γ)
    (n : ℕ) (z : ℕ → S × V) (init : ‖z 0‖ ≤ 1)
    (step : ∀ j < n, ‖z (j+1) - (A (z j).1 + B (O (F (z j).2 + I (C (z j).1))),
      F (z j).2 + I (C (z j).1))‖ ≤ 1) :
    ‖z n‖ ≤ 3 * γ ^ 8 := by
  have hp : 0 < γ := zero_lt_one.trans_le hg
  rw [Prod.norm_def] at init
  have hinit := max_le_iff.mp init
  let x : ℕ → S := fun j => (z j).1
  let q : ℕ → V := fun j => F (z j).2 + I (C (x j))
  have residual (j : ℕ) (hj : j < n) :
      ‖x (j+1) - (A (x j) + B (O (q j)))‖ ≤ 1 ∧ ‖(z (j+1)).2 - q j‖ ≤ 1 := by
    have h := step j hj
    rw [Prod.norm_def] at h
    exact max_le_iff.mp h
  -- Run the unperturbed controller on the actual lifted observations.
  let s : ℕ → V := Nat.rec 0 (fun j v => F v + I (C (x j)))
  have start : s 0 = 0 := rfl
  have update (j : ℕ) : s (j+1) = F (s j) + I (C (x j)) := rfl
  let r : ℕ → V := fun j => (z j).2 - s j
  have split (j : ℕ) : q j = s (j+1) + F (r j) := by
    unfold q r
    rw [update, map_sub]
    abel
  have free (k : ℕ) (hk : k ≤ n) : ‖r k‖ ≤ γ := by
    apply internal k r
    · unfold r
      rw [start, sub_zero]
      exact hinit.2
    intro j hj
    have eq : r (j+1) - F (r j) = (z (j+1)).2 - q j := by
      rw [split]
      unfold r
      abel
    rw [eq]
    exact (residual j (lt_of_lt_of_le hj hk)).2
  -- The memory error adds at most γ⁴ to the original input disturbance.
  let P := 2 * γ ^ 4
  have hP : 0 < P := by unfold P; positivity
  have hunit : 1 + γ ^ 4 ≤ P := by
    unfold P
    rw [two_mul]
    exact add_le_add (one_le_pow₀ hg) le_rfl
  have force (j : ℕ) (hj : j < n) :
      ‖x (j+1) - (A (x j) + B (O (s (j+1))))‖ ≤ P := by
    have eq : x (j+1) - (A (x j) + B (O (s (j+1)))) =
        (x (j+1) - (A (x j) + B (O (q j)))) + B (O (F (r j))) := by
      rw [split, map_add O (s (j+1)) (F (r j)), map_add B (O (s (j+1))) (O (F (r j)))]
      abel
    rw [eq]
    refine (norm_add_le _ _).trans ((add_le_add (residual j hj).1 ?_).trans hunit)
    calc
      _ ≤ γ * (γ * (γ * γ)) := by
        refine (B.le_opNorm _).trans (mul_le_mul hb ?_ (norm_nonneg _) hp.le)
        refine (O.le_opNorm _).trans (mul_le_mul ho ?_ (norm_nonneg _) hp.le)
        exact (F.le_opNorm _).trans (mul_le_mul hf (free j hj.le) (norm_nonneg _) hp.le)
      _ = γ ^ 4 := by ring
  have plant (k : ℕ) (hk : k ≤ n) : ‖x k‖ ≤ 2 * γ ^ 5 := by
    have unit (v : S) (hv : ‖v‖ ≤ P) : ‖P⁻¹ • v‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hP), inv_mul_eq_div,
        div_le_iff₀ hP, one_mul]
      exact hv
    have bound : ‖P⁻¹ • x k‖ ≤ γ := by
      refine closed k (fun j => P⁻¹ • x j) (fun j => P⁻¹ • s j) ?_ ?_ ?_ ?_
      · rw [start, smul_zero]
      · intro j _
        rw [update, smul_add, map_smul, map_smul, map_smul]
      · apply unit
        exact hinit.1.trans ((le_add_of_nonneg_right (pow_nonneg hp.le 4)).trans hunit)
      intro j hj
      rw [map_smul, map_smul, map_smul, ← smul_add, ← smul_sub]
      exact unit _ (force j (lt_of_lt_of_le hj hk))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hP), inv_mul_eq_div,
      div_le_iff₀ hP] at bound
    exact bound.trans_eq (by unfold P; ring)
  have memory : ‖s n‖ ≤ 2 * γ ^ 8 := by
    have gain : ‖s n‖ ≤ γ * (2 * γ ^ 7) := by
      refine scale_gain (F := fun _ => F) (x := s) (internal n) (by positivity) ?_ ?_
      · rw [start, norm_zero]
        positivity
      intro j hj
      rw [update, add_sub_cancel_left]
      calc
        _ ≤ γ * (γ * (2 * γ ^ 5)) := by
          refine (I.le_opNorm _).trans (mul_le_mul hi ?_ (norm_nonneg _) hp.le)
          exact (C.le_opNorm _).trans (mul_le_mul hc (plant j hj.le) (norm_nonneg _) hp.le)
        _ = 2 * γ ^ 7 := by ring
    exact gain.trans_eq (by ring)
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · have h := pow_le_pow_right₀ hg (by decide : 5 ≤ 8)
    exact (plant n le_rfl).trans (mul_le_mul (by norm_num : (2:ℝ) ≤ 3) h
      (by positivity) (by norm_num))
  · have eq : (z n).2 = s n + r n := by unfold r; abel
    rw [eq]
    have h := (free n le_rfl).trans (le_self_pow₀ hg (by decide : 8 ≠ 0))
    exact (norm_add_le _ _).trans ((add_le_add memory h).trans_eq (by ring))

end LeanOptimization.OnlineControl.FiniteMemory

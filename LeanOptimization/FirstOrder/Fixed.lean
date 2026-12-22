module

public import LeanOptimization.FirstOrder.Weighted

/-! # Fixed-step projected descent and movement bounds -/

@[expose] public section

namespace LeanOptimization
open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {η G : ℝ} {g x : ℕ → E} {T : ℕ} {u : E}

/-- No projection penalty is needed for movement. -/
theorem IsProjectedRun.projected_move (run : IsProjectedRun K T (fun _ => η) x g)
    (hK : Convex ℝ K) (hη : 0 < η) (hg : ∀ t < T, ‖g t‖ ≤ G)
    {t : ℕ} (ht : t < T) : ‖x (t+1) - x t‖ ≤ η * G := by
  have h := run.step hK (run.mem t ht.le) ht
  simp only [sub_self, inner_zero_right, norm_zero] at h
  have hsq : ‖x (t+1) - x t‖ ^ 2 ≤ (η * ‖g t‖) ^ 2 := by
    rw [mul_pow]
    linarith only [h]
  have hle : ‖x (t+1) - x t‖ ≤ η * ‖g t‖ :=
    le_of_sq_le_sq hsq (by positivity)
  exact hle.trans (mul_le_mul_of_nonneg_left (hg t ht) hη.le)

/-- Constant-step regret uses the shared weighted inequality with constant
potential coefficient. Only support at one comparator is needed. -/
theorem IsProjectedRun.fixed_regret (run : IsProjectedRun K T (fun _ => η) x g)
    (hK : Convex ℝ K) (hη : 0 < η) (hu : u ∈ K)
    (hg : ∀ t < T, ‖g t‖ ≤ G) {f : ℕ → E → ℝ}
    (hs : ∀ t < T, f t (x t) + inner ℝ (g t) (u - x t) ≤ f t u) :
    regret f x T u ≤
      ‖x 0 - u‖ ^ 2 / (2 * η) + T * (η / 2 * G ^ 2) := by
  have h := run.weighted (w := fun _ => 1) (p := fun _ => 1 / (2 * η))
    (μ := fun _ => 0) (r := fun t => f t (x t) - f t u) hK hu
    (fun _ _ => zero_le_one) (fun _ _ => by positivity)
    (fun _ _ => by field_simp)
    (fun t ht => gap_of_support (f := f t) (a := x t) (v := g t) (u := u) (α := 0)
      (by simpa using hs t ht))
  simp only [one_mul, sub_self, zero_div, zero_mul, zero_add] at h
  have hsum : (∑ t ∈ range T, η / 2 * ‖g t‖ ^ 2) ≤ T * (η / 2 * G ^ 2) := by
    calc
      _ ≤ ∑ _t ∈ range T, η / 2 * G ^ 2 := by
        apply sum_le_sum
        intro t ht
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hg t (mem_range.mp ht)) 2) (by positivity)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  have endNonneg : 0 ≤ 1 / (2 * η) * ‖x T - u‖ ^ 2 := by positivity
  have h' := (le_add_of_nonneg_right endNonneg).trans h
  rw [show 1 / (2 * η) * ‖x 0 - u‖ ^ 2 = ‖x 0 - u‖ ^ 2 / (2 * η) by ring] at h'
  exact h'.trans (add_le_add le_rfl hsum)

end LeanOptimization

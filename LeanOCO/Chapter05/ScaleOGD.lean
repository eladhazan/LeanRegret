module

public import LeanOCO.Chapter03.OGD

/-!
# Online gradient descent for the AdaGrad comparison

The comparison after Theorem 5.12 uses the same linear losses for both
algorithms. The scalar step size uses all gradients seen through the
current round, so it needs no advance bound on their magnitudes.
-/

@[expose] public section

namespace LeanOCO.Chapter05

open Finset LeanOCO.Chapter03

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {T : ℕ} {x g : ℕ → E} {u : E} {D : ℝ}

/-- When the cumulative sum vanishes, the gradient is zero and the
division by zero convention gives a zero step. -/
noncomputable def scaleOGDRate (D : ℝ) (g : ℕ → E) (t : ℕ) : ℝ :=
  D / Real.sqrt (2 * ∑ s ∈ range (t + 1), ‖g s‖ ^ 2)

/-- The OGD bound in §5.6, with the Euclidean diameter left explicit. -/
theorem scaleOGD_regret_le (run : IsOGDRun K T (scaleOGDRate D g) x g)
    (hK : Convex ℝ K) (hD : 0 < D)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D) (hu : u ∈ K) :
    ∑ t ∈ range T, inner ℝ (g t) (x t - u) ≤
      Real.sqrt 2 * D * Real.sqrt (∑ t ∈ range T, ‖g t‖ ^ 2) := by
  let c := fun t : ℕ => Real.sqrt (2 * ∑ s ∈ range t, ‖g s‖ ^ 2)
  let p := fun t : ℕ => 2 * D * c t - c t / D * ‖x t - u‖ ^ 2
  have hc (t : ℕ) : c t ^ 2 = 2 * ∑ s ∈ range t, ‖g s‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have step (t : ℕ) (ht : t < T) :
      2 * inner ℝ (g t) (x t - u) ≤ p (t + 1) - p t := by
    let a := c t
    let b := c (t + 1)
    have ha : 0 ≤ a := Real.sqrt_nonneg _
    have hb : 0 ≤ b := Real.sqrt_nonneg _
    have inc : b ^ 2 = a ^ 2 + 2 * ‖g t‖ ^ 2 := by
      change c (t + 1) ^ 2 = c t ^ 2 + 2 * ‖g t‖ ^ 2
      rw [hc, hc, sum_range_succ, mul_add]
    have hab : a ≤ b := by
      rw [← sq_le_sq₀ ha hb, inc]
      exact le_add_of_nonneg_right (by positivity)
    change 2 * inner ℝ (g t) (x t - u) ≤
      2 * D * b - b / D * ‖x (t + 1) - u‖ ^ 2 -
      (2 * D * a - a / D * ‖x t - u‖ ^ 2)
    rcases hb.eq_or_lt with hb0 | hbpos
    · have ha0 : a = 0 := le_antisymm (hab.trans hb0.ge) ha
      have hg0 : g t = 0 := by
        rw [← hb0, ha0] at inc
        apply norm_eq_zero.mp
        nlinarith only [inc, norm_nonneg (g t)]
      rw [← hb0, ha0, hg0]
      simp
    have hη : 0 < scaleOGDRate D g t := div_pos hD hbpos
    have hw : scaleOGDRate D g t * (b / D) = 1 := by
      change D / b * (b / D) = 1
      field_simp
    have hin := run.two_inner_le hK hu ht (G := ‖g t‖) le_rfl hη hw
    have hcost : scaleOGDRate D g t * ‖g t‖ ^ 2 ≤ D * (b - a) := by
      have hupp : ‖g t‖ ^ 2 ≤ (b - a) * b := by
        linarith only [inc, sq_nonneg (b - a)]
      change D / b * ‖g t‖ ^ 2 ≤ D * (b - a)
      rw [div_mul_eq_mul_div, div_le_iff₀ hbpos, mul_assoc]
      exact mul_le_mul_of_nonneg_left hupp hD.le
    have hdiff : (b / D - a / D) * ‖x t - u‖ ^ 2 ≤ D * (b - a) := by
      have hw' : a / D ≤ b / D := by gcongr
      have hx := hd (x t) (run.mem t ht.le) u hu
      calc
        _ ≤ (b / D - a / D) * D ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) (sub_nonneg.mpr hw')
        _ = D * (b - a) := by field_simp
    linarith only [hin, hcost, hdiff]
  have hsum : 2 * (∑ t ∈ range T, inner ℝ (g t) (x t - u)) ≤ p T := by
    rw [mul_sum]
    calc
      _ ≤ ∑ t ∈ range T, (p (t + 1) - p t) :=
        sum_le_sum (fun t ht => step t (mem_range.mp ht))
      _ = p T := by rw [sum_range_sub]; simp [p, c]
  have hp : p T ≤ 2 * D * c T := sub_le_self _
    (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hD.le) (sq_nonneg _))
  have hs : c T = Real.sqrt 2 * Real.sqrt (∑ t ∈ range T, ‖g t‖ ^ 2) :=
    Real.sqrt_mul (by norm_num) _
  have h := hsum.trans hp
  rw [hs] at h
  linarith only [h]

end LeanOCO.Chapter05

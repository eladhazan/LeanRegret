module

public import LeanOCO.Basic

/-!
# Approximate regularized leaders

Hazan, *Introduction to Online Convex Optimization*, §7.5 (arXiv:1909.05207v3).

Rounds start at zero. The gradient `g t` comes from the actual play `x t`.
The auxiliary sequence `y` optimizes the regularized sum of linearized losses.
No smoothness of the losses or extension of them outside the domain is needed.
-/

@[expose] public section

namespace LeanOCO.Chapter07

open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Compare actual play with any surrogate sequence. The first term is the
surrogate's linearized regret. The second pays for the deviation in each round. -/
theorem regret_le_leader_add_error {T : ℕ} {f : ℕ → E → ℝ} {x y g : ℕ → E} {u : E}
    (hsub : ∀ t < T, f t (x t) + inner ℝ (g t) (u - x t) ≤ f t u) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      (∑ t ∈ range T, inner ℝ (g t) (y t - u)) +
        ∑ t ∈ range T, ‖g t‖ * ‖x t - y t‖ := by
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro t ht
  have hs := hsub t (mem_range.mp ht)
  have he := real_inner_le_norm (g t) (x t - y t)
  rw [inner_sub_right] at hs he ⊢
  linarith only [hs, he]

/-- One step of the minimum-value potential. Take `y` to minimize `F` and
`z` to minimize the next objective `F + η ⟪g, ·⟫`. Quadratic growth only at
`z` suffices. The factor 1/4 corresponds to the unhalved squared norm. -/
theorem leader_value_step {F : E → ℝ} {y z g : E} {η G : ℝ}
    (hη : 0 ≤ η) (hg : ‖g‖ ≤ G) (hgap : ‖z - y‖ ^ 2 ≤ F z - F y) :
    F y + η * inner ℝ g y - η ^ 2 * G ^ 2 / 4 ≤ F z + η * inner ℝ g z := by
  have h := (real_inner_le_norm g (y - z)).trans
    (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
  rw [inner_sub_right, norm_sub_rev y z] at h
  have hscaled := mul_le_mul_of_nonneg_left h hη
  linarith only [hgap, hscaled, sq_nonneg (‖z - y‖ - η * G / 2)]

/-- Telescope the optimal values `m t` of the regularized objectives. The
comparator supplies an upper bound on the final minimum. -/
theorem leader_regret_le {T : ℕ} {g y : ℕ → E} {u : E} {m : ℕ → ℝ} {η D G : ℝ}
    (hη : 0 < η) (hzero : m 0 = 0)
    (hstep : ∀ t < T, m t + η * inner ℝ (g t) (y t) - η ^ 2 * G ^ 2 / 4 ≤ m (t + 1))
    (hfinal : m T ≤ D ^ 2 + η * ∑ t ∈ range T, inner ℝ (g t) u) :
    ∑ t ∈ range T, inner ℝ (g t) (y t - u) ≤ D ^ 2 / η + η * G ^ 2 * T / 4 := by
  have hs :
      ∑ t ∈ range T, (η * inner ℝ (g t) (y t) - η ^ 2 * G ^ 2 / 4) ≤
        ∑ t ∈ range T, (m (t + 1) - m t) := by
    apply sum_le_sum
    intro t ht
    linarith only [hstep t (mem_range.mp ht)]
  rw [sum_range_sub m, hzero, sub_zero, sum_sub_distrib, ← mul_sum, sum_const,
    card_range, nsmul_eq_mul] at hs
  calc
    _ ≤ (D ^ 2 + η ^ 2 * G ^ 2 * T / 4) / η := by
      apply (le_div_iff₀ hη).2
      simp only [inner_sub_right, sum_sub_distrib]
      linarith only [hs, hfinal]
    _ = _ := by field_simp

/-- Regret of approximate FTRL for an arbitrary sequence of objective gaps `h`.
In the Euclidean setting, constrained optimality gives `hgap`. -/
theorem regret_le_of_leader_gap {T : ℕ} {f : ℕ → E → ℝ} {x y g : ℕ → E} {u : E}
    {m h : ℕ → ℝ} {η D G : ℝ}
    (hsub : ∀ t < T, f t (x t) + inner ℝ (g t) (u - x t) ≤ f t u)
    (hη : 0 < η) (hzero : m 0 = 0)
    (hstep : ∀ t < T, m t + η * inner ℝ (g t) (y t) - η ^ 2 * G ^ 2 / 4 ≤ m (t + 1))
    (hfinal : m T ≤ D ^ 2 + η * ∑ t ∈ range T, inner ℝ (g t) u)
    (hg : ∀ t < T, ‖g t‖ ≤ G) (hgap : ∀ t < T, ‖x t - y t‖ ^ 2 ≤ h t) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      D ^ 2 / η + η * G ^ 2 * T / 4 + G * ∑ t ∈ range T, Real.sqrt (h t) := by
  refine (regret_le_leader_add_error (y := y) hsub).trans (add_le_add
    (leader_regret_le hη hzero hstep hfinal) ?_)
  rw [mul_sum]
  apply sum_le_sum
  intro t ht
  have hg' := hg t (mem_range.mp ht)
  exact mul_le_mul hg' (Real.le_sqrt_of_sq_le (hgap t (mem_range.mp ht)))
    (norm_nonneg _) ((norm_nonneg _).trans hg')

end LeanOCO.Chapter07

module

public import LeanOptimization.FirstOrder.Weighted

/-!
# Projected gradient descent on convex losses

With steps `D / (G √(t+1))`, the drift is paid for by the radius around
the comparator. The same pathwise inequality supports bounded gradients
and second-moment bounds in expectation.
-/

@[expose] public section

namespace LeanOptimization

open Finset

/-- Horizon-free schedule. The first step is `D / G`. -/
noncomputable def convexRate (D G : ℝ) (t : ℕ) : ℝ :=
  D / (G * Real.sqrt ((t : ℝ) + 1))

variable {T : ℕ} {D G : ℝ}

/-- The sum of step sizes uses `1 / √(t+1) ≤ 2(√(t+1) - √t)`. -/
theorem convex_budget (hD : 0 < D) (hG : 0 < G) (T : ℕ) :
    (∑ t ∈ range T, convexRate D G t / 2 * G ^ 2) ≤ G * D * Real.sqrt T := by
  let q (t : ℕ) := G * D * Real.sqrt t
  have step (t : ℕ) (_ : t ∈ range T) :
      convexRate D G t / 2 * G ^ 2 ≤ q (t+1) - q t := by
    have h : 1 / 2 ≤ (Real.sqrt ((t : ℝ) + 1) - Real.sqrt t) *
        Real.sqrt ((t : ℝ) + 1) := by
      linarith only [Real.sq_sqrt (show 0 ≤ (t : ℝ) by positivity),
        Real.sq_sqrt (show 0 ≤ (t : ℝ) + 1 by positivity),
        sq_nonneg (Real.sqrt ((t : ℝ) + 1) - Real.sqrt t)]
    simp only [convexRate, q, Nat.cast_succ]
    rw [← mul_sub]
    field_simp
    linarith only [h]
  have hs := sum_le_sum step
  rw [sum_range_sub q] at hs
  simpa [q] using hs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {x g : ℕ → E} {u : E} {f : ℕ → E → ℝ}

/-- Keep the squared norms until the oracle model is specified. -/
theorem IsProjectedRun.convex_observed (run : IsProjectedRun K T (convexRate D G) x g)
    (hK : Convex ℝ K) (hD : 0 < D) (hG : 0 < G) (hu : u ∈ K)
    (hd : ∀ t < T, ‖x t - u‖ ≤ D) :
    (∑ t ∈ range T, inner ℝ (g t) (x t - u)) ≤
      G * D * Real.sqrt T / 2 + ∑ t ∈ range T, convexRate D G t / 2 * ‖g t‖ ^ 2 := by
  let p (t : ℕ) := G * Real.sqrt t / (2 * D)
  have hp (t : ℕ) (_ : t ≤ T) : 0 ≤ p t := by unfold p; positivity
  have hscale : ∀ t < T, 2 * convexRate D G t * p (t+1) = 1 := by
    intro t _
    simp only [convexRate, p, Nat.cast_succ]
    field_simp
  have hs := run.weighted (w := fun _ => 1) (p := p) (μ := fun _ => 0)
    (r := fun t => inner ℝ (g t) (x t - u)) hK hu (fun _ _ => zero_le_one) hp
    hscale (fun _ _ => by simp)
  have hzero : p 0 = 0 := by simp [p]
  simp only [one_mul, hzero, zero_mul, zero_add, zero_div, sub_zero, sum_add_distrib] at hs
  refine ((le_add_of_nonneg_right
    (mul_nonneg (hp T le_rfl) (sq_nonneg _))).trans hs).trans (add_le_add ?_ le_rfl)
  calc
    _ ≤ ∑ t ∈ range T, (p (t+1) - p t) * D ^ 2 := by
      apply sum_le_sum
      intro t ht
      have hm : p t ≤ p (t+1) := by
        unfold p
        gcongr
        exact Nat.le_succ _
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hd t (mem_range.mp ht)) 2) (sub_nonneg.mpr hm)
    _ = _ := by
      rw [← sum_mul, sum_range_sub p, hzero, sub_zero]
      unfold p
      field_simp

/-- Convex regret against a fixed comparator with a radius bound only at
the plays. The loss functions may be chosen adaptively. -/
theorem IsProjectedRun.convex_regret_of_support (run : IsProjectedRun K T (convexRate D G) x g)
    (hK : Convex ℝ K) (hD : 0 < D) (hG : 0 < G) (hu : u ∈ K)
    (hd : ∀ t < T, ‖x t - u‖ ≤ D) (hg : ∀ t < T, ‖g t‖ ≤ G)
    (hsub : ∀ t < T, SupportsAt (f t) 0 (x t) (g t) u) :
    regret f x T u ≤ 3 / 2 * G * D * Real.sqrt T := by
  have hl (t : ℕ) (ht : t ∈ range T) :
      f t (x t) - f t u ≤ inner ℝ (g t) (x t - u) :=
    (hsub t (mem_range.mp ht)).linear_gap
  have hb : (∑ t ∈ range T, convexRate D G t / 2 * ‖g t‖ ^ 2) ≤ G * D * Real.sqrt T := by
    refine le_trans ?_ (convex_budget hD hG T)
    exact sum_le_sum fun t ht => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hg t (mem_range.mp ht)) 2)
      (by unfold convexRate; positivity)
  refine (sum_le_sum hl).trans ((run.convex_observed hK hD hG hu hd).trans ?_)
  linarith only [hb]

/-- Linear supports give the same bound without writing a zero curvature term. -/
theorem IsProjectedRun.convex_regret (run : IsProjectedRun K T (convexRate D G) x g)
    (hK : Convex ℝ K) (hD : 0 < D) (hG : 0 < G) (hu : u ∈ K)
    (hd : ∀ t < T, ‖x t - u‖ ≤ D) (hg : ∀ t < T, ‖g t‖ ≤ G)
    (hsub : ∀ t < T, f t (x t) + inner ℝ (g t) (u - x t) ≤ f t u) :
    regret f x T u ≤ 3 / 2 * G * D * Real.sqrt T :=
  run.convex_regret_of_support hK hD hG hu hd hg
    (fun t ht => supportsAt_zero.mpr (hsub t ht))

end LeanOptimization

module

public import LeanOptimization.FirstOrder.Projected
public import LeanOptimization.Potential

/-!
# Weighted regret with time-varying curvature

For weights `w t` and steps `η t` use the potential `p t * ‖x t - u‖ ^ 2`,
where `2 * η t * p (t+1) = w t`. Its initial coefficient is free.
The drift remaining after the sum is controlled either by curvature or
by a bound on the distance to a comparator. All estimates are pathwise.
-/

@[expose] public section

namespace LeanOptimization

open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {T : ℕ} {x g : ℕ → E} {u : E}
variable {η w p μ r : ℕ → ℝ}

/-- `r t` may be a loss difference, or a loss difference plus an oracle
error pairing. Only the quadratic model at the played point and one fixed
comparator is needed. The sum keeps the terminal potential, signed drift,
and the observed squared norms. -/
theorem IsProjectedRun.weighted (run : IsProjectedRun K T η x g)
    (hK : Convex ℝ K) (hu : u ∈ K)
    (hw : ∀ t < T, 0 ≤ w t) (hp : ∀ t ≤ T, 0 ≤ p t)
    (hscale : ∀ t < T, 2 * η t * p (t+1) = w t)
    (hm : ∀ t < T, r t + μ t / 2 * ‖x t - u‖ ^ 2 ≤ inner ℝ (g t) (x t - u)) :
    (∑ t ∈ range T, w t * r t) + p T * ‖x T - u‖ ^ 2 ≤
      p 0 * ‖x 0 - u‖ ^ 2 +
      ∑ t ∈ range T, ((p (t+1) - p t - w t * μ t / 2) * ‖x t - u‖ ^ 2 +
        w t * (η t / 2 * ‖g t‖ ^ 2)) := by
  apply potential_bound (V := fun t => p t * ‖x t - u‖ ^ 2)
  intro t ht
  have a := mul_le_mul_of_nonneg_left (run.step hK hu ht) (hp (t+1) ht)
  have b := mul_le_mul_of_nonneg_left (hm t ht) (hw t ht)
  rw [← hscale t ht] at b ⊢
  linarith only [a, b]

/-- Cancellation of the drift yields a diameter-free bound. -/
theorem IsProjectedRun.weighted_cancel (run : IsProjectedRun K T η x g)
    (hK : Convex ℝ K) (hu : u ∈ K) (hw : ∀ t < T, 0 ≤ w t)
    (hp : ∀ t ≤ T, 0 ≤ p t) (hp0 : p 0 = 0)
    (hscale : ∀ t < T, 2 * η t * p (t+1) = w t)
    (hcancel : ∀ t < T, p (t+1) - p t = w t * μ t / 2)
    (hm : ∀ t < T, r t + μ t / 2 * ‖x t - u‖ ^ 2 ≤ inner ℝ (g t) (x t - u)) :
    (∑ t ∈ range T, w t * r t) ≤
      ∑ t ∈ range T, w t * (η t / 2 * ‖g t‖ ^ 2) := by
  have hs := run.weighted hK hu hw hp hscale hm
  rw [hp0, zero_mul, zero_add] at hs
  refine ((le_add_of_nonneg_right
    (mul_nonneg (hp T le_rfl) (sq_nonneg _))).trans hs).trans ?_
  apply sum_le_sum
  intro t ht
  rw [hcancel t (mem_range.mp ht), sub_self, zero_mul, zero_add]

/-- Pass from a quadratic support inequality to the comparator form. -/
theorem gap_of_support {f : E → ℝ} {a v : E} {α : ℝ}
    (h : f a + inner ℝ v (u - a) + α / 2 * ‖u - a‖ ^ 2 ≤ f u) :
    f a - f u + α / 2 * ‖a - u‖ ^ 2 ≤ inner ℝ v (a - u) :=
  SupportsAt.gap h

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Taking the best fixed comparator needs no minimizer. -/
theorem regret_inf {f : ℕ → E → ℝ} {B : ℝ} (hne : K.Nonempty)
    (h : ∀ z ∈ K, ∑ t ∈ range T, (f t (x t) - f t z) ≤ B) :
    (∑ t ∈ range T, f t (x t)) - (⨅ z : K, ∑ t ∈ range T, f t z.val) ≤ B := by
  let _ : Nonempty K := hne.to_subtype
  apply sub_le_comm.mp
  apply le_ciInf
  intro z
  exact sub_le_comm.mp (by rw [← sum_sub_distrib]; exact h z z.property)

end LeanOptimization

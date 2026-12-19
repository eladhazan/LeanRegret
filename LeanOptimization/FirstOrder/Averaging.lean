module

public import LeanOptimization.FirstOrder.Strong
public import Mathlib.Analysis.Convex.Jensen

/-!
# From weighted regret to optimization error

The output uses the points at which gradients were queried. The new point
after the final update has zero weight. Keeping a scalar error in each
round lets deterministic and stochastic analyses share the same inequality.
-/

@[expose] public section

namespace LeanOptimization

open Finset

section Barycenter

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {K : Set E} {T : ℕ} {x : ℕ → E} {f : E → ℝ}

/-- Jensen's inequality expressed as a comparison with a fixed point.
The nonnegative weights may have any strictly positive total mass. -/
theorem centerMass_gap (hf : ConvexOn ℝ K f) {w : ℕ → ℝ}
    (hw : ∀ t < T, 0 ≤ w t) (hpos : 0 < ∑ t ∈ range T, w t)
    (hx : ∀ t < T, x t ∈ K) (u : E) :
    (∑ t ∈ range T, w t) * (f ((range T).centerMass w x) - f u) ≤
      ∑ t ∈ range T, w t * (f (x t) - f u) := by
  have hj := hf.map_centerMass_le (p := x) (fun t ht => hw t (mem_range.mp ht))
    hpos (fun t ht => hx t (mem_range.mp ht))
  simp only [centerMass, smul_eq_mul, Function.comp_apply] at hj
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  exact sub_le_sub ((le_inv_mul_iff₀ hpos).mp hj) le_rfl

end Barycenter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {T : ℕ} {x g : ℕ → E} {u : E} {f : E → ℝ} {α G : ℝ}

/-- The pre-update iterates receive weights 1 through T. -/
noncomputable def linearAverage (T : ℕ) (x : ℕ → E) : E :=
  (range T).centerMass (fun t => (t : ℝ) + 1) x

theorem linearWeightSum (T : ℕ) :
    (∑ t ∈ range T, ((t : ℝ) + 1)) = T * ((T : ℝ) + 1) / 2 := by
  induction T with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

/-- The center of mass agrees with the explicit normalized sum. -/
theorem linearAverage_eq_sum (T : ℕ) (x : ℕ → E) : linearAverage T x =
    ∑ t ∈ range T, (2 * ((t : ℝ) + 1) / ((T : ℝ) * (T + 1))) • x t := by
  rw [linearAverage, centerMass, linearWeightSum, smul_sum]
  apply sum_congr rfl
  intro i _
  rw [smul_smul]
  congr 1
  rw [inv_div, div_mul_eq_mul_div]

/-- A positive horizon guarantees that the returned point is feasible. -/
theorem linearAverage_mem (hK : Convex ℝ K) (hT : 0 < T)
    (hx : ∀ t < T, x t ∈ K) : linearAverage T x ∈ K := by
  apply hK.centerMass_mem (fun _ _ => by positivity)
  · rw [linearWeightSum]
    positivity
  · exact fun t ht => hx t (mem_range.mp ht)

/-- Pathwise convergence with an additive error. For a sampled direction,
take `e t` to be the oracle error paired with the displacement from `u`. -/
theorem IsProjectedRun.linearAverage_error (run : IsProjectedRun K T (linearRate α) x g)
    (hf : ConvexOn ℝ K f) (hα : 0 < α) (hT : 0 < T) (hu : u ∈ K)
    {e : ℕ → ℝ} (hm : ∀ t < T, f (x t) - f u + e t + α / 2 * ‖x t - u‖ ^ 2 ≤
      inner ℝ (g t) (x t - u)) :
    (T * ((T : ℝ) + 1) / 2) * (f (linearAverage T x) - f u) +
      (∑ t ∈ range T, ((t : ℝ) + 1) * e t) ≤ ∑ t ∈ range T, ‖g t‖ ^ 2 / α := by
  have hj := centerMass_gap hf (w := fun t => (t : ℝ) + 1) (T := T) (x := x)
    (fun _ _ => by positivity) (by rw [linearWeightSum]; positivity)
    (fun t ht => run.mem t ht.le) u
  rw [linearWeightSum] at hj
  refine (add_le_add hj le_rfl).trans ?_
  rw [← sum_add_distrib]
  simp only [← mul_add]
  exact run.linearWeights hf.1 hα hu (r := fun t => f (x t) - f u + e t) hm

/-- Normalize the weighted sum after bounding the sum of the squared
directions by `T * G ^ 2`. This is also the final step in the expected bound. -/
theorem linearAverage_rate {gap : ℝ} (hα : 0 < α) (hT : 0 < T)
    (h : (T * ((T : ℝ) + 1) / 2) * gap ≤ T * (G ^ 2 / α)) :
    gap ≤ 2 * G ^ 2 / (α * (T + 1)) := by
  apply le_of_mul_le_mul_left _ (show 0 < T * ((T : ℝ) + 1) / 2 by positivity)
  exact h.trans_eq (by field_simp)

/-- Strongly convex projected descent with a bound on the average squared
direction norm. No diameter bound is needed. -/
theorem IsProjectedRun.linearAverage_bound (run : IsProjectedRun K T (linearRate α) x g)
    (hf : ConvexOn ℝ K f) (hα : 0 < α) (hT : 0 < T) (hu : u ∈ K)
    (hm : ∀ t < T, f (x t) - f u + α / 2 * ‖x t - u‖ ^ 2 ≤ inner ℝ (g t) (x t - u))
    (hg : (∑ t ∈ range T, ‖g t‖ ^ 2) ≤ T * G ^ 2) :
    f (linearAverage T x) - f u ≤ 2 * G ^ 2 / (α * (T + 1)) := by
  apply linearAverage_rate hα hT
  have h := run.linearAverage_error hf hα hT hu (e := fun _ => 0)
    (by simpa only [add_zero] using hm)
  simp only [mul_zero, sum_const_zero, add_zero, ← sum_div] at h
  rw [← mul_div_assoc]
  exact h.trans (div_le_div_of_nonneg_right hg hα.le)

end LeanOptimization

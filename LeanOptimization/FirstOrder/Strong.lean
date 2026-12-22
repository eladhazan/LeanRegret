module

public import LeanOptimization.FirstOrder.Weighted
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Two choices of weights for strong convexity

Constant weights give logarithmic regret. Linear weights give a rate of
order `1/T` after averaging. In both cases the curvature absorbs the whole
change in the potential coefficient, even on unbounded feasible sets.
-/

@[expose] public section

namespace LeanOptimization

open Finset

/-- Step size for constant loss weights, starting at `1/α`. -/
noncomputable def strongRate (α : ℝ) (t : ℕ) : ℝ := 1 / (α * ((t : ℝ) + 1))

/-- Step size for loss weights `t+1`, also starting at `1/α`. -/
noncomputable def linearRate (α : ℝ) (t : ℕ) : ℝ := 2 / (α * ((t : ℝ) + 2))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {T : ℕ} {x g : ℕ → E} {u : E} {α G : ℝ}
variable {r : ℕ → ℝ} {f : ℕ → E → ℝ}

/-- The weighted estimate before averaging. The observed norms can be
bounded in expectation later. -/
theorem IsProjectedRun.linearWeights (run : IsProjectedRun K T (linearRate α) x g)
    (hK : Convex ℝ K) (hα : 0 < α) (hu : u ∈ K)
    (hm : ∀ t < T, r t + α / 2 * ‖x t - u‖ ^ 2 ≤ inner ℝ (g t) (x t - u)) :
    (∑ t ∈ range T, ((t : ℝ) + 1) * r t) ≤ ∑ t ∈ range T, ‖g t‖ ^ 2 / α := by
  let p (t : ℕ) := α / 4 * t * (t + 1)
  refine (run.weighted_cancel (p := p) (μ := fun _ => α) hK hu
    (fun _ _ => by positivity) (fun _ _ => by unfold p; positivity)
    (by simp [p]) ?_ ?_ hm).trans ?_
  · intro t _
    simp only [linearRate, p, Nat.cast_succ, add_assoc, one_add_one_eq_two]
    field_simp
    norm_num
  · intro t _
    simp only [p, Nat.cast_succ]
    ring
  · apply sum_le_sum
    intro t _
    unfold linearRate
    field_simp
    linarith only [sq_nonneg ‖g t‖]

/-- Strongly convex regret with the actual squared gradients. This is the
intermediate estimate used by OptML 4.4 and OCO 3.3. -/
theorem IsProjectedRun.strong_observed (run : IsProjectedRun K T (strongRate α) x g)
    (hK : Convex ℝ K) (hα : 0 < α) (hu : u ∈ K)
    (hsub : ∀ t < T, SupportsAt (f t) α (x t) (g t) u) :
    regret f x T u ≤
      ∑ t ∈ range T, ‖g t‖ ^ 2 / (2 * α * ((t : ℝ) + 1)) := by
  let p (t : ℕ) := α / 2 * t
  have hs := run.weighted_cancel (w := fun _ => 1) (p := p) (μ := fun _ => α)
    (r := fun t => f t (x t) - f t u) hK hu (fun _ _ => zero_le_one)
    (fun _ _ => by unfold p; positivity) (by simp [p])
    (by intro t _; simp only [strongRate, p, Nat.cast_succ]; field_simp)
    (by intro t _; simp only [p, Nat.cast_succ]; ring)
    (fun t ht => (hsub t ht).gap)
  simp only [one_mul] at hs
  apply hs.trans_eq
  exact sum_congr rfl fun _ _ => by unfold strongRate; field_simp

/-- Harmonic budget shared by strongly convex regret and projected epochs. -/
theorem sum_strongRate (hα : 0 < α) (T : ℕ) :
    (∑ t ∈ range T, strongRate α t) ≤ (1 + Real.log T) / α := by
  refine le_trans ?_ (div_le_div_of_nonneg_right (harmonic_le_one_add_log T) hα.le)
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, sum_div]
  simp only [Nat.cast_succ]
  apply le_of_eq
  apply sum_congr rfl
  intro t _
  unfold strongRate
  field_simp

theorem strong_budget (hα : 0 < α) (G : ℝ) (T : ℕ) :
    (∑ t ∈ range T, strongRate α t * G^2 / 2) ≤ G^2 / (2 * α) * (1 + Real.log T) := by
  rw [← sum_div, ← sum_mul]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sum_strongRate hα T) (sq_nonneg G)) (by positivity)).trans_eq ?_
  ring

omit [InnerProductSpace ℝ E] in
/-- A uniform gradient bound is only used in this final scalar estimate. -/
theorem observed_le_log (hα : 0 < α) (hg : ∀ t < T, ‖g t‖ ≤ G) :
    (∑ t ∈ range T, ‖g t‖ ^ 2 / (2 * α * ((t : ℝ) + 1))) ≤
      G ^ 2 / (2 * α) * (1 + Real.log T) := by
  refine le_trans ?_ (strong_budget hα G T)
  apply sum_le_sum
  intro t ht
  refine (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hg t (mem_range.mp ht)) 2) (by positivity)).trans_eq ?_
  unfold strongRate
  field_simp

/-- The logarithmic guarantee for a fixed comparator. -/
theorem IsProjectedRun.strong_regret (run : IsProjectedRun K T (strongRate α) x g)
    (hK : Convex ℝ K) (hα : 0 < α) (hu : u ∈ K) (hg : ∀ t < T, ‖g t‖ ≤ G)
    (hsub : ∀ t < T, SupportsAt (f t) α (x t) (g t) u) :
    regret f x T u ≤ G ^ 2 / (2 * α) * (1 + Real.log T) :=
  (run.strong_observed hK hα hu hsub).trans (observed_le_log hα hg)

end LeanOptimization

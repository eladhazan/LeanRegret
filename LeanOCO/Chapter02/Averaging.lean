module

meta import LeanOCO.BookAliases
public import LeanOCO.Chapter03.OGD
public import LeanOptimization.FirstOrder.Averaging

/-!
# Weighted averaging for strongly convex losses

Hazan, *Introduction to Online Convex Optimization*, Theorem 2.10.
We reuse the projected update of Chapter 3 with a single objective.
Lean index t denotes the book's iterate t + 1. The output averages the
first T plays, giving the last play T times the weight of the first.
-/

@[expose] public section

namespace LeanOCO.Chapter02

open Finset LeanOCO.Chapter03

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {T : ℕ} {x g : ℕ → E} {u : E} {α G : ℝ} {f : E → ℝ}

/-- The step size is 1/α on the first update. -/
noncomputable def averagingRate (α : ℝ) (t : ℕ) : ℝ :=
  LeanOptimization.linearRate α t

run_cmd LeanOCO.bookAliases `LeanOptimization.linearRate `LeanOCO.Chapter02.averagingRate [`_proof_1, `eq_1]

/-- The normalized weights of Theorem 2.10. -/
noncomputable def averagingWeight (T t : ℕ) : ℝ :=
  2 * ((t : ℝ) + 1) / ((T : ℝ) * (T + 1))

noncomputable def weightedAverage (T : ℕ) (x : ℕ → E) : E :=
  ∑ t ∈ range T, averagingWeight T t • x t

theorem averagingWeight_sum (hT : 0 < T) : ∑ t ∈ range T, averagingWeight T t = 1 := by
  unfold averagingWeight
  rw [← sum_div, ← mul_sum, LeanOptimization.linearWeightSum]
  field_simp

theorem weightedAverage_mem (hK : Convex ℝ K) (hT : 0 < T) (hx : ∀ t < T, x t ∈ K) :
    weightedAverage T x ∈ K :=
  hK.sum_mem (fun _ _ => by unfold averagingWeight; positivity) (averagingWeight_sum hT)
    (fun t ht => hx t (mem_range.mp ht))

/-- The coefficient of the squared distance at time t is proportional
to t(t+1). The initial potential is zero even when x₁ is arbitrary. -/
theorem weighted_descent_sum (run : IsOGDRun K T (averagingRate α) x g)
    (hK : Convex ℝ K) (hα : 0 < α) (hg : ∀ t < T, ‖g t‖ ≤ G) (hu : u ∈ K)
    (hsub : ∀ t < T, f (x t) + inner ℝ (g t) (u - x t) + α / 2 * ‖u - x t‖ ^ 2 ≤ f u) :
    (∑ t ∈ range T, ((t : ℝ) + 1) * (f (x t) - f u)) +
      α / 4 * T * (T + 1) * ‖x T - u‖ ^ 2 ≤ T * (G ^ 2 / α) := by
  let p (t : ℕ) := α / 4 * t * (t + 1)
  refine (run.projected.weighted (p := p) (μ := fun _ => α) hK hu
    (fun _ _ => by positivity) (fun _ _ => by unfold p; positivity) ?_
    (fun t ht => LeanOptimization.gap_of_support (hsub t ht))).trans ?_
  · intro t _
    simp only [averagingRate, LeanOptimization.linearRate, p, Nat.cast_succ, add_assoc, one_add_one_eq_two]
    field_simp
    norm_num
  · have hp0 : p 0 = 0 := by simp [p]
    rw [hp0, zero_mul, zero_add]
    calc
      _ ≤ ∑ _t ∈ range T, G ^ 2 / α := by
        refine sum_le_sum fun t ht => ?_
        have he : p (t + 1) - p t - ((t : ℝ) + 1) * α / 2 = 0 := by
          simp only [p, Nat.cast_succ]
          ring
        rw [he, zero_mul, zero_add]
        unfold averagingRate LeanOptimization.linearRate
        field_simp
        have hg2 := pow_le_pow_left₀ (norm_nonneg _) (hg t (mem_range.mp ht)) 2
        linarith only [sq_nonneg G, mul_le_mul_of_nonneg_left hg2
          (show 0 ≤ (t : ℝ) + 1 by positivity)]
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

/-- Theorem 2.10, specialized to any feasible comparator. No smoothness
or diameter bound is required. -/
theorem weighted_descent_bound (run : IsOGDRun K T (averagingRate α) x g)
    (hf : ConvexOn ℝ K f) (hα : 0 < α) (hT : 0 < T) (hg : ∀ t < T, ‖g t‖ ≤ G)
    (hu : u ∈ K)
    (hsub : ∀ t < T, f (x t) + inner ℝ (g t) (u - x t) + α / 2 * ‖u - x t‖ ^ 2 ≤ f u) :
    f (weightedAverage T x) - f u ≤ 2 * G ^ 2 / (α * (T + 1)) := by
  have heq : LeanOptimization.linearAverage T x = weightedAverage T x :=
    LeanOptimization.linearAverage_eq_sum T x
  rw [← heq]
  apply run.projected.linearAverage_bound hf hα hT hu
    (fun t ht => LeanOptimization.gap_of_support (hsub t ht))
  calc
    _ ≤ ∑ _t ∈ range T, G ^ 2 := sum_le_sum fun t ht =>
      pow_le_pow_left₀ (norm_nonneg _) (hg t (mem_range.mp ht)) 2
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

/-- Algorithm 4 followed by the weighted output in Theorem 2.10. -/
noncomputable def weightedGD [CompleteSpace E] {x₀ : E} (h₀ : x₀ ∈ K) (hcl : IsClosed K)
    (hK : Convex ℝ K) (grad : E → E) (α : ℝ) (T : ℕ) : E :=
  weightedAverage T (ogd (projection ⟨x₀, h₀⟩ hcl hK) x₀ (averagingRate α) (fun _ => grad))

/-- The recursive output is feasible and satisfies the bound for all
comparators simultaneously, including any minimizer. -/
theorem weightedGD_spec [CompleteSpace E] {x₀ : E} (h₀ : x₀ ∈ K) (hcl : IsClosed K)
    (hf : ConvexOn ℝ K f) (hα : 0 < α) (hT : 0 < T) {grad : E → E}
    (hg : ∀ z ∈ K, ‖grad z‖ ≤ G)
    (hsub : ∀ z ∈ K, ∀ w ∈ K, f z + inner ℝ (grad z) (w - z) + α / 2 * ‖w - z‖ ^ 2 ≤ f w) :
    weightedGD h₀ hcl hf.1 grad α T ∈ K ∧
    ∀ u ∈ K, f (weightedGD h₀ hcl hf.1 grad α T) - f u ≤ 2 * G ^ 2 / (α * (T + 1)) := by
  have run := ogd_isRun (projection_spec ⟨x₀, h₀⟩ hcl hf.1) h₀ T (averagingRate α) (fun _ => grad)
  refine ⟨weightedAverage_mem hf.1 hT (fun t ht => run.mem t ht.le), fun u hu => ?_⟩
  exact weighted_descent_bound run hf hα hT (fun t ht => hg _ (run.mem t ht.le)) hu
    (fun t ht => hsub _ (run.mem t ht.le) u hu)

end LeanOCO.Chapter02

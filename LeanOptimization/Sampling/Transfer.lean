module

public import LeanOptimization.Sampling.Fresh

/-!
# Expected potential inequalities on finite sampling trees

Fresh sampling eliminates the linear error against any predictable vector.
The quadratic error contributes exactly the variance of the component
differences. Both weights may depend on the round.
-/

@[expose] public section

namespace LeanOptimization.Sampling

open Finset VarianceReduction

variable {ι E : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : ℕ} {g : ι → E → E} {grad : E → E}
    {x c z d : (Fin T → ι) → ℕ → E}

theorem transfer (hg : IsMean Set.univ g grad) (hx : Predictable x)
    (hc : Predictable c) (hz : Predictable z)
    (hd : ∀ w, ∀ j : Fin T, d w j = estimate g grad (c w j) (x w j) (w j))
    (u : E) {a b : ℕ → ℝ} {F : (Fin T → ι) → ℝ} {B : ℝ}
    (path : ∀ w, F w ≤ B + ∑ t ∈ range T,
      (a t * inner ℝ (grad (x w t) - d w t) (z w t - u) +
        b t * ‖grad (x w t) - d w t‖ ^ 2)) :
    avg F ≤ B + ∑ t ∈ range T, b t * avg (fun w => residual g grad (c w t) (x w t)) := by
  refine (avg_mono path).trans_eq ?_
  rw [avg_add, avg_const, avg_sum]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨zero, variance⟩ := moments hg hx hc hz hd u t (mem_range.mp ht)
  rw [avg_add, avg_mul, avg_mul, zero, mul_zero, zero_add, variance]

/-- If components differ only by constant offsets, then even an old
anchor removes all sampling error. -/
theorem residual_zero (hg : IsMean Set.univ g grad)
    (h : ∀ i a b, g i b - g i a = grad b - grad a) (a b : E) :
    residual g grad a b = 0 := by
  simp [residual_eq hg, estimate, h]

end LeanOptimization.Sampling

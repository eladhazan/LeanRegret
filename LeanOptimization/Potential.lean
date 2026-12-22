module

public import LeanOptimization.FirstOrder.Models

/-! # Summing a potential inequality with a signed remainder -/

@[expose] public section

namespace LeanOptimization
open Finset

/-- Sum one-step bounds without discarding the terminal potential. Both the
loss and the remainder may have either sign. Any change of metric is charged
at the current play in the one-step estimate. -/
theorem potential_bound {T : ℕ} {loss V cost : ℕ → ℝ}
    (step : ∀ t < T, loss t ≤ V t - V (t+1) + cost t) :
    (∑ t ∈ range T, loss t) + V T ≤ V 0 + ∑ t ∈ range T, cost t := by
  have h := sum_le_sum (s := range T) fun t ht => step t (mem_range.mp ht)
  rw [sum_add_distrib, sum_range_sub' V] at h
  linarith only [h]

end LeanOptimization

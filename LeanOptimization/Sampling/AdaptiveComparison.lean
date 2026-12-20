module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Comparing forecasts under adaptive observations

The coordinates of a forecast can come from different observation laws.
To bound their sum of squares, compare each coordinate with a second
moment under a common reference transition. The state can include the
entire history. Only the *sum* of the one-step errors needs a uniform
bound over states.
-/

@[expose] public section

namespace LeanOptimization.Sampling

open Finset MeasureTheory

variable {ι S Ω : Type*} [Fintype ι] [MeasurableSpace S] [MeasurableSpace Ω]

/-- Suppose each squared forecast for `r+1` observations is at most the
reference expectation of its square for `r` observations, plus a local
error. The initial bound on the sum of squares then grows by at most the
sum of the round budgets. The reference update may depend on the current
state and the number of observations remaining, but is shared by all
coordinates. Integrability follows from the inductive bound. -/
theorem sum_sq_forecast_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (update : ℕ → S → Ω → S) (F : ι → ℕ → S → ℝ)
    (cost : ι → ℕ → S → ℝ) (budget : ℕ → ℝ) {B : ℝ}
    (hu : ∀ r s, Measurable (update r s))
    (hf : ∀ i r, Measurable (F i r))
    (init : ∀ s, ∑ i, F i 0 s ^ 2 ≤ B)
    (step : ∀ i r s, F i (r+1) s ^ 2 ≤
      (∫ z, F i r (update r s z) ^ 2 ∂μ) + cost i r s)
    (total : ∀ r s, ∑ i, cost i r s ≤ budget r) (n : ℕ) (s : S) :
    ∑ i, F i n s ^ 2 ≤ B + ∑ r ∈ range n, budget r := by
  induction n generalizing s with
  | zero => simpa using init s
  | succ r ih =>
    let g := fun i z => F i r (update r s z) ^ 2
    have hi (i : ι) : Integrable (g i) μ := by
      apply (integrable_const (B + ∑ k ∈ range r, budget k)).mono'
        (((hf i r).comp (hu r s)).pow_const 2).aestronglyMeasurable
      exact Filter.Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (single_le_sum (f := fun j => F j r (update r s z) ^ 2)
          (fun j _ => sq_nonneg _) (mem_univ i)).trans (ih _)
    have hs : (∫ z, ∑ i, g i z ∂μ) ≤ ∫ _ : Ω, B + ∑ k ∈ range r, budget k ∂μ :=
      integral_mono (integrable_finsetSum _ (fun i _ => hi i)) (integrable_const _)
        (fun z => ih (update r s z))
    rw [integral_const, probReal_univ, one_smul, integral_finsetSum _ (fun i _ => hi i)] at hs
    refine (sum_le_sum (fun i _ => step i r s)).trans ?_
    rw [sum_add_distrib, sum_range_succ, ← add_assoc]
    exact add_le_add hs (total r s)

end LeanOptimization.Sampling

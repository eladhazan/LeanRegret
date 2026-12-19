module

public import LeanOptimization.FirstOrder.Averaging
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Strongly convex stochastic projected descent

The chosen comparator is fixed before sampling. The proof integrates the
weighted bound after summing over rounds, so only scalar integrability is
needed. In particular the second moment bound may hold on average over time.
-/

@[expose] public section

namespace LeanOptimization

open Finset MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {K : Set E} {T : ℕ} {u : E} {f : E → ℝ} {α G : ℝ}
variable {x g d : Ω → ℕ → E}

/-- Expected error for steps `2 / (α * (t + 2))` in zero-based indexing.

The reference direction `d ω t` supports the quadratic lower model at the
actual query `x ω t`. The update uses the sampled direction `g ω t`.
Unbiasedness is needed only after pairing their difference with `x ω t - u`.
Samples may be dependent and their norms need no almost sure bound. -/
theorem linearAverage_expected_bound
    (run : ∀ᵐ ω ∂P, IsProjectedRun K T (linearRate α) (x ω) (g ω))
    (hf : ConvexOn ℝ K f) (hα : 0 < α) (hT : 0 < T) (hu : u ∈ K)
    (hm : ∀ᵐ ω ∂P, ∀ t < T,
      f (x ω t) - f u + α / 2 * ‖x ω t - u‖ ^ 2 ≤ inner ℝ (d ω t) (x ω t - u))
    (hi : Integrable (fun ω => f (linearAverage T (x ω))) P)
    (he : ∀ t < T, Integrable (fun ω => inner ℝ (g ω t - d ω t) (x ω t - u)) P)
    (hz : ∀ t < T, (∫ ω, inner ℝ (g ω t - d ω t) (x ω t - u) ∂P) = 0)
    (hs : ∀ t < T, Integrable (fun ω => ‖g ω t‖ ^ 2) P)
    (hg : (∑ t ∈ range T, ∫ ω, ‖g ω t‖ ^ 2 ∂P) ≤ T * G ^ 2) :
    (∫ ω, f (linearAverage T (x ω)) ∂P) - f u ≤ 2 * G ^ 2 / (α * (T + 1)) := by
  let mass := T * ((T : ℝ) + 1) / 2
  let gap := fun ω => mass * (f (linearAverage T (x ω)) - f u)
  let noise := fun (t : ℕ) ω => ((t : ℝ) + 1) * inner ℝ (g ω t - d ω t) (x ω t - u)
  let energy := fun t ω => ‖g ω t‖ ^ 2
  have path : ∀ᵐ ω ∂P, gap ω + (∑ t ∈ range T, noise t ω) ≤
      (∑ t ∈ range T, energy t ω) / α := by
    filter_upwards [run, hm] with ω hr hmodel
    rw [sum_div]
    apply hr.linearAverage_error hf hα hT hu
      (e := fun t => inner ℝ (g ω t - d ω t) (x ω t - u))
    intro t ht
    rw [inner_sub_left]
    linarith only [hmodel t ht]
  have ig : Integrable gap P := (hi.sub (integrable_const (f u))).const_mul mass
  have inoise (t) (ht : t ∈ range T) : Integrable (noise t) P :=
    (he t (mem_range.mp ht)).const_mul _
  have ien (t) (ht : t ∈ range T) : Integrable (energy t) P := hs t (mem_range.mp ht)
  have e0 : (∫ ω, ∑ t ∈ range T, noise t ω ∂P) = 0 := by
    rw [integral_finsetSum _ inoise]
    apply sum_eq_zero
    intro t ht
    unfold noise
    rw [integral_const_mul, hz t (mem_range.mp ht), mul_zero]
  have comparison := integral_mono_ae (ig.add (integrable_finsetSum _ inoise))
    ((integrable_finsetSum _ ien).div_const α) path
  simp only [Pi.add_apply] at comparison
  rw [integral_add ig (integrable_finsetSum _ inoise), e0, add_zero, integral_div,
    integral_finsetSum _ ien] at comparison
  unfold gap at comparison
  rw [integral_const_mul, integral_sub hi (integrable_const (f u)),
    integral_const, probReal_univ, one_smul] at comparison
  apply linearAverage_rate hα hT
  rw [← mul_div_assoc]
  exact comparison.trans (div_le_div_of_nonneg_right hg hα.le)

end LeanOptimization

module

public import LeanOptimization.Acceleration.Fast

/-!
# Stochastic acceleration under a variance budget

The accelerated potential gives a weighted cost for each sampled direction.
Integrability and centering are imposed on scalar observables. In particular,
centering at a primal query alone need not justify centering at the dual state.
-/

@[expose] public section

namespace LeanOptimization.Acceleration

open Finset MeasureTheory

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {f : E → ℝ} {g : E → E} {L : ℝ} {u z₀ : E} {T : ℕ}
variable {x y z d : Ω → ℕ → E} {v : ℕ → ℝ}

/-- With a centered pairing against the dual displacement, the remaining
noise budget is a weighted sum of second moments. -/
theorem expected
    (run : ∀ᵐ ω ∂P, IsFastRun L T (x ω) (y ω) (z ω) (d ω))
    (init : ∀ᵐ ω ∂P, z ω 0 = z₀) (hL : 0 < L) (hT : 0 < T) (hm : ∀ a, f u ≤ f a)
    (hc : ∀ a b, f a + inner ℝ (g a) (b - a) ≤ f b)
    (hs : ∀ a b, f b ≤ f a + inner ℝ (g a) (b - a) + L / 4 * ‖b - a‖ ^ 2)
    (hout : Integrable (fun ω => f (y ω T)) P)
    (hi : ∀ t < T, Integrable (fun ω => inner ℝ (g (x ω t) - d ω t) (z ω t - u)) P)
    (hz : ∀ t < T, (∫ ω, inner ℝ (g (x ω t) - d ω t) (z ω t - u) ∂P) = 0)
    (hi₂ : ∀ t < T, Integrable (fun ω => ‖g (x ω t) - d ω t‖ ^ 2) P)
    (hv : ∀ t < T, (∫ ω, ‖g (x ω t) - d ω t‖ ^ 2 ∂P) ≤ v t) :
    ((T : ℝ) + 1) ^ 2 * ((∫ ω, f (y ω T) ∂P) - f u) ≤
      2 * L * ‖z₀ - u‖ ^ 2 + ∑ t ∈ range T, ((t : ℝ) + 2) ^ 2 / L * v t := by
  let cost := fun (t : ℕ) (ω : Ω) =>
    2 * ((t : ℝ) + 2) * inner ℝ (g (x ω t) - d ω t) (z ω t - u) +
      ((t : ℝ) + 2) ^ 2 / L * ‖g (x ω t) - d ω t‖ ^ 2
  have hcst (t : ℕ) (ht : t ∈ range T) : Integrable (cost t) P :=
    ((hi t (mem_range.mp ht)).const_mul _).add ((hi₂ t (mem_range.mp ht)).const_mul _)
  have isum := integrable_finsetSum _ hcst
  have h := integral_mono_ae ((hout.sub (integrable_const (f u))).const_mul (((T : ℝ) + 1) ^ 2))
    ((integrable_const (2 * L * ‖z₀ - u‖ ^ 2)).add isum) (by
      filter_upwards [run, init] with ω r hω
      have he := r.inexact hL hT hm hc hs
      rw [hω] at he
      exact he)
  simp only [Pi.sub_apply, Pi.add_apply] at h
  rw [integral_add (integrable_const _) isum, integral_finsetSum _ hcst,
    integral_const_mul, integral_sub hout (integrable_const _)] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  refine h.trans (add_le_add le_rfl (sum_le_sum ?_))
  intro t ht
  have hlt := mem_range.mp ht
  unfold cost
  rw [integral_add ((hi t hlt).const_mul _) ((hi₂ t hlt).const_mul _),
    integral_const_mul, integral_const_mul, hz t hlt, mul_zero, zero_add]
  exact mul_le_mul_of_nonneg_left (hv t hlt) (by positivity)

end LeanOptimization.Acceleration

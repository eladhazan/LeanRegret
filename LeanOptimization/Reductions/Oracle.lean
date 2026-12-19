module

public import LeanOptimization.FirstOrder.Averaging
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# From regret to stochastic convex optimization

The learner supplies a pathwise bound `B ω` on its linearized regret.
The oracle supplies a scalar bound on the expected cumulative error
paired with the displacement from a fixed comparator. Both may depend
on the realized gradients. No law on the space of decisions is required.
-/

@[expose] public section

namespace LeanOptimization.Oracle

open MeasureTheory Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {K : Set E} {f : E → ℝ} {u : E} {T : ℕ}

/-- Deterministic conversion with arbitrary scores and errors.
The input comparison is only required at the actual decisions. -/
theorem pathwise {x : ℕ → E} {w score err : ℕ → ℝ} {B : ℝ}
    (hf : ConvexOn ℝ K f) (hw : ∀ t < T, 0 ≤ w t) (hw' : 0 < ∑ t ∈ range T, w t)
    (hx : ∀ t < T, x t ∈ K)
    (hm : ∀ t < T, f (x t) - f u + err t ≤ score t)
    (hr : ∑ t ∈ range T, w t * score t ≤ B) :
    (∑ t ∈ range T, w t) * (f ((range T).centerMass w x) - f u) +
      (∑ t ∈ range T, w t * err t) ≤ B := by
  refine (add_le_add (centerMass_gap hf hw hw' hx u) le_rfl).trans ?_
  rw [← sum_add_distrib]
  refine (sum_le_sum ?_).trans hr
  intro t ht
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (hm t (mem_range.mp ht)) (hw t (mem_range.mp ht))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {x : Ω → ℕ → E} {B : Ω → ℝ} {score err : Ω → ℕ → ℝ}

/-- Regret-to-convergence with random weights of fixed total mass `m`.
The bias hypothesis concerns the **weighted** cumulative error. This
permits predictable weights when a suitable conditional model is given
and accounts explicitly for a failure of centering. -/
theorem expected {w : Ω → ℕ → ℝ} {m bias : ℝ}
    (hf : ConvexOn ℝ K f) (hm : 0 < m)
    (hw : ∀ᵐ ω ∂P, (∀ t < T, 0 ≤ w ω t) ∧ (∑ t ∈ range T, w ω t) = m)
    (hx : ∀ᵐ ω ∂P, ∀ t < T, x ω t ∈ K)
    (hmodel : ∀ᵐ ω ∂P, ∀ t < T, f (x ω t) - f u + err ω t ≤ score ω t)
    (hr : ∀ᵐ ω ∂P, ∑ t ∈ range T, w ω t * score ω t ≤ B ω)
    (hi : Integrable (fun ω => f ((range T).centerMass (w ω) (x ω))) P)
    (he : Integrable (fun ω => ∑ t ∈ range T, w ω t * err ω t) P)
    (hb : Integrable B P)
    (hbias : -bias ≤ ∫ ω, ∑ t ∈ range T, w ω t * err ω t ∂P) :
    (∫ ω, f ((range T).centerMass (w ω) (x ω)) ∂P) - f u ≤
      ((∫ ω, B ω ∂P) + bias) / m := by
  have h := integral_mono_ae (((hi.sub (integrable_const (f u))).const_mul m).add he) hb
    (by
      filter_upwards [hw, hx, hmodel, hr] with ω hw' hx' hmodel' hr'
      have q := pathwise hf hw'.1 (hw'.2.symm ▸ hm) hx' hmodel' hr'
      rw [hw'.2] at q
      exact q)
  simp only [Pi.add_apply] at h
  rw [integral_add ((hi.sub (integrable_const (f u))).const_mul m) he, integral_const_mul] at h
  simp only [Pi.sub_apply] at h
  rw [integral_sub hi (integrable_const (f u)), integral_const, probReal_univ, one_smul] at h
  rw [le_div_iff₀ hm]
  linarith only [h, hbias]

/-- With a centered scalar error, every expected pathwise budget transfers
to the uniform average without replacing it by a worst-case constant. -/
theorem uniform (hf : ConvexOn ℝ K f) (hT : 0 < T)
    (hx : ∀ᵐ ω ∂P, ∀ t < T, x ω t ∈ K)
    (hmodel : ∀ᵐ ω ∂P, ∀ t < T, f (x ω t) - f u + err ω t ≤ score ω t)
    (hr : ∀ᵐ ω ∂P, ∑ t ∈ range T, score ω t ≤ B ω)
    (hi : Integrable (fun ω => f ((T : ℝ)⁻¹ • ∑ t ∈ range T, x ω t)) P)
    (he : ∀ t < T, Integrable (fun ω => err ω t) P)
    (hz : ∀ t < T, (∫ ω, err ω t ∂P) = 0) (hb : Integrable B P) :
    (∫ ω, f ((T : ℝ)⁻¹ • ∑ t ∈ range T, x ω t) ∂P) - f u ≤ (∫ ω, B ω ∂P) / T := by
  have he' (t : ℕ) (ht : t ∈ range T) := he t (mem_range.mp ht)
  have h0 : (∫ ω, ∑ t ∈ range T, err ω t ∂P) = 0 := by
    rw [integral_finsetSum _ he']
    exact sum_eq_zero fun t ht => hz t (mem_range.mp ht)
  have h := expected (w := fun _ _ => 1) (m := T) (bias := 0) hf (by positivity)
    (by simp) hx hmodel (by simpa using hr) (by simpa [centerMass] using hi)
    (by simpa using integrable_finsetSum _ he') hb (by simp [h0])
  simpa [centerMass] using h

end LeanOptimization.Oracle

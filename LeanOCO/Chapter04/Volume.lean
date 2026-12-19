module

public import LeanOCO.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Volume comparison for the exponentially weighted online optimizer

Hazan, *Introduction to Online Convex Optimization*, §4.3, Theorem 4.4.
Contract the feasible region toward a comparator. The contracted region
keeps a fraction δ^d of the initial volume in dimension d. A pointwise
lower bound on this region therefore controls the full weight integral.
-/

@[expose] public section

namespace LeanOCO.Chapter04

open MeasureTheory
open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure] {K : Set E} {u : E} {H : E → ℝ} {δ c : ℝ}

/-- The volume formula for the translated and rescaled feasible region. -/
theorem ewoo_volume (K : Set E) (u : E) (hδ : 0 < δ) :
    μ.real ((fun x => (1 - δ) • u + δ • x) '' K) =
      μ.real K * δ ^ Module.finrank ℝ E := by
  have he : (fun x => (1 - δ) • u + δ • x) '' K =
      (fun z => (1 - δ) • u + z) '' (δ • K) := by
    rw [← Set.image_smul, Set.image_image]
  rw [he, measureReal_def, Set.image_add_left, measure_preimage_add,
    Measure.addHaar_smul_of_nonneg μ hδ.le, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    measureReal_def, mul_comm]

/-- Lower bound the weight of the whole domain using a pointwise estimate
on its contraction. The same formula works for all additive Haar measures. -/
theorem ewoo_integral_lower (hc : IsCompact K) (hK : Convex ℝ K) (hu : u ∈ K)
    (hH : ContinuousOn H K) (hpos : ∀ x ∈ K, 0 ≤ H x) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hl : ∀ x ∈ K, c ≤ H ((1 - δ) • u + δ • x)) :
    μ.real K * δ ^ Module.finrank ℝ E * c ≤ ∫ x in K, H x ∂μ := by
  let S := (fun x => (1 - δ) • u + δ • x) '' K
  have hs : IsCompact S := hc.image (continuous_const.add (continuous_const.smul continuous_id))
  have hsub : S ⊆ K := by
    rintro _ ⟨x, hx, rfl⟩
    exact hK hu hx (sub_nonneg.mpr hδ') hδ.le (by ring)
  have hlo : ∀ x ∈ S, c ≤ H x := by
    rintro _ ⟨x, hx, rfl⟩
    exact hl x hx
  have hi : IntegrableOn H K μ := hH.integrableOn_compact hc
  rw [← ewoo_volume μ K u hδ, mul_comm _ c]
  refine (setIntegral_ge_of_const_le_real hs.measurableSet hs.measure_lt_top.ne hlo
    (hi.mono_set hsub)).trans ?_
  exact setIntegral_mono_set hi (ae_restrict_of_forall_mem hc.measurableSet hpos)
    (Filter.Eventually.of_forall fun _ hx => hsub hx)

end LeanOCO.Chapter04

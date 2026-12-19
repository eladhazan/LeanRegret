module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Weighted barycenters for Algorithm 11

Hazan, *Introduction to Online Convex Optimization*, §4.3.
A finite positive mass on a compact convex domain defines a feasible
barycenter. Jensen's inequality for that barycenter is the one-round
comparison used in (4.1).
-/

@[expose] public section

namespace LeanOCO.Chapter04

open MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- The exponentially weighted optimizer uses this normalized first moment. -/
noncomputable def weightedMean (μ : Measure E) (K : Set E) (w : E → ℝ) : E :=
  (∫ x in K, w x ∂μ)⁻¹ • ∫ x in K, w x • x ∂μ

variable [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
  {K : Set E} {w h : E → ℝ}

omit [NormedSpace ℝ E] in
/-- The denominator of the barycenter is positive. -/
theorem weight_mass_pos (hK : IsCompact K) (hm : 0 < μ.real K)
    (hw : ContinuousOn w K) (hp : ∀ x ∈ K, 0 < w x) :
    0 < ∫ x in K, w x ∂μ := by
  have hn : 0 ≤ᵐ[μ.restrict K] w :=
    (ae_restrict_mem hK.measurableSet).mono fun x hx => (hp x hx).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hn (hw.integrableOn_compact hK)]
  have he : Function.support w ∩ K = K :=
    Set.inter_eq_right.mpr fun x hx => (hp x hx).ne'
  rw [he]
  exact (ENNReal.toReal_pos_iff.mp hm).1

private noncomputable def weightedMeasure (μ : Measure E) (K : Set E) (w : E → ℝ) : Measure E :=
  (μ.restrict K).withDensity (fun x => ENNReal.ofReal (w x))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] in
private theorem weighted_integrable (hK : IsCompact K)
    (hw : ContinuousOn w K) (hp : ∀ x ∈ K, 0 < w x)
    {f : E → F} (hf : ContinuousOn f K) :
    Integrable f (weightedMeasure μ K w) := by
  apply (integrable_withDensity_iff_integrable_smul₀'
    (hw.aemeasurable hK.measurableSet).ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mpr
  have hi : IntegrableOn (fun x => w x • f x) K μ := (hw.smul hf).integrableOn_compact hK
  apply Integrable.congr hi
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  rw [ENNReal.toReal_ofReal (hp x hx).le]

omit [IsFiniteMeasureOnCompacts μ] [NormedSpace ℝ E] in
private theorem weighted_integral (hK : IsCompact K)
    (hw : ContinuousOn w K) (hp : ∀ x ∈ K, 0 < w x) (f : E → F) :
    (∫ x, f x ∂weightedMeasure μ K w) = ∫ x in K, w x • f x ∂μ := by
  unfold weightedMeasure
  rw [integral_withDensity_eq_integral_toReal_smul₀
    (hw.aemeasurable hK.measurableSet).ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  rw [ENNReal.toReal_ofReal (hp x hx).le]

variable [FiniteDimensional ℝ E]

/-- Both feasibility and the Jensen estimate follow from averaging
the graph of h in its closed convex hypograph. -/
theorem weightedMean_spec (hK : IsCompact K) (hm : 0 < μ.real K)
    (hw : ContinuousOn w K) (hp : ∀ x ∈ K, 0 < w x)
    (hh : ContinuousOn h K) (hc : ConcaveOn ℝ K h) :
    weightedMean μ K w ∈ K ∧
      (∫ x in K, w x * h x ∂μ) ≤ (∫ x in K, w x ∂μ) * h (weightedMean μ K w) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let ν := weightedMeasure μ K w
  have hmass := weight_mass_pos hK hm hw hp
  have htot : ν.real Set.univ = ∫ x in K, w x ∂μ := by
    simpa [integral_const, ν] using
      weighted_integral (μ := μ) hK hw hp (fun _ => (1 : ℝ))
  have : IsFiniteMeasure ν :=
    (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).mp
      (weighted_integrable hK hw hp continuousOn_const)
  have : NeZero ν := by
    refine ⟨fun hz => hmass.ne ?_⟩
    rw [← htot, hz]
    simp
  have hmem : ∀ᵐ x ∂ν, x ∈ K :=
    ae_mono' (withDensity_absolutelyContinuous _ _) (ae_restrict_mem hK.measurableSet)
  have hi : Integrable (fun x : E => x) ν := weighted_integrable hK hw hp continuousOn_id
  have hj : Integrable h ν := weighted_integrable hK hw hp hh
  have hjensen := hc.average_mem_hypograph hh hK.isClosed hmem hi hj
  change (⨍ x, x ∂ν) ∈ K ∧ (⨍ x, h x ∂ν) ≤ h (⨍ x, x ∂ν) at hjensen
  rw [average_eq, average_eq, htot, show ν = weightedMeasure μ K w from rfl,
    weighted_integral hK hw hp, weighted_integral hK hw hp] at hjensen
  refine ⟨hjensen.1, ?_⟩
  rw [← inv_mul_le_iff₀ hmass]
  exact hjensen.2

theorem weightedMean_mem (hK : IsCompact K) (hconv : Convex ℝ K) (hm : 0 < μ.real K)
    (hw : ContinuousOn w K) (hp : ∀ x ∈ K, 0 < w x) : weightedMean μ K w ∈ K :=
  (weightedMean_spec hK hm hw hp continuousOn_const (concaveOn_const (0 : ℝ) hconv)).1

theorem weightedMean_jensen (hK : IsCompact K) (hm : 0 < μ.real K)
    (hw : ContinuousOn w K) (hp : ∀ x ∈ K, 0 < w x)
    (hh : ContinuousOn h K) (hc : ConcaveOn ℝ K h) :
    (∫ x in K, w x * h x ∂μ) ≤ (∫ x in K, w x ∂μ) * h (weightedMean μ K w) :=
  (weightedMean_spec hK hm hw hp hh hc).2

end LeanOCO.Chapter04

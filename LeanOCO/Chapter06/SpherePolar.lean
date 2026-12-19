module

public import LeanOCO.Chapter02.UnitBall
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Polar decomposition of a translated ball

For a center h with ‖h‖ < δ, every ray through zero intersects the ball
in a segment. We express its endpoint explicitly and integrate in radius
before integrating over directions with Mathlib's surface measure.
-/

@[expose] public section

noncomputable section

namespace LeanOCO.Chapter06

open MeasureTheory Metric Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure] {δ : ℝ} {f : E → ℝ}
local notation "UnitS" => sphere (0 : E) 1
local notation "dim" => Module.finrank ℝ

/-- The probability law of a uniform direction. Haar measure supplies
the usual surface measure via the polar-coordinate decomposition. -/
def uniformSphere : Measure (sphere (0 : E) 1) :=
  (μ.toSphere univ)⁻¹ • μ.toSphere

instance uniformSphere_probability : IsProbabilityMeasure (uniformSphere μ) := by
  refine ⟨?_⟩
  have hn : μ.toSphere univ ≠ 0 := by
    rw [Ne, Measure.measure_univ_eq_zero]
    exact μ.toSphere_ne_zero
  rw [uniformSphere, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hn
    (measure_ne_top μ.toSphere _)]

namespace Polar

/-- A ray in direction u exits the δ-ball around h at this radius. -/
def exitRadius (δ : ℝ) (h : E) (u : UnitS) : ℝ :=
  inner ℝ (u : E) h + Real.sqrt (δ ^ 2 + inner ℝ (u : E) h ^ 2 - ‖h‖ ^ 2)

variable {h : E}

omit [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
private theorem root_gt (hh : ‖h‖ < δ) (u : UnitS) :
    |inner ℝ (u : E) h| < Real.sqrt (δ ^ 2 + inner ℝ (u : E) h ^ 2 - ‖h‖ ^ 2) := by
  apply Real.lt_sqrt_of_sq_lt
  rw [sq_abs]
  nlinarith [norm_nonneg h]

omit [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem radius_pos (hh : ‖h‖ < δ) (u : UnitS) : 0 < exitRadius δ h u := by
  unfold exitRadius
  linarith only [root_gt hh u, neg_le_abs (inner ℝ (u : E) h)]

omit [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
private theorem dist_sq (u : UnitS) (r : ℝ) :
    dist (r • (u : E)) h ^ 2 = (r - inner ℝ (u : E) h) ^ 2 +
      ‖h‖ ^ 2 - inner ℝ (u : E) h ^ 2 := by
  have hu : ‖(u : E)‖ = 1 := by simp
  rw [dist_eq_norm, norm_sub_sq_real, norm_smul, hu, mul_one, Real.norm_eq_abs,
    sq_abs, real_inner_smul_left]
  ring

omit [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem mem_ray (hh : ‖h‖ < δ) (u : UnitS) {r : ℝ} (hr : 0 < r) :
    r • (u : E) ∈ closedBall h δ ↔ r ≤ exitRadius δ h u := by
  have hδ := (norm_nonneg h).trans_lt hh
  have hroot := root_gt hh u
  have hsq := Real.sq_sqrt (le_of_lt (by nlinarith [norm_nonneg h, sq_nonneg (inner ℝ (u : E) h)] :
    0 < δ ^ 2 + inner ℝ (u : E) h ^ 2 - ‖h‖ ^ 2))
  rw [mem_closedBall, ← sq_le_sq₀ dist_nonneg hδ.le, dist_sq]
  unfold exitRadius
  have hr' := le_abs_self (inner ℝ (u : E) h)
  constructor
  · intro hm
    by_contra! hgt
    nlinarith [Real.sqrt_nonneg (δ ^ 2 + inner ℝ (u : E) h ^ 2 - ‖h‖ ^ 2)]
  · intro hle
    nlinarith [mul_nonneg (sub_nonneg.mpr hle)
      (show 0 ≤ r - inner ℝ (u : E) h +
          Real.sqrt (δ ^ 2 + inner ℝ (u : E) h ^ 2 - ‖h‖ ^ 2) by linarith)]

omit [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem radius_close (hh : ‖h‖ < δ) (u : UnitS) : |exitRadius δ h u - δ| ≤ ‖h‖ := by
  have hδ := (norm_nonneg h).trans_lt hh
  have hsq := Real.sq_sqrt (le_of_lt (by nlinarith [norm_nonneg h, sq_nonneg (inner ℝ (u : E) h)] :
    0 < δ ^ 2 + inner ℝ (u : E) h ^ 2 - ‖h‖ ^ 2))
  have hd : dist (exitRadius δ h u • (u : E)) h = δ := by
    apply (sq_eq_sq₀ dist_nonneg hδ.le).mp
    rw [dist_sq, exitRadius, add_sub_cancel_left, hsq]
    ring
  have hu : ‖(u : E)‖ = 1 := by simp
  have ht := abs_dist_sub_le (0 : E) h (exitRadius δ h u • (u : E))
  rw [dist_comm h] at ht
  simpa only [dist_zero_right, dist_zero_left, norm_smul, hu, mul_one, Real.norm_of_nonneg
    (radius_pos hh u).le, hd] using ht

/-- Radial integrand in polar coordinates. -/
def shell (f : E → ℝ) (u : UnitS) (r : ℝ) : ℝ :=
  r ^ (dim E - 1) * f (r • (u : E))

def slice (δ : ℝ) (f : E → ℝ) (h : E) (u : UnitS) : ℝ :=
  ∫ r in (0 : ℝ)..exitRadius δ h u, shell f u r

omit [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
private theorem ray_integral (hh : ‖h‖ < δ) (u : UnitS) (f : E → ℝ) :
    (∫ r : Ioi (0 : ℝ), (closedBall h δ).indicator f ((r : ℝ) • (u : E))
      ∂Measure.volumeIoiPow (dim E - 1)) = slice δ f h u := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi (fun r : ℝ =>
      Real.toNNReal (r ^ (dim E - 1)) • (closedBall h δ).indicator f (r • (u : E)))]
  · have he : (Ioi (0 : ℝ) ∩ Iic (exitRadius δ h u)) = Ioc 0 (exitRadius δ h u) := rfl
    rw [slice, intervalIntegral.integral_of_le (radius_pos hh u).le, ← he,
      ← setIntegral_indicator measurableSet_Iic]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt hr) _)]
    simp only [indicator, mem_ray hh u hr, mem_Iic, smul_eq_mul, shell]
    split <;> simp
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

/-- Decompose the translated ball into rays based at zero. -/
theorem slices (hh : ‖h‖ < δ) (hf : Continuous f) :
    Integrable (slice δ f h) μ.toSphere ∧
    (∫ z in closedBall h δ, f z ∂μ) = ∫ u, slice δ f h u ∂μ.toSphere := by
  let : ProperSpace E := FiniteDimensional.proper_real E
  let g := (closedBall h δ).indicator f
  let G : UnitS × Ioi (0 : ℝ) → ℝ := fun p => g ((p.2 : ℝ) • (p.1 : E))
  have hg : Integrable g μ := (integrable_indicator_iff measurableSet_closedBall).mpr
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
  have he : G ∘ homeomorphUnitSphereProd E =
      g ∘ (Subtype.val : ({(0)}ᶜ : Set E) → E) := by
    funext z
    change g _ = g _
    rw [← homeomorphUnitSphereProd_symm_apply_coe, Homeomorph.symm_apply_apply]
  have hi : Integrable G (μ.toSphere.prod (Measure.volumeIoiPow (dim E - 1))) := by
    rw [← μ.measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb
      (Homeomorph.measurableEmbedding _), he,
      ← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
    exact hg.integrableOn
  have hr : slice δ f h = fun u =>
      ∫ r, G (u, r) ∂Measure.volumeIoiPow (dim E - 1) :=
    funext fun u => (ray_integral hh u f).symm
  rw [hr]
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [← integral_prod G hi,
    ← μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
      (Homeomorph.measurableEmbedding _) G]
  change _ = ∫ z, (G ∘ homeomorphUnitSphereProd E) z ∂μ.comap Subtype.val
  rw [he]
  simp only [Function.comp_apply]
  rw [integral_subtype_comap (measurableSet_singleton _).compl g,
    restrict_compl_singleton]
  exact (integral_indicator measurableSet_closedBall).symm

end Polar
end LeanOCO.Chapter06

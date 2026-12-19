module

public import LeanOCO.Chapter06.SpherePolar

/-!
# One-point gradient identity

Hazan, *Introduction to Online Convex Optimization*, Lemma 6.7.
A moving-ball argument applies to continuous functions. In polar
coordinates the integrand stays fixed and only the upper limit varies.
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

namespace Polar

omit [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem radius_zero (hδ : 0 < δ) (u : UnitS) : exitRadius δ 0 u = δ := by
  simp [exitRadius, Real.sqrt_sq hδ.le]

omit [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem radius_deriv (hδ : 0 < δ) (u : UnitS) :
    HasFDerivAt (fun h => exitRadius δ h u) (innerSL ℝ (u : E)) (0 : E) := by
  have ha := (innerSL ℝ (u : E)).hasFDerivAt (x := (0 : E))
  have hb := ((ha.pow 2).const_add (δ ^ 2)).sub (hasFDerivAt_id (𝕜 := ℝ) (0 : E)).norm_sq
  have hs := hb.sqrt (by simp [hδ.ne'])
  simpa [exitRadius, innerSL_apply_apply, Pi.add_def] using ha.add hs

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private theorem shell_cont (hf : Continuous f) (u : UnitS) : Continuous (shell f u) := by
  unfold shell
  fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem slice_deriv (hδ : 0 < δ) (hf : Continuous f) (u : UnitS) :
    HasFDerivAt (fun h => slice δ f h u)
      (shell f u δ • (innerSL ℝ (u : E))) (0 : E) := by
  have hc := shell_cont hf u
  have ha := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (0 : ℝ) δ)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  exact ha.comp_hasFDerivAt_of_eq _ (radius_deriv hδ u) (radius_zero hδ u).symm

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem slice_domination (hδ : 0 < δ) (hf : Continuous f) :
    ∃ C : ℝ, ∀ u : UnitS, ∀ h ∈ ball (0 : E) δ,
      ‖slice δ f h u - slice δ f 0 u‖ ≤ C * ‖h - 0‖ := by
  let : ProperSpace E := FiniteDimensional.proper_real E
  let D := Icc (0 : ℝ) (2 * δ)
  have hc : Continuous (fun p : UnitS × ℝ => shell f p.1 p.2) := by
    unfold shell
    fun_prop
  obtain ⟨C, hC⟩ := (isCompact_univ.prod (isCompact_Icc (a := 0) (b := 2 * δ))).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨|C|, fun u h hh => ?_⟩
  rw [mem_ball, dist_zero_right] at hh
  have hbound := radius_close hh u
  have h₁ : δ ∈ D := ⟨hδ.le, by linarith⟩
  have h₂ : exitRadius δ h u ∈ D :=
    ⟨(radius_pos hh u).le, by linarith [(abs_le.mp hbound).2]⟩
  have hmem : uIoc δ (exitRadius δ h u) ⊆ D :=
    uIoc_subset_uIcc.trans (uIcc_subset_Icc h₁ h₂)
  unfold slice
  rw [radius_zero hδ, intervalIntegral.integral_interval_sub_left
    ((shell_cont hf u).intervalIntegrable _ _) ((shell_cont hf u).intervalIntegrable _ _), sub_zero]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := |C|) (fun r hr => (hC (u, r) ⟨mem_univ _, hmem hr⟩).trans (le_abs_self C))).trans ?_
  exact mul_le_mul_of_nonneg_left hbound (abs_nonneg _)

/-- The derivative of the volume integral is its boundary flux. -/
theorem boundary (hδ : 0 < δ) (hf : Continuous f) :
    HasFDerivAt (fun h => ∫ z in closedBall h δ, f z ∂μ)
      (∫ u : UnitS, shell f u δ • (innerSL ℝ (u : E)) ∂μ.toSphere) (0 : E) := by
  obtain ⟨C, hC⟩ := slice_domination hδ hf
  have hc : Continuous (fun u : UnitS => shell f u δ • innerSL ℝ (u : E)) := by
    unfold shell
    fun_prop
  have h₀ : ‖(0 : E)‖ < δ := by simpa using hδ
  have hmeas : ∀ h ∈ ball (0 : E) δ, AEStronglyMeasurable (slice δ f h) μ.toSphere := by
    intro h hh
    rw [mem_ball, dist_zero_right] at hh
    exact (slices μ hh hf).1.aestronglyMeasurable
  have h := hasFDerivAt_integral_of_dominated_loc_of_lip' (𝕜 := ℝ) (F := slice δ f)
    (bound := fun _ => C) (ball_mem_nhds (0 : E) hδ) hmeas (slices μ h₀ hf).1
    hc.aestronglyMeasurable (Eventually.of_forall hC) (integrable_const C)
    (Eventually.of_forall (slice_deriv hδ hf))
  apply h.2.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds (0 : E) hδ] with y hy
  rw [mem_ball, dist_zero_right] at hy
  exact (slices μ hy hf).2

/-- Translation yields the derivative at x, taking the radial coordinates
about x rather than about the center of the moving integration region. -/
theorem boundary_at (hδ : 0 < δ) (hf : Continuous f) (x : E) :
    HasFDerivAt (fun h => ∫ z in closedBall h δ, f z ∂μ)
      (∫ u : UnitS, shell (fun z => f (x + z)) u δ • (innerSL ℝ (u : E)) ∂μ.toSphere) x := by
  have h := boundary μ hδ (hf.comp (continuous_const.add (continuous_id' (X := E)))
    (f := fun z => x + z))
  have hs := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const x
  conv at h => arg 3; rw [← sub_self x]
  have hd := h.comp x (f := fun z => z - x) hs
  simp only [ContinuousLinearMap.comp_id] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards with y
  have he : (fun z => x + z) ⁻¹' closedBall y δ = closedBall (y - x) δ := by
    ext z
    simp only [mem_preimage, mem_closedBall, dist_eq_norm, sub_sub_eq_add_sub]
    rw [add_comm x]
  exact ((measurePreserving_add_left μ x).setIntegral_preimage_emb
    (measurableEmbedding_addLeft x) f (closedBall y δ) |>.symm).trans (by rw [he]; rfl)

/-- The polar area-to-volume factor is precisely n/δ when both
integrals are expressed as expectations. -/
theorem normalization (hδ : 0 < δ) :
    (μ.toSphere.real univ)⁻¹ * ((dim E : ℝ) / δ) =
      (μ.real (closedBall (0 : E) δ))⁻¹ * δ ^ (dim E - 1) := by
  have hn : 0 < dim E := Module.finrank_pos
  have hn' : 0 < (dim E : ℝ) := by exact_mod_cast hn
  have hv : 0 < μ.real (ball (0 : E) 1) := by
    rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball]
    exact Chapter02.ball_volume_pos μ one_pos
  rw [Measure.toSphere_real_apply_univ, Measure.addHaar_real_closedBall μ _ hδ.le]
  have hp : δ ^ dim E = δ ^ (dim E - 1) * δ := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [hp]
  field_simp

end Polar

/-- Lemma 6.7. The expected one-point estimate is the gradient of the
uniform ball average in every positive dimension. The original objective
only needs to be continuous. -/
theorem sphere_gradient (hδ : 0 < δ) (hf : Continuous f) (x : E) :
    HasGradientAt (Chapter02.ballSmooth μ δ f)
      (∫ u : UnitS, ((dim E : ℝ) / δ * f (x + δ • (u : E))) • (u : E) ∂uniformSphere μ) x := by
  let L : E ≃L[ℝ] StrongDual ℝ E := (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv
  have hL (u : E) : L u = innerSL ℝ u := by ext v; rfl
  have he : Chapter02.ballSmooth μ δ f =
      (μ.real (closedBall (0 : E) δ))⁻¹ • (fun h => ∫ z in closedBall h δ, f z ∂μ) := by
    ext y
    simp [Chapter02.ballSmooth, div_eq_mul_inv, mul_comm]
  rw [hasGradientAt_iff_hasFDerivAt, he]
  change HasFDerivAt _ (L _) x
  rw [← L.integral_comp_comm, uniformSphere, integral_smul_measure, ENNReal.toReal_inv]
  change HasFDerivAt _ ((μ.toSphere.real univ)⁻¹ • _) x
  convert (Polar.boundary_at μ hδ hf x).const_smul
    (μ.real (closedBall (0 : E) δ))⁻¹ using 1
  simp only [map_smul, hL, Polar.shell, mul_smul, integral_smul]
  rw [← mul_smul, ← mul_smul, Polar.normalization μ hδ]

end LeanOCO.Chapter06

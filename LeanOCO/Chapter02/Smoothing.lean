module

public import LeanOCO.Chapter02.BallVolume
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Averaging over a ball

Hazan, *Introduction to Online Convex Optimization*, §2.4.2, Lemma 2.8.
The normalization cancels any choice of additive Haar measure. In the
strong-convexity statement, the translated feasible sets must be inside
the region of strong convexity. A global Lipschitz bound alone suffices
for the approximation and mixed difference estimates.
-/

@[expose] public section

namespace LeanOCO.Chapter02

open MeasureTheory Metric
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure] {δ α : ℝ} {G : ℝ≥0} {f : E → ℝ}

/-- Algorithm 6 averages f under the uniform distribution on the ball. -/
noncomputable def ballSmooth (δ : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  (∫ z in closedBall x δ, f z ∂μ) / μ.real (closedBall (0 : E) δ)

omit [BorelSpace E] in
theorem ball_volume_pos (hδ : 0 < δ) : 0 < μ.real (closedBall (0 : E) δ) := by
  let : ProperSpace E := FiniteDimensional.proper_real E
  exact ENNReal.toReal_pos (measure_closedBall_pos μ 0 hδ).ne' measure_closedBall_lt_top.ne

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem integral_ball_translate (f : E → ℝ) (x h : E) (δ : ℝ) :
    (∫ z in closedBall (h + x) δ, f z ∂μ) =
      ∫ z in closedBall x δ, f (h + z) ∂μ := by
  have he : (fun z => h + z) ⁻¹' closedBall (h + x) δ = closedBall x δ := by
    ext z
    simp only [Set.mem_preimage, mem_closedBall, dist_add_left]
  rw [← (measurePreserving_add_left μ h).setIntegral_preimage_emb
    (measurableEmbedding_addLeft h) f (closedBall (h + x) δ), he]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Centering the ball leaves the shift in the integrand. -/
theorem ballSmooth_center (δ : ℝ) (f : E → ℝ) (x : E) :
    ballSmooth μ δ f x =
      (∫ z in closedBall (0 : E) δ, f (x + z) ∂μ) / μ.real (closedBall (0 : E) δ) := by
  rw [← integral_ball_translate, add_zero, ballSmooth]

private theorem ball_average_diff {u v : E → ℝ} {C : ℝ}
    (hδ : 0 < δ) (hu : Continuous u) (hv : Continuous v)
    (h : ∀ z ∈ closedBall (0 : E) δ, ‖u z - v z‖ ≤ C) :
    ‖(∫ z in closedBall (0 : E) δ, u z ∂μ) / μ.real (closedBall (0 : E) δ) -
      (∫ z in closedBall (0 : E) δ, v z ∂μ) / μ.real (closedBall (0 : E) δ)‖ ≤ C := by
  let : ProperSpace E := FiniteDimensional.proper_real E
  have hi {w : E → ℝ} (hw : Continuous w) : IntegrableOn w (closedBall (0 : E) δ) μ :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) hw.continuousOn
  have hp := ball_volume_pos μ hδ
  rw [← sub_div, ← integral_sub (hi hu) (hi hv), norm_div, Real.norm_of_nonneg hp.le,
    div_le_iff₀ hp]
  exact norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top h

/-- Averaging does not enlarge the Lipschitz constant. -/
theorem ballSmooth_lipschitz (hδ : 0 < δ) (hf : LipschitzWith G f) :
    LipschitzWith G (ballSmooth μ δ f) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, ballSmooth_center, ballSmooth_center]
  have hc (x : E) : Continuous (fun z => f (x + z)) :=
    hf.continuous.comp (continuous_const.add continuous_id)
  apply ball_average_diff μ hδ (hc x) (hc y)
  intro z _
  simpa only [add_sub_add_right_eq_sub] using hf.norm_sub_le (x + z) (y + z)

/-- Lemma 2.8(3). Every perturbation moves the objective by at most δG. -/
theorem ballSmooth_approx (hδ : 0 < δ) (hf : LipschitzWith G f) (x : E) :
    |ballSmooth μ δ f x - f x| ≤ δ * G := by
  have hc : Continuous (fun z => f (x + z)) := hf.continuous.comp (continuous_const.add continuous_id)
  have he := ball_average_diff μ hδ hc (continuous_const (y := f x)) (C := δ * G) (by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    refine (hf.norm_sub_le (x + z) x).trans ?_
    rw [add_sub_cancel_left, mul_comm δ]
    exact mul_le_mul_of_nonneg_left hz (by positivity))
  rw [ballSmooth_center, ← Real.norm_eq_abs]
  rw [setIntegral_const, smul_eq_mul, mul_div_cancel_left₀ _ (ball_volume_pos μ hδ).ne'] at he
  exact he

/-- Lemma 2.8(1), phrased in terms of all translates of the objective. -/
theorem ballSmooth_strong {K : Set E} (hδ : 0 < δ) (hf : LipschitzWith G f)
    (hK : Convex ℝ K)
    (hs : ∀ z ∈ closedBall (0 : E) δ, StrongConvexOn K α (fun x => f (x + z))) :
    StrongConvexOn K α (ballSmooth μ δ f) := by
  let : ProperSpace E := FiniteDimensional.proper_real E
  refine ⟨hK, ?_⟩
  intro x hx y hy a b ha hb hab
  let C := a * b * (α / 2 * ‖x - y‖ ^ 2)
  let S := closedBall (0 : E) δ
  have hi {w : E → ℝ} (hw : Continuous w) : IntegrableOn w S μ :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) hw.continuousOn
  have hc (x : E) : Continuous (fun z => f (x + z)) :=
    hf.continuous.comp (continuous_const.add continuous_id)
  have h1 := (hc x).const_mul a
  have h2 := (hc y).const_mul b
  have hl : (∫ z in S, f (a • x + b • y + z) ∂μ) ≤
      ∫ z in S, a * f (x + z) + b * f (y + z) - C ∂μ := by
    apply setIntegral_mono_on (hi (hc _)) (hi ((h1.add h2).sub continuous_const))
      measurableSet_closedBall
    intro z hz
    exact (hs z hz).2 hx hy ha hb hab
  have h12 : Continuous (fun z => a * f (x + z) + b * f (y + z)) := h1.add h2
  rw [integral_sub (hi h12) (hi (continuous_const (y := C))), integral_add (hi h1) (hi h2),
    integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul] at hl
  simp only [ballSmooth_center, smul_eq_mul]
  have hp := ball_volume_pos μ hδ
  unfold C S at hl
  field_simp
  linarith only [hl]

/-- It suffices that the domain of strong convexity contain the chosen
feasible set enlarged by a closed δ-ball. -/
theorem ballSmooth_strongOn {K L : Set E} (hδ : 0 < δ) (hf : LipschitzWith G f)
    (hK : Convex ℝ K) (hs : StrongConvexOn L α f)
    (hL : ∀ x ∈ K, ∀ z ∈ closedBall (0 : E) δ, x + z ∈ L) :
    StrongConvexOn K α (ballSmooth μ δ f) := by
  refine ballSmooth_strong μ hδ hf hK (fun z hz => ⟨hK, ?_⟩)
  intro x hx y hy a b ha hb hab
  have h := hs.2 (hL _ hx _ hz) (hL _ hy _ hz) ha hb hab
  rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul,
    add_sub_add_right_eq_sub] at h
  exact h

private theorem ballSmooth_increment (δ : ℝ) (hf : Continuous f) (x h : E) :
    ballSmooth μ δ f (x + h) - ballSmooth μ δ f x =
      (∫ z in closedBall x δ, f (h + z) - f z ∂μ) / μ.real (closedBall (0 : E) δ) := by
  let : ProperSpace E := FiniteDimensional.proper_real E
  have hi {w : E → ℝ} (hw : Continuous w) : IntegrableOn w (closedBall x δ) μ :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) hw.continuousOn
  have hc : Continuous (fun z => f (h + z)) :=
    hf.comp (continuous_const.add continuous_id)
  rw [ballSmooth, ballSmooth, add_comm x h, integral_ball_translate, ← sub_div,
    integral_sub (hi hc) (hi hf)]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem cancel_overlap {S U : Set E} (hS : MeasurableSet S) (hU : MeasurableSet U)
    (hiS : IntegrableOn f S μ) (hiU : IntegrableOn f U μ) :
    (∫ z in S, f z ∂μ) - (∫ z in U, f z ∂μ) =
      (∫ z in S \ U, f z ∂μ) - (∫ z in U \ S, f z ∂μ) := by
  have h1 := setIntegral_sdiff (hU.inter hS) hiS Set.inter_subset_right
  have h2 := setIntegral_sdiff (hS.inter hU) hiU Set.inter_subset_right
  rw [Set.sdiff_inter_self_eq_sdiff, Set.inter_comm] at h1
  rw [Set.sdiff_inter_self_eq_sdiff] at h2
  rw [h1, h2, sub_sub_sub_cancel_right]

/-- Lemma 2.8(2), the mixed increment bound. The common part of the two
balls cancels and the integrand on the two caps has norm at most G‖h‖. -/
theorem ballSmooth_mixed (hδ : 0 < δ) (hf : LipschitzWith G f) (x y h : E) :
    |(ballSmooth μ δ f (x+h) - ballSmooth μ δ f x) -
      (ballSmooth μ δ f (y+h) - ballSmooth μ δ f y)| ≤
      ((Module.finrank ℝ E : ℝ) * (G : ℝ) / δ) * ‖x - y‖ * ‖h‖ := by
  let : ProperSpace E := FiniteDimensional.proper_real E
  let F : E → ℝ := fun z => f (h + z) - f z
  have hc : Continuous F :=
    (hf.continuous.comp (continuous_const.add continuous_id)).sub hf.continuous
  have hi (a : E) : IntegrableOn F (closedBall a δ) μ :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) hc.continuousOn
  have hcap (a b : E) :
      ‖∫ z in closedBall a δ \ closedBall b δ, F z ∂μ‖ ≤
      (G : ℝ) * ‖h‖ * μ.real (closedBall a δ \ closedBall b δ) := by
    refine norm_setIntegral_le_of_norm_le_const
      (lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_closedBall_lt_top) ?_
    intro z _
    simpa only [F, add_sub_cancel_right] using hf.norm_sub_le (h+z) z
  have hp := ball_volume_pos μ hδ
  rw [ballSmooth_increment μ δ hf.continuous, ballSmooth_increment μ δ hf.continuous,
    ← sub_div, ← Real.norm_eq_abs, norm_div, Real.norm_of_nonneg hp.le, div_le_iff₀ hp]
  change ‖(∫ z in closedBall x δ, F z ∂μ) - (∫ z in closedBall y δ, F z ∂μ)‖ ≤ _
  rw [cancel_overlap μ measurableSet_closedBall measurableSet_closedBall (hi x) (hi y)]
  refine ((norm_sub_le _ _).trans (add_le_add (hcap x y) (hcap y x))).trans ?_
  rw [← mul_add]
  refine (mul_le_mul_of_nonneg_left (ball_diff_bound_pair μ x y hδ)
    (show 0 ≤ (G : ℝ) * ‖h‖ by positivity)).trans_eq ?_
  rw [Measure.addHaar_real_closedBall_center μ x]
  ring

end LeanOCO.Chapter02

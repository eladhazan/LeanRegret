module

public import LeanOCO.Chapter12.Boost
public import LeanOCO.Chapter12.OneCall

/-!
# An unbiased first-order oracle for ball smoothing

Remark 3 after Theorem 12.5. We sample a displacement from the radius-δ
ball. Integrating a supporting inequality and using Lemma 2.8 identifies
the expected linear feedback without differentiating the nonsmooth loss.
-/

@[expose] public section

namespace LeanOCO.Chapter12.ProductLaw

open Filter MeasureTheory Metric Topology LeanOCO.Chapter02
open scoped NNReal Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure] {δ : ℝ}

/-- The uniform law of the displacement, in the coordinates of Lemma 2.8. -/
noncomputable def ballLaw (δ : ℝ) : Measure E :=
  (μ (closedBall (0 : E) δ))⁻¹ • μ.restrict (closedBall (0 : E) δ)

omit [BorelSpace E] in
theorem ballLaw_prob (hδ : 0 < δ) : IsProbabilityMeasure (ballLaw μ δ) := by
  let : ProperSpace E := FiniteDimensional.proper_real E
  constructor
  change (μ (closedBall (0 : E) δ))⁻¹ * μ.restrict (closedBall (0 : E) δ) Set.univ = 1
  rw [Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel (measure_closedBall_pos μ 0 hδ).ne' measure_closedBall_lt_top.ne

variable {F : E → ℝ} {G : ℝ≥0} {q : E → E}

private theorem ball_direction_le (hδ : 0 < δ) (hl : LipschitzWith G F)
    (hq : ∀ x, OneCall.Supports F x (q x)) (hqm : Measurable q) (x u : E) :
    (∫ z, inner ℝ (q (x + z)) u ∂ballLaw μ δ) ≤ inner ℝ (∇ (ballSmooth μ δ F) x) u := by
  let : ProperSpace E := FiniteDimensional.proper_real E
  let S := closedBall (0 : E) δ
  let L (z : E) := inner ℝ (q (x + z)) u
  have hi {w : E → ℝ} (hw : Continuous w) : IntegrableOn w S μ :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) hw.continuousOn
  have hf (y : E) : IntegrableOn (fun z => F (y + z)) S μ :=
    hi (hl.continuous.comp (continuous_const.add continuous_id))
  have hiL : Integrable L (μ.restrict S) := by
    have hc : Continuous (fun w : E => inner ℝ w u) := continuous_id.inner continuous_const
    have ha : Measurable (fun z : E => x + z) := measurable_const.add measurable_id
    have hm : Measurable L := hc.measurable.comp (hqm.comp ha)
    refine Integrable.mono' (hi (continuous_const (y := (G : ℝ) * ‖u‖)))
      hm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    exact (norm_inner_le_norm (𝕜 := ℝ) (q (x + z)) u).trans
      (mul_le_mul_of_nonneg_right ((hq (x + z)).bound hl) (norm_nonneg u))
  have hdir (t : ℝ) : ballSmooth μ δ F x + t * (∫ z, L z ∂ballLaw μ δ) ≤
      ballSmooth μ δ F (x + t • u) := by
    have hs : (∫ z in S, F (x + z) + t * L z ∂μ) ≤ ∫ z in S, F (x + t • u + z) ∂μ := by
      refine integral_mono ((hf x).add (hiL.const_mul t)) (hf (x + t • u)) ?_
      intro z
      have h := hq (x + z) (x + t • u + z)
      rw [add_sub_add_right_eq_sub, add_sub_cancel_left, real_inner_smul_right] at h
      exact h
    rw [integral_add (hf x) (hiL.const_mul t), integral_const_mul] at hs
    rw [ballSmooth_center, ballSmooth_center, ballLaw, integral_smul_measure,
      ENNReal.toReal_inv, smul_eq_mul]
    change (∫ z in S, F (x + z) ∂μ) / μ.real S + t * ((μ.real S)⁻¹ * (∫ z in S, L z ∂μ))
      ≤ (∫ z in S, F (x + t • u + z) ∂μ) / μ.real S
    rw [← div_eq_inv_mul, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right hs (ball_volume_pos μ hδ).le
  let c := ((Module.finrank ℝ E : ℝ) * G / δ) / 2 * ‖u‖ ^ 2
  let b := inner ℝ (∇ (ballSmooth μ δ F) x) u
  have hlim : Tendsto (fun t : ℝ => b + t * c) (𝓝[>] 0) (𝓝 b) := by
    have hct : Continuous (fun t : ℝ => b + t * c) :=
      continuous_const.add (continuous_id.mul (continuous_const (y := c)))
    simpa only [zero_mul, add_zero] using (hct.tendsto 0).mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  have hu := (abs_le.mp ((ballSmooth_smooth μ hδ hl).2.2 x (t • u))).2
  rw [map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht.1.le] at hu
  change (∫ z, L z ∂ballLaw μ δ) ≤ b + t * c
  unfold b c
  rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
  apply le_of_mul_le_mul_left _ ht.1
  linarith only [hu, hdir t]

/-- Every measurable choice of subgradient at the perturbed point gives
the correct expected inner product with any fixed direction. -/
theorem ball_unbiased (hδ : 0 < δ) (hl : LipschitzWith G F)
    (hq : ∀ x, OneCall.Supports F x (q x)) (hqm : Measurable q) (x u : E) :
    (∫ z, inner ℝ (q (x + z)) u ∂ballLaw μ δ) = inner ℝ (∇ (ballSmooth μ δ F) x) u := by
  refine le_antisymm (ball_direction_le μ hδ hl hq hqm x u) ?_
  have h := ball_direction_le μ hδ hl hq hqm x (-u)
  simpa only [inner_neg_right, integral_neg, neg_le_neg_iff] using h

end LeanOCO.Chapter12.ProductLaw

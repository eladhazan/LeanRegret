module

public import LeanOCO.Chapter02.Descent
public import LeanOCO.Chapter02.MixedDifference
public import LeanOCO.Chapter02.Smoothing

/-!
# Projected descent on the ball average

Lemmas 2.8–2.9 of Hazan, *Introduction to Online Convex Optimization*.
The step for the smoothed function is the reciprocal of its smoothness
constant, δ/(dG). The radius and the step coincide when dG = 1.
-/

@[expose] public section

namespace LeanOCO.Chapter02

open Filter Topology
open scoped Gradient NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {F f : E → ℝ} {α β δ : ℝ} {T : ℕ} {G : ℝ≥0}
variable {u : E} {x : ℕ → E}

section Models

variable [CompleteSpace E]

/-- At every feasible pair the lower model follows by comparing the
quadratic Taylor estimate with the strong convexity inequality on the chord. -/
theorem lowerModel_of_strong (hs : StrongConvexOn K α F)
    (hr : ∀ x h, |F (x+h) - F x - fderiv ℝ F x h| ≤ β / 2 * ‖h‖ ^ 2) :
    LowerModelOn K F (∇ F) α := by
  intro a ha b hb
  let c := (α + β) / 2 * ‖b - a‖ ^ 2
  have hc : Tendsto (fun t : ℝ => F b + t * c) (𝓝[>] 0) (𝓝 (F b)) := by
    have hct : Continuous (fun t : ℝ => F b + t * c) :=
      continuous_const.add (continuous_id.mul (continuous_const (y := c)))
    simpa only [zero_mul, add_zero] using (hct.tendsto 0).mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto hc
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  have h := hs.2 ha hb (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
  rw [show (1 - t) • a + t • b = a + t • (b - a) by
        rw [sub_smul, one_smul, smul_sub]
        abel, norm_sub_rev a b, smul_eq_mul, smul_eq_mul] at h
  have h' := (abs_le.mp (hr a (t • (b - a)))).1
  rw [map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht.1.le] at h'
  rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
  apply le_of_mul_le_mul_left _ ht.1
  unfold c
  linarith only [h, h']

theorem upperModel_of_remainder
    (hr : ∀ x h, |F (x+h) - F x - fderiv ℝ F x h| ≤ β / 2 * ‖h‖ ^ 2) :
    UpperModelOn K F (∇ F) β := by
  intro a _ b _
  have h := (abs_le.mp (hr a (b - a))).2
  rw [add_sub_cancel] at h
  rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
  linarith only [h]

/-- The initial smoothed gap can be bounded without a diameter assumption. -/
private theorem initial_gap (hF : LipschitzWith G F) (hα : 0 < α)
    (hl : LowerModelOn K F (∇ F) α) {a : E} (ha : a ∈ K) (hu : u ∈ K) :
    F a - F u ≤ (G : ℝ) ^ 2 / (2 * α) := by
  have hg : ‖∇ F a‖ ≤ (G : ℝ) := by
    rw [← (InnerProductSpace.toDual ℝ E).norm_map, toDual_gradient]
    exact norm_fderiv_le_of_lipschitz ℝ hF
  have hi := (real_inner_le_norm (∇ F a) (a - u)).trans
    (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
  have hs := hl a ha u hu
  rw [norm_sub_rev, ← neg_sub a u, inner_neg_right] at hs
  apply (le_div_iff₀ (by positivity : 0 < 2 * α)).mpr
  linarith only [mul_le_mul_of_nonneg_left hi hα.le,
    mul_le_mul_of_nonneg_left hs hα.le, sq_nonneg ((G : ℝ) - α * ‖a - u‖)]

end Models

/-- Smoothing radius of Lemma 2.9 in dimension d. -/
noncomputable def smoothingRadius (d : ℕ) (G α : ℝ) (T : ℕ) : ℝ :=
  d * G * Real.log T / (α * T)

variable {d : ℕ}

theorem smoothingRadius_pos (hd : 0 < d) (hG : 0 < G) (hα : 0 < α) (hT : 2 ≤ T) :
    0 < smoothingRadius d G α T := by
  have hlog := Real.log_pos (show (1 : ℝ) < T by exact_mod_cast hT)
  have ht : 0 < T := by omega
  unfold smoothingRadius
  positivity

private theorem tuned_contraction (hd : 0 < d) (hG : 0 < G) (hα : 0 < α) (hT : 2 ≤ T)
    (hδ : δ = smoothingRadius d G α T) (hβ : β = d * G / δ) :
    α ≤ β ∧ (1 - α / β) ^ T ≤ 1 / (T : ℝ) := by
  have ht : 0 < T := by omega
  have ht' : 0 < (T : ℝ) := by positivity
  have hδ' : 0 < δ := hδ.symm ▸ smoothingRadius_pos hd hG hα hT
  have hb : 0 < β := by rw [hβ]; positivity
  have he : α / β = Real.log T / T := by
    rw [hβ, div_div_eq_mul_div, hδ, smoothingRadius]
    field_simp
  have hrat : α / β ≤ 1 := by
    rw [he, div_le_one ht']
    linarith only [Real.log_le_sub_one_of_pos ht']
  refine ⟨(div_le_one hb).mp hrat, ?_⟩
  have h := pow_le_pow_left₀ (sub_nonneg.mpr hrat)
    (show 1 - α / β ≤ Real.exp (-(α / β)) by
      linarith only [Real.add_one_le_exp (-(α / β))]) T
  rw [← Real.exp_nat_mul, he, mul_neg, mul_div_cancel₀ _ ht'.ne', Real.exp_neg, Real.exp_log ht'] at h
  simpa only [one_div, he] using h

open MeasureTheory Metric

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Lemma 2.8(2), with the derivative expressed both as a gradient
and through the uniform quadratic remainder. -/
theorem ballSmooth_smooth (hδ : 0 < δ) (hf : LipschitzWith G f) :
    Differentiable ℝ (ballSmooth μ δ f) ∧
    (∀ a b, ‖∇ (ballSmooth μ δ f) a - ∇ (ballSmooth μ δ f) b‖ ≤
      ((Module.finrank ℝ E : ℝ) * G / δ) * ‖a - b‖) ∧
    ∀ a h, |ballSmooth μ δ f (a+h) - ballSmooth μ δ f a - fderiv ℝ (ballSmooth μ δ f) a h| ≤
      ((Module.finrank ℝ E : ℝ) * G / δ) / 2 * ‖h‖ ^ 2 := by
  obtain ⟨hd, hLip, hrem⟩ := mixed_difference_smooth (ballSmooth_lipschitz μ hδ hf).continuous
    (show 0 ≤ (Module.finrank ℝ E : ℝ) * G / δ by positivity) (ballSmooth_mixed μ hδ hf)
  refine ⟨hd, fun a b => ?_, hrem⟩
  rw [← (InnerProductSpace.toDual ℝ E).norm_map, map_sub, toDual_gradient, toDual_gradient]
  exact hLip a b

/-- The two quadratic models required by the contraction proof follow
from the actual uniform ball average. Only points in the translated
domains need the strong convexity hypothesis. -/
theorem ballSmooth_models (hδ : 0 < δ) (hf : LipschitzWith G f) (hK : Convex ℝ K)
    (hs : ∀ z ∈ closedBall (0 : E) δ, StrongConvexOn K α (fun a => f (a + z))) :
    LowerModelOn K (ballSmooth μ δ f) (∇ (ballSmooth μ δ f)) α ∧
      UpperModelOn K (ballSmooth μ δ f) (∇ (ballSmooth μ δ f))
        ((Module.finrank ℝ E : ℝ) * G / δ) := by
  have hr := (ballSmooth_smooth μ hδ hf).2.2
  exact ⟨lowerModel_of_strong (ballSmooth_strong μ hδ hf hK hs) hr,
    upperModel_of_remainder hr⟩

/-- Algorithm 6 with the reciprocal smoothness step. -/
noncomputable def smoothGD (proj : E → E) (f : E → ℝ) (a : E) (δ : ℝ) (G : ℝ≥0) : ℕ → E :=
  basicGD proj (∇ (ballSmooth μ δ f)) (fun _ => δ / (Module.finrank ℝ E * (G : ℝ))) a

variable [Nontrivial E] {proj : E → E} {a : E}

/-- Lemma 2.9. After T projected steps the smoothing error is at most
2δG and the smoothed gap is at most G²/(2αT). -/
theorem smoothGD_bound (hp : ∀ y, IsProjection K y (proj y))
    (hK : Convex ℝ K) (hG : 0 < G) (hα : 0 < α) (hT : 2 ≤ T)
    (hδ : δ = smoothingRadius (Module.finrank ℝ E) G α T)
    (hf : LipschitzWith G f)
    (hs : ∀ z ∈ closedBall (0 : E) δ, StrongConvexOn K α (fun w => f (w + z)))
    (ha : a ∈ K) (hu : u ∈ K) :
    f (smoothGD μ proj f a δ G T) - f u ≤ (G : ℝ)^2 / (2 * α * T) + 2 * δ * G := by
  have hd : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hδ' : 0 < δ := hδ.symm ▸ smoothingRadius_pos hd hG hα hT
  let β := (Module.finrank ℝ E : ℝ) * G / δ
  have hb : 0 < β := by unfold β; positivity
  obtain ⟨hab, hpow⟩ := tuned_contraction hd hG hα hT hδ (β := β) rfl
  obtain ⟨hl, hm⟩ := ballSmooth_models μ hδ' hf hK hs
  have run : IsGDRun K (∇ (ballSmooth μ δ f)) (fun _ => 1 / β) (smoothGD μ proj f a δ G) T := by
    have hr : 1 / β = δ / (Module.finrank ℝ E * (G : ℝ)) := by
      unfold β
      rw [one_div, inv_div]
    rw [hr]
    exact basicGD_isRun hp ha _ _ T
  have hgap := run.geometric hK hα hab hl hm hu
  have hstart := initial_gap (ballSmooth_lipschitz μ hδ' hf) hα hl run.start hu
  have hnon := pow_nonneg (sub_nonneg.mpr ((div_le_one hb).mpr hab)) T
  have hbound := hgap.trans ((mul_le_mul_of_nonneg_right hstart hnon).trans
    (mul_le_mul_of_nonneg_left hpow (by positivity)))
  rw [div_mul_div_comm, mul_one] at hbound
  have hu' := (abs_le.mp (ballSmooth_approx μ hδ' hf u)).2
  have he := (abs_le.mp (ballSmooth_approx μ hδ' hf (smoothGD μ proj f a δ G T))).1
  linarith only [hbound, hu', he]

/-- The explicit logarithmic rate against every feasible comparator. -/
theorem smoothGD_rate (hp : ∀ y, IsProjection K y (proj y))
    (hK : Convex ℝ K) (hG : 0 < G) (hα : 0 < α) (hT : 2 ≤ T)
    (hδ : δ = smoothingRadius (Module.finrank ℝ E) G α T)
    (hf : LipschitzWith G f)
    (hs : ∀ z ∈ closedBall (0 : E) δ, StrongConvexOn K α (fun w => f (w + z)))
    (ha : a ∈ K) (hu : u ∈ K) :
    f (smoothGD μ proj f a δ G T) - f u ≤
      3 * Module.finrank ℝ E * (G : ℝ)^2 * Real.log T / (α * T) := by
  refine (smoothGD_bound μ hp hK hG hα hT hδ hf hs ha hu).trans ?_
  have hd : (1 : ℝ) ≤ Module.finrank ℝ E :=
    by exact_mod_cast (show 1 ≤ Module.finrank ℝ E from Module.finrank_pos)
  have ht : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have ht' : 0 < T := by omega
  have hl := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
  rw [Real.log_inv] at hl
  have hlog : (1 : ℝ) / 2 ≤ Real.log T := by
    linarith only [hl, Real.log_le_log (by norm_num : (0 : ℝ) < 2) ht]
  have hc : (1 : ℝ) / 2 ≤ Module.finrank ℝ E * Real.log T :=
    hlog.trans (le_mul_of_one_le_left ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans hlog) hd)
  rw [hδ, smoothingRadius]
  field_simp
  nlinarith only [hc, mul_le_mul_of_nonneg_right hc (sq_nonneg (G : ℝ))]

end LeanOCO.Chapter02

module

public import LeanOCO.Chapter05.GaussianMoment

/-!
# Perturbed costs and Gaussian width

For a compact decision set the supremum is attained, and the optimal
value is Lipschitz in the perturbation. Pairing a Gaussian with its
negative bounds the change in its expected value using the diameter
alone. We never need to choose a measurable exact maximizer.
-/

@[expose] public section

namespace LeanOCO.OracleRegret

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {L : E → ℝ}

/-- Negative minimum of the perturbed cumulative cost. -/
noncomputable def V (K : Set E) (L : E → ℝ) (z : E) : ℝ :=
  ⨆ u : K, (⟪z, (u : E)⟫ - L u)

private theorem V_spec (hK : IsCompact K) (hne : K.Nonempty) (hL : ContinuousOn L K)
    (z : E) : (∃ u ∈ K, V K L z = ⟪z,u⟫ - L u) ∧
      (∀ u ∈ K, ⟪z,u⟫ - L u ≤ V K L z) := by
  have hc : ContinuousOn (fun u => ⟪z,u⟫ - L u) K :=
    (continuous_const.inner continuous_id).continuousOn.sub hL
  obtain ⟨x, hx, hm⟩ := hK.exists_isMaxOn hne hc
  have hs : BddAbove (Set.range fun u : K => ⟪z,(u:E)⟫ - L u) := by
    refine ⟨⟪z,x⟫ - L x, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact hm u.property
  have h (u : E) (hu : u ∈ K) : ⟪z,u⟫ - L u ≤ V K L z := le_ciSup hs ⟨u,hu⟩
  have : Nonempty K := ⟨⟨x,hx⟩⟩
  exact ⟨⟨x, hx, le_antisymm (ciSup_le (fun u : K => hm u.property)) (h x hx)⟩, h⟩

theorem V_eq (hK : IsCompact K) (hne : K.Nonempty) (hL : ContinuousOn L K)
    (z : E) : ∃ u ∈ K, V K L z = ⟪z,u⟫ - L u :=
  (V_spec hK hne hL z).1

theorem le_V (hK : IsCompact K) (hne : K.Nonempty) (hL : ContinuousOn L K)
    (z : E) {u : E} (hu : u ∈ K) : ⟪z,u⟫ - L u ≤ V K L z :=
  (V_spec hK hne hL z).2 u hu

theorem V_le (hK : IsCompact K) (hne : K.Nonempty) (hL : ContinuousOn L K)
    {z : E} {r : ℝ} (h : ∀ u ∈ K, ⟪z,u⟫ - L u ≤ r) : V K L z ≤ r := by
  obtain ⟨u,hu,he⟩ := V_eq hK hne hL z
  exact he.le.trans (h u hu)

private theorem V_lipschitz (hK : IsCompact K) (hne : K.Nonempty) (hL : ContinuousOn L K) :
    ∃ C : NNReal, LipschitzWith C (V K L) := by
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  obtain ⟨u,hu⟩ := hne
  have h (z w : E) : V K L z - V K L w ≤ C * dist z w := by
    obtain ⟨x,hx,he⟩ := V_eq hK ⟨u,hu⟩ hL z
    have h₁ := le_V hK ⟨u,hu⟩ hL w hx
    have h₂ := (le_abs_self ⟪z-w,x⟫).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hC x hx) (norm_nonneg _)))
    rw [inner_sub_left] at h₂
    rw [dist_eq_norm, mul_comm C]
    linarith only [he, h₁, h₂]
  refine ⟨⟨C, (norm_nonneg _).trans (hC u hu)⟩, LipschitzWith.of_dist_le_mul ?_⟩
  intro z w
  rw [Real.dist_eq]
  change |V K L z - V K L w| ≤ C * dist z w
  exact abs_le.mpr ⟨by have hh := h w z; rw [dist_comm] at hh; linarith only [hh], h z w⟩

theorem continuous_V (hK : IsCompact K) (hne : K.Nonempty) (hL : ContinuousOn L K) :
    Continuous (V K L) := by
  obtain ⟨_, h⟩ := V_lipschitz hK hne hL
  exact h.continuous

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Expected negative minimum for perturbation scale `a`. -/
noncomputable def Phi (K : Set E) (L : E → ℝ) (a : ℝ) : ℝ :=
  ∫ g : E, V K L (a • g) ∂stdGaussian E

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem integrable_V_comp (hK : IsCompact K) (hne : K.Nonempty) (hL : ContinuousOn L K)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {Z : Ω → E}
    (hZ : Integrable Z μ) : Integrable (fun ω => V K L (Z ω)) μ := by
  obtain ⟨C,h⟩ := V_lipschitz hK hne hL
  refine ((hZ.norm.const_mul (C:ℝ)).add (integrable_const ‖V K L 0‖)).mono'
    (h.continuous.comp_aestronglyMeasurable hZ.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω => ?_)
  have hb := h.dist_le_mul (Z ω) 0
  rw [dist_zero_right] at hb
  have ht := dist_triangle (V K L (Z ω)) (V K L 0) 0
  rw [dist_zero_right, dist_zero_right] at ht
  exact ht.trans (add_le_add_left hb _)

theorem integrable_V (hK : IsCompact K) (hne : K.Nonempty) (hL : ContinuousOn L K)
    (a : ℝ) : Integrable (fun g : E => V K L (a • g)) (stdGaussian E) :=
  integrable_V_comp hK hne hL (IsGaussian.integrable_id.smul a)

private theorem paired_integral (hK : IsCompact K) (hne : K.Nonempty) (hL : ContinuousOn L K)
    (a : ℝ) : Integrable (fun g : E => V K L (a • g) + V K L (a • -g)) (stdGaussian E) ∧
      (∫ g : E, V K L (a • g) + V K L (a • -g) ∂stdGaussian E) = 2 * Phi K L a := by
  have h := integrable_V hK hne hL a
  let e : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have hm : Integrable (fun g : E => V K L (a • g)) ((stdGaussian E).map e) := by
    rw [stdGaussian_map]
    exact h
  have hi : Integrable (fun g : E => V K L (a • -g)) (stdGaussian E) :=
    hm.comp_measurable e.continuous.measurable
  have he : (∫ g : E, V K L (a • -g) ∂stdGaussian E) = Phi K L a := by
    have ha := integral_map e.continuous.aemeasurable hm.aestronglyMeasurable
    rw [stdGaussian_map] at ha
    exact ha.symm
  refine ⟨h.add hi, ?_⟩
  rw [integral_add h hi, he, two_mul]
  rfl

/-- Comparing with a fixed feasible action, the two linear terms cancel. -/
theorem neg_le_Phi (hK : IsCompact K) (hne : K.Nonempty) (hL : ContinuousOn L K)
    (a : ℝ) {u : E} (hu : u ∈ K) : -L u ≤ Phi K L a := by
  obtain ⟨hi,he⟩ := paired_integral hK hne hL a
  have hb : (∫ _ : E, -(2 * L u) ∂stdGaussian E) ≤ 2 * Phi K L a := by
    rw [← he]
    refine integral_mono (integrable_const _) hi fun g => ?_
    have hp := le_V hK hne hL (a • g) hu
    have hn := le_V hK hne hL (a • -g) hu
    rw [real_inner_smul_left, inner_neg_left] at hn
    rw [real_inner_smul_left] at hp
    linarith only [hp, hn]
  simp only [integral_const, probReal_univ, one_smul] at hb
  linarith only [hb]

/-- Adding a linear perturbation increases the objective by at most
the support function of the decision set in that direction. -/
theorem Phi_increment (hK : IsCompact K) (hne : K.Nonempty) (hL : ContinuousOn L K)
    {a s : ℝ} (has : a ≤ s) :
    Phi K L s ≤ Phi K L a + (s - a) * Phi K (fun _ => 0) 1 := by
  unfold Phi
  rw [← integral_const_mul, ← integral_add (integrable_V hK hne hL a)
    ((integrable_V hK hne continuousOn_const 1).const_mul (s - a))]
  refine integral_mono (integrable_V hK hne hL s)
    ((integrable_V hK hne hL a).add
      ((integrable_V hK hne continuousOn_const 1).const_mul (s - a))) fun g => ?_
  obtain ⟨x,hx,he⟩ := V_eq hK hne hL (s • g)
  have hp := le_V hK hne hL (a • g) hx
  have hm := le_V hK hne (L := fun _ => 0) continuousOn_const ((1 : ℝ) • g) hx
  rw [real_inner_smul_left] at he hp hm
  linarith only [he, hp, mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr has)]

/-- The Gaussian width is at most half the diameter times the square
root of the dimension, even if the decision set is far from the origin. -/
theorem Phi_width (hK : IsCompact K) (hne : K.Nonempty)
    {D : ℝ} (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ D) :
    Phi K (fun _ => 0) 1 ≤ D * Real.sqrt (finrank ℝ E) / 2 := by
  obtain ⟨hi,he⟩ := paired_integral hK hne (L := fun _ => 0) continuousOn_const 1
  have hn : Integrable (fun g : E => ‖g‖) (stdGaussian E) := IsGaussian.integrable_id.norm
  obtain ⟨u,hu⟩ := hne
  have hd := (norm_nonneg _).trans (hD u hu u hu)
  have hb : 2 * Phi K (fun _ => 0) 1 ≤ ∫ g : E, D * ‖g‖ ∂stdGaussian E := by
    rw [← he]
    refine integral_mono hi (hn.const_mul D) fun g => ?_
    obtain ⟨x,hx,hp⟩ := V_eq hK ⟨u,hu⟩ (L := fun _ => 0) continuousOn_const g
    obtain ⟨y,hy,hm⟩ := V_eq hK ⟨u,hu⟩ (L := fun _ => 0) continuousOn_const (-g)
    simp only [one_smul, hp, hm, sub_zero, inner_neg_left, ← sub_eq_add_neg, ← inner_sub_right]
    rw [mul_comm]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hD x hx y hy) (norm_nonneg g)))
  rw [integral_const_mul] at hb
  have hh := hb.trans (mul_le_mul_of_nonneg_left (Chapter05.FPL.gaussian_moment E) hd)
  linarith only [hh]

theorem Phi_le (hK : IsCompact K) (hne : K.Nonempty) (hL : ContinuousOn L K)
    {D a s : ℝ} (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ D) (has : a ≤ s) :
    Phi K L s ≤ Phi K L a + (s-a) * (D * Real.sqrt (finrank ℝ E) / 2) :=
  (Phi_increment hK hne hL has).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (Phi_width hK hne hD) (sub_nonneg.mpr has)) _)

theorem Phi_zero_width (hK : IsCompact K) (hne : K.Nonempty) (a : ℝ) (ha : 0 ≤ a) :
    Phi K (fun _ => 0) a ≤ a * Phi K (fun _ => 0) 1 := by
  have hz : Phi K (fun _ => 0) 0 = 0 := by
    obtain ⟨x,_,he⟩ := V_eq hK hne (L := fun _ => 0) continuousOn_const 0
    simp [Phi, he]
  simpa only [hz, zero_add, sub_zero] using
    Phi_increment hK hne (L := fun _ => 0) continuousOn_const ha

theorem Phi_zero (hK : IsCompact K) (hne : K.Nonempty) (a : ℝ) (ha : 0 ≤ a)
    {D : ℝ} (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ D) :
    Phi K (fun _ => 0) a ≤ a * (D * Real.sqrt (finrank ℝ E) / 2) :=
  (Phi_zero_width hK hne a ha).trans (mul_le_mul_of_nonneg_left (Phi_width hK hne hD) ha)

end LeanOCO.OracleRegret

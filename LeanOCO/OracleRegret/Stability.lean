module

public import LeanOCO.OracleRegret.Comparison

/-!
# Stability of the perturbed leader

Use the same perturbation for the approximate prediction and the exact leader
after the new cost. The auxiliary Gaussian in the proof does not enter the play.
Only the cost of the exact leader has to be measurable.
-/

@[expose] public section

namespace LeanOCO.OracleRegret

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set E} {L f : E → ℝ} {G ε : ℝ}

/-- Equation (14.4). Evaluate the two maxima at x and y, then in reverse order. -/
theorem stability_swap (hK : IsCompact K) (hne : K.Nonempty)
    (hL : ContinuousOn L K) (hf : ContinuousOn f K)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) (z v : E)
    (ho : ∀ u ∈ K, L x - ⟪z,x⟫ ≤ L u - ⟪z,u⟫ + ε)
    (he : V K (L + f) z = ⟪z,y⟫ - (L + f) y) :
    V K L z + V K (L + f) z - ε - (f x - f y) / 2 +
      |⟪v, x - y⟫ + (f x - f y) / 2| ≤ V K L (z + v) + V K (L + f) (z - v) := by
  obtain ⟨u, hu, eu⟩ := V_eq hK hne hL z
  have pair {a b : E} (ha : a ∈ K) (hb : b ∈ K) :=
    add_le_add (le_V hK hne hL (z + v) ha) (le_V hK hne (hL.add hf) (z - v) hb)
  have p := pair hx hy
  have q := pair hy hx
  simp only [Pi.add_apply, inner_add_left, inner_sub_left] at p q he
  rw [inner_sub_right, ← le_sub_iff_add_le', abs_le]
  constructor
  · linarith only [ho u hu, eu, he, q]
  · linarith only [ho u hu, eu, he, p]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : E → E}

/-- Centering a symmetric Gaussian projection minimizes its expected absolute value. -/
private theorem abs_shift (u : E) (c : ℝ) (hG : 0 ≤ G) :
    Integrable (fun g : E => |2 * G * ⟪g,u⟫ + c|) (stdGaussian E) ∧
    3 * G * ‖u‖ ≤ 2 * ∫ g : E, |2 * G * ⟪g,u⟫ + c| ∂stdGaussian E := by
  let F (g : E) := |2 * G * ⟪g,u⟫ + c|
  let e : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have ig : Integrable (id : E → E) (stdGaussian E) := IsGaussian.integrable_id
  have ip : Integrable (fun g : E => ⟪g,u⟫) (stdGaussian E) := ig.inner_const _
  have hi : Integrable F (stdGaussian E) :=
    ((ip.const_mul (2 * G)).add (integrable_const c)).abs
  have hm : Integrable F ((stdGaussian E).map e) := by rw [stdGaussian_map]; exact hi
  have hn : Integrable (fun g : E => F (-g)) (stdGaussian E) :=
    hm.comp_measurable e.continuous.measurable
  have he : (∫ g : E, F (-g) ∂stdGaussian E) = ∫ g : E, F g ∂stdGaussian E := by
    have h := integral_map e.continuous.aemeasurable hm.aestronglyMeasurable
    rw [stdGaussian_map] at h
    exact h.symm
  refine ⟨hi, ?_⟩
  have h := integral_mono (ip.abs.const_mul (4 * G)) (hi.add hn) (fun g => by
    change 4 * G * |⟪g,u⟫| ≤ |2 * G * ⟪g,u⟫ + c| + |2 * G * ⟪-g,u⟫ + c|
    rw [inner_neg_left, ← abs_of_nonneg (show 0 ≤ 4 * G by positivity), ← abs_mul]
    rw [show 4 * G * ⟪g,u⟫ = (2 * G * ⟪g,u⟫ + c) - (2 * G * -⟪g,u⟫ + c) by ring]
    simpa only [sub_zero, zero_sub, abs_neg] using
      abs_sub_le (2 * G * ⟪g,u⟫ + c) 0 (2 * G * -⟪g,u⟫ + c))
  rw [integral_add' hi hn, he, integral_const_mul] at h
  change _ ≤ 2 * ∫ g : E, F g ∂stdGaussian E
  linarith only [h, mul_le_mul_of_nonneg_left (gaussian_abs_stability u) hG]

/-- Average (14.4) over the auxiliary perturbation for fixed z. -/
private theorem stability_fixed (hK : IsCompact K) (hne : K.Nonempty)
    (hL : ContinuousOn L K) (hf : ContinuousOn f K) (hG : 0 ≤ G)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, |f x - f y| ≤ G * ‖x - y‖)
    (hm : Oracle K L ε m) (z : E) {y : E} (hy : y ∈ K)
    (he : V K (L + f) z = ⟪z,y⟫ - (L + f) y)
    (hi : Integrable (fun g : E =>
      V K L (z + (2 * G) • g) + V K (L + f) (z + (-(2 * G)) • g)) (stdGaussian E)) :
    f (m z) - f y + V K L z + V K (L + f) z - ε ≤
      ∫ g : E, V K L (z + (2 * G) • g) + V K (L + f) (z + (-(2 * G)) • g) ∂stdGaussian E := by
  let c := V K L z + V K (L + f) z - ε - (f (m z) - f y) / 2
  obtain ⟨ip,hp⟩ := abs_shift (m z - y) ((f (m z) - f y) / 2) hG
  have h := integral_mono ((integrable_const c).add ip) hi (fun g => by
    simpa only [Pi.add_apply, neg_smul, ← sub_eq_add_neg, real_inner_smul_left, c] using
      stability_swap hK hne hL hf (hm.mem z) hy z ((2 * G) • g) (hm.optimal z) he)
  rw [integral_add' (integrable_const c) ip, integral_const, probReal_univ, one_smul] at h
  unfold c at h
  linarith only [h, hp, (le_abs_self _).trans (hlip _ (hm.mem z) _ hy)]

private theorem root_step {σ : ℝ} (hσ : 0 < σ) (G : ℝ) :
    2 * (Real.sqrt (σ ^ 2 + (2 * G) ^ 2) - σ) ≤ 4 * G ^ 2 / σ := by
  apply (le_div_iff₀ hσ).mpr
  nlinarith only [Real.sq_sqrt (show 0 ≤ σ ^ 2 + (2 * G) ^ 2 by positivity),
    sq_nonneg (Real.sqrt (σ ^ 2 + (2 * G) ^ 2) - σ)]

/-- A measurable leader cost is bounded on the compact decision set. -/
theorem integrable_leader_cost (hK : IsCompact K) (hf : ContinuousOn f K)
    {b : E → ℝ} (hb : Measurable b)
    (he : ∀ z, ∃ y ∈ K, V K L z = ⟪z,y⟫ - L y ∧ f y = b z) (σ : ℝ) :
    Integrable (fun g : E => b (σ • g)) (stdGaussian E) := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hf
  refine Integrable.of_bound
    (hb.comp (measurable_const.smul measurable_id)).aestronglyMeasurable C ?_
  filter_upwards with g
  obtain ⟨y,hy,_,ey⟩ := he (σ • g)
  change ‖b (σ • g)‖ ≤ C
  rw [← ey]
  exact hC y hy

/-- Lemma 14.3. The oracle minimizes the perturbed past to within ε.
The measurable function b gives the cost of an exact leader through the new round. -/
theorem gaussian_stability (hK : IsCompact K) (hne : K.Nonempty)
    (hL : ContinuousOn L K) (hf : ContinuousOn f K) (hG : 0 ≤ G)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, |f x - f y| ≤ G * ‖x - y‖)
    (hm : Oracle K L ε m) {b : E → ℝ} (hb : Measurable b)
    (he : ∀ z, ∃ y ∈ K, V K (L + f) z = ⟪z,y⟫ - (L + f) y ∧ f y = b z)
    {σ : ℝ} (hσ : 0 < σ) :
    (∫ g : E, f (m (σ • g)) - b (σ • g) ∂stdGaussian E) ≤
      (4 * G ^ 2 / σ) * Phi K (fun _ => 0) 1 + ε := by
  let s := Real.sqrt (σ ^ 2 + (2 * G) ^ 2)
  have ip := gaussian_pair _ (continuous_V hK hne hL) σ (2 * G)
    (integrable_V hK hne hL _)
  have im := gaussian_pair _ (continuous_V hK hne (hL.add hf)) σ (-(2 * G))
    (integrable_V hK hne (hL.add hf) _)
  rw [neg_sq] at im
  have isum := ip.1.add im.1
  have ib := integrable_leader_cost hK hf hb he σ
  have ic := (hm.integrable_cost hK hf σ).sub ib
  have iold := integrable_V hK hne hL σ
  have inew := integrable_V hK hne (hL.add hf) σ
  have h := integral_mono_ae (((ic.add iold).add inew).sub (integrable_const ε))
    isum.integral_prod_left (by
      filter_upwards [isum.prod_right_ae] with g hg
      obtain ⟨y,hy,ey,eb⟩ := he (σ • g)
      have hh := stability_fixed hK hne hL hf hG hlip hm (σ • g) hy ey hg
      rw [eb] at hh
      exact hh)
  rw [← integral_prod _ isum, integral_sub' ((ic.add iold).add inew) (integrable_const ε),
    integral_add' (ic.add iold) inew, integral_add' ic iold, integral_const, probReal_univ,
    one_smul, integral_add' ip.1 im.1, ip.2, im.2] at h
  have hs : σ ≤ s := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hW : 0 ≤ Phi K (fun _ => 0) 1 := by
    obtain ⟨u,hu⟩ := hne
    simpa only [neg_zero] using
      neg_le_Phi hK ⟨u,hu⟩ (L := fun _ => 0) continuousOn_const 1 hu
  have hp := Phi_increment hK hne hL hs
  have hq := Phi_increment hK hne (hL.add hf) hs
  have hd := mul_le_mul_of_nonneg_right (root_step hσ G) hW
  simp only [Pi.sub_apply] at h
  unfold Phi at *
  unfold s at hp hq
  linarith only [h, hp, hq, hd]

end LeanOCO.OracleRegret

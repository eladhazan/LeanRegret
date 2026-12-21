module

public import LeanOCO.OracleRegret.Gaussian
public import LeanOCO.OracleRegret.Potential

/-!
# One round of oracle FTPL

Compare the perturbed value before and after adding a cost. The second,
independent Gaussian is only a proof device. The algorithm makes one
approximate minimization call. The maximizer for the new cost is chosen
inside the pointwise proof, so it requires no measurable selection.
-/

@[expose] public section

namespace LeanOCO.OracleRegret

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set E} {L f : E → ℝ} {G ε : ℝ}

/-- Equation (14.3). The error is on the perturbed sum of the past costs. -/
structure Oracle (K : Set E) (L : E → ℝ) (ε : ℝ) [MeasurableSpace E] (m : E → E) : Prop where
  measurable : Measurable m
  mem : ∀ z, m z ∈ K
  optimal : ∀ z, ∀ u ∈ K, L (m z) - ⟪z, m z⟫ ≤ L u - ⟪z, u⟫ + ε

/-- Evaluate the two suprema in both orders to get an absolute value. -/
private theorem swap_bound (hK : IsCompact K) (hne : K.Nonempty) (hL : ContinuousOn L K)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) (z g : E) {G : ℝ}
    (ho : ∀ u ∈ K, L x - ⟪z, x⟫ ≤ L u - ⟪z, u⟫ + ε) :
    V K L z - ε + (⟪z, y⟫ - L y) + 2 * G * |⟪g, x - y⟫| ≤
      V K L (z + (2 * G) • g) + V K L (z + (-(2 * G)) • g) := by
  obtain ⟨u, hu, eu⟩ := V_eq hK hne hL z
  have hv := ho u hu
  have pair (a b : E) (ha : a ∈ K) (hb : b ∈ K) :=
    add_le_add (le_V hK hne hL (z + (2 * G) • g) ha)
      (le_V hK hne hL (z + (-(2 * G)) • g) hb)
  have p := pair x y hx hy
  have q := pair y x hy hx
  rw [eu, inner_sub_right]
  simp only [inner_add_left, real_inner_smul_left] at p q
  rcases le_total 0 (⟪g, x⟫ - ⟪g, y⟫) with h | h
  · rw [abs_of_nonneg h]
    linarith only [hv, p]
  · rw [abs_of_nonpos h]
    linarith only [hv, q]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : E → E}

theorem Oracle.integrable_cost (hm : Oracle K L ε m) (hK : IsCompact K)
    (hf : ContinuousOn f K) (a : ℝ) :
    Integrable (fun g : E => f (m (a • g))) (stdGaussian E) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  have hmeas : Measurable (fun g : E => (⟨m (a • g), hm.mem _⟩ : K)) :=
    (hm.measurable.comp (measurable_const.smul measurable_id)).subtype_mk
  exact Integrable.of_bound
    ((continuousOn_iff_continuous_domRestrict.mp hf).measurable.comp hmeas).aestronglyMeasurable
    C (Filter.Eventually.of_forall fun _ => hC _ (hm.mem _))

/-- Hold the actual perturbation fixed and integrate out the independent auxiliary one. -/
private theorem compare_fixed (hK : IsCompact K) (hne : K.Nonempty)
    (hL : ContinuousOn L K) (hf : ContinuousOn f K) (hG : 0 ≤ G)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, |f x - f y| ≤ G * ‖x - y‖)
    (hm : Oracle K L ε m) (z : E)
    (hi : Integrable (fun g : E =>
      V K L (z + (2 * G) • g) + V K L (z + (-(2 * G)) • g)) (stdGaussian E)) :
    f (m z) + V K (L + f) z + V K L z - ε ≤
      ∫ g : E, V K L (z + (2 * G) • g) + V K L (z + (-(2 * G)) • g) ∂stdGaussian E := by
  obtain ⟨y, hy, ey⟩ := V_eq hK hne (hL.add hf) z
  let x := m z
  have hx : x ∈ K := hm.mem _
  have ig : Integrable (id : E → E) (stdGaussian E) :=
    IsGaussian.memLp_two_id.integrable (by norm_num)
  have ip : Integrable (fun g : E => |⟪g, x - y⟫|) (stdGaussian E) :=
    (ig.inner_const (𝕜 := ℝ) (x - y)).abs
  let c := V K L z - ε + (⟪z, y⟫ - L y)
  have h := integral_mono (integrable_const c |>.add (ip.const_mul (2 * G))) hi
    (fun g => swap_bound hK hne hL hx hy z g (G := G) (hm.optimal z))
  simp only [Pi.add_apply, integral_add (integrable_const c) (ip.const_mul (2 * G)),
    integral_const_mul, integral_const, probReal_univ, one_smul, c] at h
  have hfxy := (le_abs_self _).trans (hlip x hx y hy)
  have habs := mul_le_mul_of_nonneg_left (gaussian_abs_lower (x - y)) hG
  rw [ey, Pi.add_apply]
  change f x + _ + _ - ε ≤ _
  linarith only [h, hfxy, habs]

/-- Alternative one-sided comparison using only the potential before the new loss.
The FTL–BTL proof uses the two successive potentials in `gaussian_stability`. -/
theorem gaussian_comparison (hK : IsCompact K) (hne : K.Nonempty)
    (hL : ContinuousOn L K) (hf : ContinuousOn f K) (hG : 0 ≤ G)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, |f x - f y| ≤ G * ‖x - y‖)
    (hm : Oracle K L ε m) (a : ℝ) :
    (∫ g : E, f (m (a • g)) ∂stdGaussian E) + Phi K (L + f) a + Phi K L a ≤
      2 * Phi K L (Real.sqrt (a ^ 2 + (2 * G) ^ 2)) + ε := by
  let μ := stdGaussian E
  let P (b : ℝ) (p : E × E) := V K L (a • p.1 + b • p.2)
  have aux (b : ℝ) : Integrable (P b) (μ.prod μ) ∧
      (∫ p, P b p ∂μ.prod μ) = Phi K L (Real.sqrt (a ^ 2 + b ^ 2)) :=
    gaussian_pair _ (continuous_V hK hne hL) a b (integrable_V hK hne hL _)
  obtain ⟨ip, ep⟩ := aux (2 * G)
  obtain ⟨im, em⟩ := aux (-(2 * G))
  rw [neg_sq] at em
  have isum := ip.add im
  have ic := hm.integrable_cost hK hf a
  have iold := integrable_V hK hne hL a
  have inew := integrable_V hK hne (hL.add hf) a
  have h := integral_mono_ae (((ic.add inew).add iold).sub (integrable_const ε))
    isum.integral_prod_left (by
      filter_upwards [isum.prod_right_ae] with g hg
      exact compare_fixed hK hne hL hf hG hlip hm (a • g) hg)
  rw [← integral_prod _ isum] at h
  rw [integral_sub' ((ic.add inew).add iold) (integrable_const ε),
    integral_add' (ic.add inew) iold, integral_add' ic inew, integral_const, probReal_univ,
    one_smul, integral_add' ip im, ep, em] at h
  unfold Phi at *
  linarith only [h]

end LeanOCO.OracleRegret

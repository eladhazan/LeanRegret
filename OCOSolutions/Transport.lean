module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A one-dimensional change of measure for Exercise 6.2

The perturbed observation is an increasing quadratic transformation of a
uniform random variable. Its derivative stays above 1/2. The centered
linear part of the derivative integrates to zero, leaving a second-order
error in the square of the mean.
-/

set_option autoImplicit false
noncomputable section
namespace OCOSolutions.Transport

open MeasureTheory Set

def noise : Measure ℝ := volume.restrict (Set.Ioc (0:ℝ) 1)

instance noise_prob : IsProbabilityMeasure noise := ⟨by simp [noise]⟩

private def correction (a z : ℝ) : ℝ := -1 + a*(2*z-1) - 2 * (a*(2*z-1))^2

private theorem correction_cont (a : ℝ) : Continuous (correction a) := by
  unfold correction
  fun_prop

private theorem correction_integral (a : ℝ) :
    (∫ z, correction a z ∂noise) = -1 - 2/3*a^2 := by
  let F := fun z : ℝ => (-1)*z + (a/4)*(2*z-1)^2 - (a^2/3)*(2*z-1)^3
  have hd (z : ℝ) : HasDerivAt F (correction a z) z := by
    have h := hasDerivAt_id' z
    have h' := (h.const_mul 2).sub_const 1
    convert ((h.const_mul (-1)).fun_add ((h'.fun_pow 2).const_mul (a/4))).fun_sub
      ((h'.fun_pow 3).const_mul (a^2/3)) using 1
    unfold correction
    norm_num
    ring
  unfold noise
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z)
      ((correction_cont a).intervalIntegrable _ _)]
  unfold F
  ring

private theorem complete_square {a z : ℝ} (q g : ℝ) (hJ : 1/2 ≤ 1 + a*(2*z-1)) :
    (2*q)*g + q^2 * correction a z ≤ g^2 * (1 + a*(2*z-1)) := by
  unfold correction
  linarith only [sq_nonneg ((g-q) + 2*q*(a*(2*z-1))),
    mul_nonneg (sub_nonneg.mpr hJ) (sq_nonneg (g-q))]

/-- The change-of-variables estimate holds for arbitrary bounded measurable
test functions, including discontinuous decision rules. -/
theorem square_transport (f : ℝ → ℝ) (hf : Measurable f) (B a : ℝ) (hB : 0 ≤ B)
    (hb : ∀ z, 0 ≤ f z ∧ f z ≤ B) (ha : 0 ≤ a ∧ a ≤ 1/2) :
    (∫ z, f (z - a*z*(1-z)) ∂noise)^2 ≤ (∫ z, (f z)^2 ∂noise) + 2/3 * B^2 * a^2 := by
  let h (z : ℝ) := z - a*z*(1-z)
  let J (z : ℝ) := 1 + a*(2*z-1)
  let g := f ∘ h
  let q := ∫ z, g z ∂noise
  have hc : Continuous h := by unfold h; fun_prop
  have hJc : Continuous J := by unfold J; fun_prop
  have hd (z : ℝ) : HasDerivAt h (J z) z := by
    have ht := hasDerivAt_id' z
    convert ht.fun_sub ((ht.const_mul a).fun_mul (ht.const_sub 1)) using 1
    unfold J
    ring
  have hJ (z : ℝ) (hz : z ∈ Ioc (0:ℝ) 1) : 1/2 ≤ J z ∧ J z ≤ 2 := by
    unfold J
    constructor <;> nlinarith [ha.1, ha.2, hz.1, hz.2]
  have hsub : (∫ z, g z ^ 2 * J z ∂noise) = ∫ z, (f z)^2 ∂noise := by
    have hs := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (a := (0:ℝ)) (b := 1) (g := fun z => (f z)^2) hc.continuousOn
      (fun z _ => hd z) (by
        intro z hz
        rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hz
        exact le_trans (by norm_num) (hJ z ⟨hz.1,hz.2.le⟩).1)
    rw [show h 0 = 0 by simp [h], show h 1 = 1 by simp [h],
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one] at hs
    exact hs
  have hmg : Measurable g := hf.comp hc.measurable
  have hg (z : ℝ) : 0 ≤ g z ∧ g z ≤ B := hb _
  have ig : Integrable g noise := by
    apply Integrable.of_bound hmg.aestronglyMeasurable B
    exact ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg z).1]
      exact (hg z).2
  have hu : ∀ᵐ z ∂noise, z ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have ir : Integrable (fun z => g z ^ 2 * J z) noise := by
    apply Integrable.of_bound ((hmg.pow_const 2).mul hJc.measurable).aestronglyMeasurable (B^2 * 2)
    filter_upwards [hu] with z hz
    have hj := hJ z hz
    have hj0 : 0 ≤ J z := by linarith
    change ‖g z ^ 2 * J z‖ ≤ B ^ 2 * 2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hj0)]
    exact mul_le_mul (pow_le_pow_left₀ (hg z).1 (hg z).2 _) hj.2 hj0 (pow_nonneg hB _)
  have ic : Integrable (correction a) noise :=
    (correction_cont a).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hm := integral_mono_ae ((ig.const_mul (2*q)).add (ic.const_mul (q^2))) ir
    (hu.mono (fun z hz => complete_square (a := a) (z := z) q (g z) (hJ z hz).1))
  simp only [Pi.add_apply] at hm
  rw [integral_add (ig.const_mul _) (ic.const_mul _), integral_const_mul,
    integral_const_mul, correction_integral, hsub] at hm
  have hq : q ≤ B := by
    have hq' := integral_mono ig (integrable_const B) (fun z => (hg z).2)
    rw [integral_const, probReal_univ, one_smul] at hq'
    exact hq'
  have hq0 : 0 ≤ q := integral_nonneg (fun z => (hg z).1)
  have hsq : q^2 ≤ B^2 := pow_le_pow_left₀ hq0 hq 2
  change q^2 ≤ _
  change (2*q)*q + q^2 * (-1 - 2/3*a^2) ≤ _ at hm
  linarith only [hm, mul_le_mul_of_nonneg_right hsq (sq_nonneg a)]

end OCOSolutions.Transport


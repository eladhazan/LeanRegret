module

public import OCOSolutions.Transport
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# Exercise 6.2. A mixed observation as a coin flip

For a uniform draw z the discounted observation is z − a min(z,1−z).
Each half of the input interval maps linearly to an output interval, with
breakpoint b=(1−a)/2. The two change-of-variables formulas below are for
arbitrary test functions. In particular discontinuous decisions are allowed.
-/

noncomputable section
set_option autoImplicit false
namespace OCOSolutions.Coin

open MeasureTheory Set
open OCOSolutions.Transport

/-- On the left interval the density ratio (null to alternative) is 1−a. -/
theorem coin_left (f : ℝ → ℝ) (a : ℝ) :
    (1-a) * (∫ z in (0:ℝ)..1/2, f (z - a * min z (1-z))) =
      ∫ y in (0:ℝ)..(1-a)/2, f y := by
  have he : (∫ z in (0:ℝ)..1/2, f (z - a * min z (1-z))) =
      ∫ z in (0:ℝ)..1/2, f ((1-a)*z) := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hz
    simp only [min_eq_left (show z ≤ 1-z by linarith [hz.2])]
    congr 1
    ring
  rw [he, ← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_left, mul_zero,
      show (1-a)*(1/2) = (1-a)/2 by ring]

/-- On the right interval the density ratio (null to alternative) is 1+a. -/
theorem coin_right (f : ℝ → ℝ) (a : ℝ) :
    (1+a) * (∫ z in (1/2:ℝ)..1, f (z - a * min z (1-z))) =
      ∫ y in (1-a)/2..1, f y := by
  have he : (∫ z in (1/2:ℝ)..1, f (z - a * min z (1-z))) =
      ∫ z in (1/2:ℝ)..1, f ((1+a)*z-a) := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1)] at hz
    simp only [min_eq_right (show 1-z ≤ z by linarith [hz.1])]
    congr 1
    ring
  rw [he, ← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_sub,
      show (1+a)*(1/2)-a = (1-a)/2 by ring, show (1+a)*1-a = 1 by ring]

/-- The conditional relative entropy of the biased coin against a fair one. -/
theorem coin_kl (a : ℝ) (ha : 0 ≤ a ∧ a ≤ 1/2) :
    (1-a)/2 * Real.log (1-a) + (1+a)/2 * Real.log (1+a) ≤ a^2 := by
  have hl : 0 < 1-a := by linarith [ha.2]
  have hr : 0 < 1+a := by linarith [ha.1]
  linarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hl) hl.le,
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr) hr.le]

/-- The area under the triangular discount is ε/4. -/
theorem mean_discount (ε : ℝ) : (∫ z, ε * min z (1-z) ∂noise) = ε/4 := by
  have hc : Continuous (fun z : ℝ => min z (1-z)) := by fun_prop
  have hl : (∫ z in (0:ℝ)..1/2, min z (1-z)) = ∫ z in (0:ℝ)..1/2, z := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hz
    exact min_eq_left (by linarith [hz.2])
  have hr : (∫ z in (1/2:ℝ)..1, min z (1-z)) = ∫ z in (1/2:ℝ)..1, 1-z := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1)] at hz
    exact min_eq_right (by linarith [hz.1])
  rw [integral_const_mul, noise, ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ (1/2))
        (hc.intervalIntegrable _ _), hl, hr,
      intervalIntegral.integral_sub intervalIntegrable_const (continuous_id'.intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_id, integral_id, smul_eq_mul]
  ring

private theorem int_bound {f : ℝ → ℝ} {B : ℝ} (hf : Measurable f)
    (hb : ∀ z, 0 ≤ f z ∧ f z ≤ B) (l r : ℝ) : IntervalIntegrable f volume l r := by
  rw [intervalIntegrable_iff, IntegrableOn, uIoc]
  apply Integrable.of_bound hf.aestronglyMeasurable B
  exact ae_of_all _ fun z => by
    rw [Real.norm_of_nonneg (hb z).1]
    exact (hb z).2

/-- Jensen's inequality on an interval of length 1/2. -/
private theorem half_square {g : ℝ → ℝ} {l r : ℝ} (h : r-l = 1/2)
    (hg : IntervalIntegrable g volume l r)
    (hs : IntervalIntegrable (fun z => g z ^ 2) volume l r) :
    2 * (∫ z in l..r, g z)^2 ≤ ∫ z in l..r, g z ^ 2 := by
  let q := ∫ z in l..r, g z
  have hi : IntervalIntegrable (fun _ => 4*q^2) volume l r := intervalIntegrable_const
  have hm := intervalIntegral.integral_mono_on (by linarith : l ≤ r)
    ((hg.const_mul (4*q)).sub hi) hs (fun z _ => by
      change (4*q)*g z - 4*q^2 ≤ g z^2
      linarith only [sq_nonneg (g z - 2*q)])
  rw [intervalIntegral.integral_sub (hg.const_mul _) hi, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, h] at hm
  unfold q at hm
  linarith only [hm]

/-- A one-step comparison for any bounded measurable continuation. -/
theorem square_transport (f : ℝ → ℝ) (hf : Measurable f) (B a : ℝ) (_hB : 0 ≤ B)
    (hb : ∀ z, 0 ≤ f z ∧ f z ≤ B) (ha : 0 ≤ a ∧ a ≤ 1/2) :
    (∫ z, f (z - a * min z (1-z)) ∂noise)^2 ≤
      (∫ z, (f z)^2 ∂noise) + B^2 * a^2 := by
  let g (z : ℝ) := f (z - a * min z (1-z))
  have hg : Measurable g := hf.comp
    (show Continuous (fun z : ℝ => z - a * min z (1-z)) by fun_prop).measurable
  have bg (z : ℝ) : 0 ≤ g z ∧ g z ≤ B := hb _
  have iG := int_bound hg bg
  have iG2 := int_bound (hg.pow_const 2) (B := B^2)
    (fun z => ⟨sq_nonneg _, pow_le_pow_left₀ (bg z).1 (bg z).2 2⟩)
  have iF2 := int_bound (hf.pow_const 2) (B := B^2)
    (fun z => ⟨sq_nonneg _, pow_le_pow_left₀ (hb z).1 (hb z).2 2⟩)
  have hl := half_square (l := 0) (r := 1/2) (by norm_num) (iG _ _) (iG2 _ _)
  have hr := half_square (l := 1/2) (r := 1) (by norm_num) (iG _ _) (iG2 _ _)
  let L := ∫ z in (0:ℝ)..1/2, g z
  let R := ∫ z in (1/2:ℝ)..1, g z
  have hq : (∫ z, g z ∂noise) = L+R := by
    rw [noise, ← intervalIntegral.integral_of_le zero_le_one]
    exact (intervalIntegral.integral_add_adjacent_intervals (iG _ _) (iG _ _)).symm
  have hsq : (L+R)^2 ≤ B^2 := by
    rw [← hq]
    have ig : Integrable g noise := (iG 0 1).1
    have hq' := integral_mono ig (integrable_const B) (fun z => (bg z).2)
    rw [integral_const, probReal_univ, one_smul] at hq'
    exact pow_le_pow_left₀ (integral_nonneg (fun z => (bg z).1)) hq' 2
  have hfl : (1-a) * (∫ z in (0:ℝ)..1/2, g z^2) = ∫ y in (0:ℝ)..(1-a)/2, f y^2 :=
    coin_left (fun y => f y^2) a
  have hfr : (1+a) * (∫ z in (1/2:ℝ)..1, g z^2) = ∫ y in (1-a)/2..1, f y^2 :=
    coin_right (fun y => f y^2) a
  have ht : (∫ z, f z^2 ∂noise) =
      (1-a) * (∫ z in (0:ℝ)..1/2, g z^2) + (1+a) * (∫ z in (1/2:ℝ)..1, g z^2) := by
    rw [noise, ← intervalIntegral.integral_of_le zero_le_one, hfl, hfr]
    exact (intervalIntegral.integral_add_adjacent_intervals (iF2 _ _) (iF2 _ _)).symm
  change (∫ z, g z ∂noise)^2 ≤ _
  rw [hq, ht]
  change 2*L^2 ≤ _ at hl
  change 2*R^2 ≤ _ at hr
  linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ 1-a by linarith [ha.2]),
    mul_le_mul_of_nonneg_left hr (show 0 ≤ 1+a by linarith [ha.1]),
    mul_le_mul_of_nonneg_right hsq (sq_nonneg a), sq_nonneg ((1-a)*L-(1+a)*R)]

/-- The forecast for one future round is bounded by one. -/
theorem square_coin (f : ℝ → ℝ) (hf : Measurable f) (a : ℝ)
    (hb : ∀ z, 0 ≤ f z ∧ f z ≤ 1) (ha : 0 ≤ a ∧ a ≤ 1/2) :
    (∫ z, f (z - a * min z (1-z)) ∂noise)^2 ≤ (∫ z, (f z)^2 ∂noise) + a^2 := by
  simpa only [one_pow, one_mul] using square_transport f hf 1 a zero_le_one hb ha

end OCOSolutions.Coin

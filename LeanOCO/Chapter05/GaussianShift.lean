module

public import LeanOCO.Chapter05.FPL
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# Gaussian translation in L¹

A standard Gaussian and its translate by v have Hellinger affinity
exp (-‖v‖² / 8). Complete the square at the midpoint and integrate
a scalar Young inequality to obtain the sensitivity in §5.5.
-/

@[expose] public section

namespace LeanOCO.Chapter05.FPL

open MeasureTheory

private theorem root_gap (a b t : ℝ) :
    t * |a ^ 2 - b ^ 2| ≤ (1 + t ^ 2 / 2) * (a ^ 2 + b ^ 2) - 2 * (a * b) := by
  rcases le_total (b ^ 2) (a ^ 2) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith only [sq_nonneg (a - b - t / 2 * (a + b)), sq_nonneg (t * (a - b))]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith only [sq_nonneg (b - a - t / 2 * (a + b)), sq_nonneg (t * (a - b))]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem gaussian_midpoint {p : E → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hp : ∀ x, p x = c * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)) (x v : E) :
    Real.sqrt (p x) * Real.sqrt (p (x - v)) =
      Real.exp (-(‖v‖ ^ 2) / 8) * p (x - (1 / 2 : ℝ) • v) := by
  simp only [hp]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have key : -(1 / 2 : ℝ) * ‖x‖ ^ 2 + -(1 / 2 : ℝ) * ‖x - v‖ ^ 2 =
      2 * (-(‖v‖ ^ 2) / 8 + -(1 / 2 : ℝ) * ‖x - (1 / 2 : ℝ) • v‖ ^ 2) := by
    rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right,
      norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    ring
  have hh := congrArg Real.exp key
  rw [Real.exp_add, two_mul, Real.exp_add, Real.exp_add] at hh
  linear_combination c ^ 2 * hh

/-- The bound uses the integral of the absolute density difference,
with no factor 1/2 in the definition of sensitivity. -/
theorem gaussian_translation [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddRightInvariant] {p : E → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hp : ∀ x, p x = c * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2))
    (hi : Integrable p μ) (hm : ∫ x, p x ∂μ = 1) (v : E) :
    (∫ x, |p x - p (x - v)| ∂μ) ≤ ‖v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  have pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hn (x : E) : 0 ≤ p x := by rw [hp]; positivity
  have hs (w : E) : Integrable (fun x => p (x - w)) μ := by
    simpa only [sub_eq_add_neg, Function.comp_def] using
      (measurePreserving_add_right μ (-w)).integrable_comp_of_integrable hi
  have mass (w : E) : (∫ x, p (x - w) ∂μ) = 1 := by
    simpa only [sub_eq_add_neg, Function.comp_def, hm] using
      (measurePreserving_add_right μ (-w)).integral_comp
        (MeasurableEquiv.addRight (-w)).measurableEmbedding p
  let t := ‖v‖ / 2
  let m := (1 / 2 : ℝ) • v
  let b := 2 * Real.exp (-(‖v‖ ^ 2) / 8)
  have hpoint (x : E) : t * |p x - p (x - v)| ≤
      (1 + t ^ 2 / 2) * (p x + p (x - v)) - b * p (x - m) := by
    have h := root_gap (Real.sqrt (p x)) (Real.sqrt (p (x - v))) t
    rw [Real.sq_sqrt (hn _), Real.sq_sqrt (hn _), gaussian_midpoint hc hp x v] at h
    simpa only [b, m, mul_assoc] using h
  have h := integral_mono ((hi.sub (hs v)).abs.const_mul t)
    (((hi.add (hs v)).const_mul (1 + t ^ 2 / 2)).sub ((hs m).const_mul b)) hpoint
  change (∫ x, t * |p x - p (x - v)| ∂μ) ≤
    ∫ x, (1 + t ^ 2 / 2) * (p x + p (x - v)) - b * p (x - m) ∂μ at h
  have hsum : Integrable (fun x => p x + p (x - v)) μ := hi.add (hs v)
  rw [integral_const_mul, integral_sub (hsum.const_mul (1 + t ^ 2 / 2))
    ((hs m).const_mul b), integral_const_mul, integral_const_mul,
    integral_add hi (hs v), hm, mass v, mass m] at h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ‖v‖ / 2)
  unfold t b at h
  nlinarith only [h, Real.add_one_le_exp (-(‖v‖ ^ 2) / 8)]

end LeanOCO.Chapter05.FPL

module

public import LeanOCO.Chapter05.GaussianMoment
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Gaussian perturbations in the oracle comparison

A linear combination of two independent standard Gaussian vectors has the
root-sum-of-squares scale. The expected absolute projection onto a given
direction controls its norm. Neither fact requires positive dimension.
-/

@[expose] public section

namespace LeanOCO.OracleRegret

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Combining two independent perturbations adds their variances. -/
theorem gaussian_add_law (a b : ℝ) :
    ((stdGaussian E).prod (stdGaussian E)).map (fun p : E × E ↦ a • p.1 + b • p.2) =
      (stdGaussian E).map (fun g : E ↦ Real.sqrt (a ^ 2 + b ^ 2) • g) := by
  have h : ((stdGaussian E).prod (stdGaussian E)).map
        (fun p : E × E ↦ a • p.1 + b • p.2) =
      ((stdGaussian E).map (a • ·)) ∗ ((stdGaussian E).map (b • ·)) := by
    rw [Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [h]
  apply Measure.ext_of_charFun
  funext t
  simp only [charFun_conv, charFun_map_smul, charFun_stdGaussian, norm_smul, Real.norm_eq_abs,
    ← Complex.exp_add, ← Complex.ofReal_pow, mul_pow, sq_abs,
    Real.sq_sqrt (show 0 ≤ a ^ 2 + b ^ 2 by positivity)]
  congr 1
  push_cast
  ring

/-- Integrability and change of variables for the two Gaussian perturbations
used in the Gaussian stability proof. -/
theorem gaussian_pair (v : E → ℝ) (hv : Continuous v) (a b : ℝ)
    (hi : Integrable (fun g : E ↦ v (Real.sqrt (a ^ 2 + b ^ 2) • g)) (stdGaussian E)) :
    Integrable (fun p : E × E ↦ v (a • p.1 + b • p.2))
      ((stdGaussian E).prod (stdGaussian E)) ∧
    (∫ p : E × E, v (a • p.1 + b • p.2) ∂(stdGaussian E).prod (stdGaussian E)) =
      ∫ g : E, v (Real.sqrt (a ^ 2 + b ^ 2) • g) ∂stdGaussian E := by
  have h : Measurable (fun p : E × E ↦ a • p.1 + b • p.2) := by fun_prop
  constructor
  · apply (integrable_map_measure hv.aestronglyMeasurable h.aemeasurable).mp
    rw [gaussian_add_law]
    exact (integrable_map_measure hv.aestronglyMeasurable (by fun_prop)).mpr hi
  · rw [← integral_map h.aemeasurable hv.aestronglyMeasurable, gaussian_add_law,
      integral_map (by fun_prop) hv.aestronglyMeasurable]

/-- Projection of a standard Gaussian onto an arbitrary vector. -/
theorem gaussian_inner_law (u : E) :
    (stdGaussian E).map (fun g : E ↦ ⟪g, u⟫) =
      (gaussianReal 0 1).map (fun x : ℝ ↦ ‖u‖ * x) := by
  apply Measure.ext_of_charFun
  funext t
  have h : charFun ((stdGaussian E).map (fun g : E ↦ ⟪g, u⟫)) t =
      charFun (stdGaussian E) (t • u) := by
    rw [charFun_apply_real, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    simp [inner_smul_right]
  rw [h, charFun_stdGaussian, charFun_map_mul, charFun_gaussianReal]
  simp only [norm_smul, Real.norm_eq_abs, ← Complex.ofReal_pow, mul_pow, sq_abs,
    Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one, one_mul]
  congr 1
  push_cast
  ring

/-- The absolute first moment, computed by folding the density at zero. -/
theorem gaussianReal_abs_integral :
    (∫ x : ℝ, |x| ∂gaussianReal 0 1) = 2 * (Real.sqrt (2 * Real.pi))⁻¹ := by
  have h : (∫ x : ℝ in Set.Ioi 0, x * Real.exp (-(1 / 2) * x ^ 2)) = 1 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_pow]
    rw [integral_mul_cexp_neg_mul_sq (by norm_num)]
    norm_num
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hp (x : ℝ) : gaussianPDFReal 0 1 x • |x| =
      (Real.sqrt (2 * Real.pi))⁻¹ * (|x| * Real.exp (-(1 / 2) * |x| ^ 2)) := by
    simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero, sq_abs]
    rw [show -(x ^ 2) / 2 = -(1 / 2) * x ^ 2 by ring]
    ring
  simp_rw [hp]
  rw [integral_const_mul, integral_comp_abs (f := fun x ↦ x * Real.exp (-(1 / 2) * x ^ 2)), h]
  ring

/-- The stability estimate uses the lower bound 3/4 on the absolute first moment. -/
theorem gaussian_abs_stability (u : E) :
    3 * ‖u‖ ≤ 4 * ∫ g : E, |⟪g, u⟫| ∂stdGaussian E := by
  have h : (∫ g : E, |⟪g, u⟫| ∂stdGaussian E) =
      ‖u‖ * (2 * (Real.sqrt (2 * Real.pi))⁻¹) := by
    rw [← integral_map (φ := fun g : E ↦ ⟪g, u⟫) (f := fun x : ℝ ↦ |x|)
      (by fun_prop) (by fun_prop), gaussian_inner_law, integral_map (by fun_prop) (by fun_prop)]
    simp_rw [abs_mul, abs_of_nonneg (norm_nonneg u)]
    rw [integral_const_mul, gaussianReal_abs_integral]
  rw [h]
  have hs : Real.sqrt (2 * Real.pi) ≤ 8 / 3 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_d2]⟩
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hs (norm_nonneg u)]

/-- Doubling the absolute Gaussian projection dominates the length in expectation. -/
theorem gaussian_abs_lower (u : E) :
    ‖u‖ ≤ 2 * ∫ g : E, |⟪g, u⟫| ∂stdGaussian E := by
  linarith only [gaussian_abs_stability u, norm_nonneg u]

end LeanOCO.OracleRegret

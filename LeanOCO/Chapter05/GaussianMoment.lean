module

public import LeanOCO.Chapter05.FPL
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Standard Gaussian perturbations for FPL

Identify the Euclidean density with Mathlib's standard Gaussian by its characteristic
function. The trace of its covariance gives the second moment of the norm, hence
the first moment bound in §5.5.1 and Exercise 6.
-/

@[expose] public section

namespace LeanOCO.Chapter05.FPL

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace

noncomputable def gaussianScale (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : ℝ :=
  ((Real.pi / (1 / 2 : ℝ)) ^ (finrank ℝ E / 2 : ℝ))⁻¹

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def gaussianDensity (x : E) : ℝ :=
  gaussianScale E * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)

variable (E) in
theorem gaussianScale_pos : 0 < gaussianScale E := by
  unfold gaussianScale
  positivity

theorem gaussianDensity_pos (x : E) : 0 < gaussianDensity x :=
  mul_pos (gaussianScale_pos E) (Real.exp_pos _)

variable (E) [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem gaussian_mass : ∫ x : E, gaussianDensity x = 1 := by
  unfold gaussianDensity gaussianScale
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num)]
  exact inv_mul_cancel₀ (by positivity)

theorem gaussian_integrable : Integrable (gaussianDensity (E := E)) :=
  integrable_of_integral_eq_one (gaussian_mass E)

private theorem gaussian_probability : IsProbabilityMeasure (law volume (gaussianDensity (E := E))) := by
  apply isProbabilityMeasure_iff_real.mpr
  have h : (∫ _ : E, (1 : ℝ) ∂law volume gaussianDensity) = 1 := by
    unfold law
    rw [integral_withDensity_eq_integral_toReal_smul₀
      (gaussian_integrable E).aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))]
    simp only [ENNReal.toReal_ofReal (gaussianDensity_pos _).le, smul_eq_mul, mul_one]
    exact gaussian_mass E
  simpa only [integral_const, smul_eq_mul, mul_one] using h

open Complex in
private theorem gaussian_fourier (t : E) :
    (∫ x : E, (gaussianDensity x : ℂ) * exp (↑⟪x, t⟫ * I)) =
      exp (-(‖t‖ : ℂ) ^ 2 / 2) := by
  have scale : (gaussianScale E : ℂ) *
      ((↑Real.pi / (1 / 2 : ℂ)) ^ (finrank ℝ E / 2 : ℂ)) = 1 := by
    have h : gaussianScale E *
        ((Real.pi / (1 / 2 : ℝ)) ^ (finrank ℝ E / 2 : ℝ)) = 1 := by
      unfold gaussianScale
      exact inv_mul_cancel₀ (by positivity)
    simpa only [ofReal_mul, ofReal_cpow (show 0 ≤ Real.pi / (1 / 2 : ℝ) by positivity), ofReal_div, ofReal_natCast,
      ofReal_ofNat, ofReal_one] using congrArg ofReal h
  have e (x : E) : (gaussianDensity x : ℂ) * exp (↑⟪x, t⟫ * I) =
      (gaussianScale E : ℂ) * exp (-(1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2 + I * ↑⟪t, x⟫) := by
    rw [gaussianDensity, ofReal_mul, ofReal_exp, ofReal_mul, ofReal_neg, ofReal_div,
      ofReal_one, ofReal_ofNat, ofReal_pow, mul_assoc, ← exp_add, real_inner_comm x t,
      mul_comm _ I]
  simp_rw [e]
  rw [integral_const_mul, GaussianFourier.integral_cexp_neg_mul_sq_norm_add
    (show 0 < (1 / 2 : ℂ).re by norm_num) I t, ← mul_assoc, scale, one_mul, I_sq]
  congr 1
  ring

/-- The normalized Gaussian density gives Mathlib's standard Gaussian law. -/
theorem gaussian_law : law volume gaussianDensity = stdGaussian E := by
  let := gaussian_probability E
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_stdGaussian, charFun_apply]
  unfold law
  rw [integral_withDensity_eq_integral_toReal_smul₀
    (gaussian_integrable E).aemeasurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (gaussianDensity_pos _).le, Complex.real_smul]
  exact gaussian_fourier E t

/-- Parseval's identity and the identity covariance matrix. -/
theorem gaussian_sq_moment :
    (∫ x : E, ‖x‖ ^ 2 ∂stdGaussian E) = (finrank ℝ E : ℝ) := by
  let b := stdOrthonormalBasis ℝ E
  have coord (i : Fin (finrank ℝ E)) :
      (∫ x : E, ⟪b i, x⟫ ^ 2 ∂stdGaussian E) = 1 := by
    have h := covarianceBilin_apply (μ := stdGaussian E) IsGaussian.memLp_two_id (b i) (b i)
    have hi : covarianceBilin (stdGaussian E) (b i) (b i) = 1 := by
      rw [covarianceBilin_stdGaussian]
      change ⟪b i, b i⟫ = 1
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
    simpa only [id_eq, integral_id_stdGaussian, sub_zero, ← pow_two] using h.symm.trans hi
  simp_rw [← b.sum_sq_inner_right]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_of_integral_eq_one (coord i))]
  simp [coord]

private theorem gaussian_variance :
    variance (fun x : E ↦ ‖x‖) (stdGaussian E) =
      (finrank ℝ E : ℝ) - (∫ x : E, ‖x‖ ∂stdGaussian E) ^ 2 := by
  have h : MemLp (fun x : E ↦ ‖x‖) 2 (stdGaussian E) := IsGaussian.memLp_two_id.norm
  rw [variance_eq_sub h]
  simp only [Pi.pow_apply, gaussian_sq_moment]

theorem gaussian_moment : (∫ x : E, ‖x‖ ∂stdGaussian E) ≤ Real.sqrt (finrank ℝ E) := by
  have h := variance_nonneg (fun x : E ↦ ‖x‖) (stdGaussian E)
  rw [gaussian_variance] at h
  exact Real.le_sqrt_of_sq_le (sub_nonneg.mp h)

/-- In positive dimension the norm is not almost surely constant. -/
theorem gaussian_moment_lt [Nontrivial E] :
    (∫ x : E, ‖x‖ ∂stdGaussian E) < Real.sqrt (finrank ℝ E) := by
  refine (gaussian_moment E).lt_of_ne fun he ↦ ?_
  have hv : variance (fun x : E ↦ ‖x‖) (stdGaussian E) = 0 := by
    rw [gaussian_variance, he, Real.sq_sqrt (by positivity), sub_self]
  have hm : MemLp (fun x : E ↦ ‖x‖) 2 (stdGaussian E) := IsGaussian.memLp_two_id.norm
  have ha := ae_eq_integral_of_variance_eq_zero hm hv
  change ∀ᵐ x : E ∂stdGaussian E, ‖x‖ = ∫ y : E, ‖y‖ ∂stdGaussian E at ha
  rw [he, ← gaussian_law] at ha
  unfold law at ha
  rw [ae_withDensity_iff' (gaussian_integrable E).aemeasurable.ennreal_ofReal] at ha
  have hvol : (fun x : E ↦ ‖x‖) =ᵐ[volume] fun _ ↦ Real.sqrt (finrank ℝ E) := by
    filter_upwards [ha] with x hx
    exact hx (ENNReal.ofReal_pos.mpr (gaussianDensity_pos x)).ne'
  have hevery := Measure.eq_of_ae_eq hvol continuous_norm continuous_const
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  exact hx (norm_eq_zero.mp (by
    simpa only [norm_zero] using (congrFun hevery x).trans (congrFun hevery 0).symm))

end LeanOCO.Chapter05.FPL

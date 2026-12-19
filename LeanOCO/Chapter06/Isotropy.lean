module

public import LeanOCO.Chapter06.Sphere

/-!
# First and second moments of a uniform direction

The sphere identity of §6.3.2 recovers every affine gradient exactly.
Taking a constant objective gives centering. The linear case gives the
isotropy identity used in the one-point estimator for linear losses.
-/

@[expose] public section

namespace LeanOCO.Chapter06

open MeasureTheory Metric Chapter02

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
local notation "UnitS" => sphere (0 : E) 1
local notation "dim" => Module.finrank ℝ

omit [Nontrivial E] in
/-- Translating the averaging ball changes the affine objective by exactly
the linear part applied to the translation. Its gradient remains w. -/
theorem ballSmooth_affine_gradient (w : E) (c : ℝ) (x : E) :
    HasGradientAt (ballSmooth μ 1 (fun z => inner ℝ w z + c)) w x := by
  let : ProperSpace E := FiniteDimensional.proper_real E
  let S := closedBall (0 : E) 1
  let d := (∫ z in S, inner ℝ w z + c ∂μ) / μ.real S
  have he : ballSmooth μ 1 (fun z => inner ℝ w z + c) = fun y => inner ℝ w y + d := by
    funext y
    rw [ballSmooth_center]
    have hi {g : E → ℝ} (hg : Continuous g) : IntegrableOn g S μ :=
      hg.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    simp only [inner_add_right, add_assoc]
    rw [integral_add (hi continuous_const) (hi (by fun_prop)), setIntegral_const,
      smul_eq_mul, add_div, mul_div_cancel_left₀ _ (ball_volume_pos μ one_pos).ne']
  rw [he, hasGradientAt_iff_hasFDerivAt]
  exact ((InnerProductSpace.toDual ℝ E w).hasFDerivAt (x := x)).add_const d

/-- Uniform one-point reconstruction of the linear part of an affine loss. -/
theorem uniformSphere_affine (w : E) (c : ℝ) :
    (∫ v : UnitS, ((dim E : ℝ) * (inner ℝ w (v : E) + c)) • (v : E) ∂uniformSphere μ) = w := by
  have hc : Continuous (fun z => inner ℝ w z + c) := by fun_prop
  have h := (sphere_gradient μ one_pos hc 0).unique (ballSmooth_affine_gradient μ w c 0)
  simpa only [one_smul, div_one, zero_add] using h

/-- The uniform direction has mean zero. -/
theorem uniformSphere_mean : (∫ v : UnitS, (v : E) ∂uniformSphere μ) = 0 := by
  have hn : (dim E : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E)).ne'
  simpa only [inner_zero_left, zero_add, mul_inv_cancel₀ hn, one_smul] using
    uniformSphere_affine μ 0 (dim E : ℝ)⁻¹

/-- The covariance of a uniform unit vector is the identity divided by the dimension. -/
theorem uniformSphere_isotropic (w : E) :
    (∫ v : UnitS, ((dim E : ℝ) * inner ℝ w (v : E)) • (v : E) ∂uniformSphere μ) = w := by
  simpa only [add_zero] using uniformSphere_affine μ w 0

end LeanOCO.Chapter06

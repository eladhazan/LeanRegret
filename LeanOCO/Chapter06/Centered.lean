module

public import LeanOCO.Chapter06.FKM
public import LeanOCO.Chapter06.Isotropy

/-!
# Sphere estimators with a baseline

Subtracting a scalar chosen before the random direction preserves the
expected gradient of the ball average. A bound on the variation from
that scalar controls the variance. For a Lipschitz function the center
value gives a bound independent of the sampling radius.
-/

@[expose] public section

namespace LeanOCO.Chapter06.FKM

open MeasureTheory Metric LeanOCO.Chapter02
open scoped NNReal Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {δ : ℝ} {G : ℝ≥0} {f : E → ℝ}

local notation "Dir" => sphere (0 : E) 1
local notation "dimE" => (Module.finrank ℝ E : ℝ)

/-- A baseline `b` may depend on the center but is fixed across directions. -/
noncomputable def centeredEstimate (δ : ℝ) (f : E → ℝ) (x : E) (b : ℝ) (v : Dir) : E :=
  estimate δ f x v - estimate δ (fun _ => b) x v

theorem centeredEstimate_eq (δ : ℝ) (f : E → ℝ) (x : E) (b : ℝ) (v : Dir) :
    centeredEstimate δ f x b v = (dimE / δ * (f (query δ x v) - b)) • (v : E) := by
  simp only [centeredEstimate, estimate, mul_sub, sub_smul]

/-- Pointwise norm bound for the center-value baseline. -/
theorem centeredEstimate_bound (hl : LipschitzWith G f) (hd : 0 < δ)
    (x : E) (v : Dir) : ‖centeredEstimate δ f x (f x) v‖ ≤ dimE * G := by
  rw [centeredEstimate_eq, norm_smul, norm_eq_of_mem_sphere, mul_one, norm_mul,
    Real.norm_of_nonneg (by positivity : 0 ≤ dimE / δ)]
  have hb := hl.norm_sub_le (query δ x v) x
  rw [query, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere, mul_one,
    Real.norm_of_nonneg hd.le] at hb
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ dimE / δ)).trans_eq ?_
  field_simp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

/-- A fixed baseline contributes a multiple of the mean direction, which is zero. -/
theorem centeredEstimate_unbiased (hf : Continuous f) (hd : 0 < δ) (x : E) (b : ℝ) :
    HasGradientAt (ballSmooth μ δ f)
      (∫ v, centeredEstimate δ f x b v ∂uniformSphere μ) x := by
  have hi : Integrable (estimate δ f x) (uniformSphere μ) := by
    apply integrable_direction
    unfold estimate query
    fun_prop
  have hj : Integrable (estimate δ (fun _ => b) x) (uniformSphere μ) := by
    apply integrable_direction
    unfold estimate
    fun_prop
  have hz : (∫ v, estimate δ (fun _ => b) x v ∂uniformSphere μ) = 0 := by
    unfold estimate
    rw [integral_smul, uniformSphere_mean, smul_zero]
  simp only [centeredEstimate, integral_sub hi hj, hz, sub_zero]
  exact sphere_gradient μ hd hf x

/-- Any uniform norm bound gives a variance bound with the squared mean removed. -/
theorem centeredEstimate_variance_le (hf : Continuous f) (hd : 0 < δ) (x : E) (b : ℝ)
    {C : ℝ} (hC : ∀ v, ‖centeredEstimate δ f x b v‖ ≤ C) :
    (∫ v, ‖centeredEstimate δ f x b v - ∇ (ballSmooth μ δ f) x‖^2 ∂uniformSphere μ) ≤
      C^2 - ‖∇ (ballSmooth μ δ f) x‖^2 := by
  let g := centeredEstimate δ f x b
  let m := ∇ (ballSmooth μ δ f) x
  let l := InnerProductSpace.toDual ℝ E m
  have he : m = ∫ v, g v ∂uniformSphere μ := (centeredEstimate_unbiased μ hf hd x b).gradient
  have hg : Continuous g := by
    unfold g centeredEstimate estimate query
    fun_prop
  have hi := integrable_direction (uniformSphere μ) hg
  have hj : Integrable (fun v => 2 * l (g v)) (uniformSphere μ) :=
    integrable_direction _ (continuous_const.mul (l.continuous.comp hg))
  let B := C^2 + ‖m‖^2
  have hz : Integrable (fun v => ‖g v - m‖^2) (uniformSphere μ) :=
    integrable_direction _ (by fun_prop)
  refine (integral_mono hz ((integrable_const B).sub hj) ?_).trans ?_
  · intro v
    change ‖g v - m‖^2 ≤ B - 2 * l (g v)
    rw [norm_sub_rev, norm_sub_sq_real]
    unfold B l
    rw [InnerProductSpace.toDual_apply_apply]
    linarith only [pow_le_pow_left₀ (norm_nonneg (g v)) (hC v) 2]
  · simp only [Pi.sub_apply]
    rw [integral_sub (integrable_const B) hj, integral_const, probReal_univ, one_smul,
      integral_const_mul, l.integral_comp_comm hi, ← he]
    unfold l B
    rw [InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq]
    change C^2 + ‖m‖^2 - 2 * ‖m‖^2 ≤ C^2 - ‖m‖^2
    linarith

/-- The center-value estimator has a variance bound uniform over all positive radii. -/
theorem centeredEstimate_variance (hl : LipschitzWith G f) (hd : 0 < δ) (x : E) :
    (∫ v, ‖centeredEstimate δ f x (f x) v - ∇ (ballSmooth μ δ f) x‖^2 ∂uniformSphere μ) ≤
      (dimE * G)^2 :=
  (centeredEstimate_variance_le μ hl.continuous hd x (f x) (centeredEstimate_bound hl hd x)).trans
    (sub_le_self _ (sq_nonneg _))

end LeanOCO.Chapter06.FKM

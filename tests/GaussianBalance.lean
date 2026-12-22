import Lean.Util.CollectAxioms
import LeanOptimization.OnlineControl.Stabilization
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.InnerProductSpace.Symmetric

/-! Exercise 4.4. Reversibility in the pointwise detailed balance formulation.
The common Gaussian transition density normalizing constant cancels. -/

open Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace LeanOptimization.OnlineControl.GaussianBalance

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : E →ₗ[ℝ] E}

def Balance (A : E →ₗ[ℝ] E) (p : E → ℝ) : Prop :=
  ∀ x y, p x * Real.exp (-(‖y - A x‖ ^ 2)/2) =
         p y * Real.exp (-(‖x - A y‖ ^ 2)/2)

def weight (A : E →ₗ[ℝ] E) (x : E) : ℝ :=
  Real.exp (-(‖x‖ ^ 2 - ‖A x‖ ^ 2)/2)

theorem necessary {p : E → ℝ} (pos : ∀ x, 0 < p x) (h : Balance A p) : A.IsSymmetric := by
  have logeq (x y : E) := congrArg Real.log (h x y)
  simp only [Real.log_mul (pos _).ne' (Real.exp_pos _).ne', Real.log_exp] at logeq
  have origin (x : E) := logeq x 0
  simp only [map_zero, sub_zero, zero_sub, norm_neg] at origin
  intro x y
  have eq := logeq x y
  rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_comm (A x) y] at eq
  linarith only [eq, origin x, origin y]

theorem sufficient (symm : A.IsSymmetric) : Balance A (weight A) := by
  intro x y
  unfold weight
  rw [← Real.exp_add, ← Real.exp_add, norm_sub_sq_real, norm_sub_sq_real,
      real_inner_comm (A x) y, symm]
  congr 1
  ring

variable [FiniteDimensional ℝ E]

/-- Norms along an orbit of a symmetric operator cannot decrease after
a non-decreasing step. Stability therefore forces strict contraction. -/
theorem contract (symm : A.IsSymmetric) (st : Stabilization.rho A < 1)
    (x : E) (hx : x ≠ 0) : ‖A x‖ < ‖x‖ := by
  by_contra! h
  have mono : Monotone fun n : ℕ => ‖(A^n) x‖ := by
    apply monotone_nat_of_le_succ
    intro n
    induction n with
    | zero => simpa using h
    | succ n ih =>
      let v := (A^n) x
      rw [pow_succ' A (n+1), Module.End.mul_apply, pow_succ', Module.End.mul_apply]
      rw [pow_succ', Module.End.mul_apply] at ih
      change ‖A v‖ ≤ ‖A (A v)‖
      rcases (norm_nonneg (A v)).eq_or_lt with hv|hv
      · rw [← hv]; exact norm_nonneg _
      apply (mul_le_mul_iff_right₀ hv).mp
      calc
        _ = ⟪A v, A v⟫ := (real_inner_self_eq_norm_mul_norm _).symm
        _ = ⟪v, A (A v)⟫ := symm _ _
        _ ≤ ‖v‖ * ‖A (A v)‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
        _ ≤ _ := mul_le_mul_of_nonneg_right ih (norm_nonneg _)
  have lim := ((Stabilization.rho_lt_one_iff A).mp st x).norm
  have hh := le_of_tendsto_of_tendsto tendsto_const_nhds lim
    (Eventually.of_forall fun n => mono (Nat.zero_le n))
  simp [hx] at hh

theorem coercive (symm : A.IsSymmetric) (st : Stabilization.rho A < 1) :
    ∃ b : ℝ, 0 < b ∧ ∀ x, b * ‖x‖^2 ≤ (‖x‖^2 - ‖A x‖^2)/2 := by
  let f (x : E) := (‖x‖^2 - ‖A x‖^2)/2
  have cf : Continuous f := ((continuous_id.norm.pow 2).sub
    (A.continuous_of_finiteDimensional.norm.pow 2)).div_const 2
  have pos (x : E) (hx : x ∈ Metric.sphere (0 : E) 1) : 0 < f x := by
    have ne : x ≠ 0 := by rintro rfl; simp at hx
    exact half_pos (sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (contract symm st x ne)))
  obtain ⟨d, hd⟩ := (isCompact_sphere (0 : E) 1).bddAbove_image
    (cf.continuousOn.inv₀ (fun x hx => (pos x hx).ne'))
  have dp : 0 < max 1 d := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨(max 1 d)⁻¹, inv_pos.mpr dp, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have hs : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm hx
  have h : (f (‖x‖⁻¹ • x))⁻¹ ≤ max 1 d :=
    (hd (Set.mem_image_of_mem _ hs)).trans (le_max_right _ _)
  have hu := (inv_le_iff_one_le_mul₀ (pos _ hs)).mp h
  have xp := norm_pos_iff.mpr hx
  simp only [f, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr xp), map_smul] at hu
  field_simp at hu ⊢
  linarith only [hu]

variable [MeasurableSpace E] [BorelSpace E]

theorem integrable_weight (symm : A.IsSymmetric) (st : Stabilization.rho A < 1) :
    Integrable (weight A) := by
  obtain ⟨b, hb, bound⟩ := coercive symm st
  have gauss : Integrable (fun x : E => Real.exp (-b * ‖x‖^2)) := by
    simpa [Complex.norm_exp, sq] using
      (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
        (b := (b : ℂ)) (by simpa) 0 (0 : E)).norm
  have cw : Continuous (weight A) := by
    unfold weight
    have := A.continuous_of_finiteDimensional
    fun_prop
  refine gauss.mono' cw.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [weight, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  linarith only [bound x]

/-- Exercise 4.4, using a normalized stationary density satisfying detailed balance. -/
theorem reversible_iff (st : Stabilization.rho A < 1) :
    (∃ p : E → ℝ, Integrable p ∧ (∫ x, p x) = 1 ∧ (∀ x, 0 < p x) ∧ Balance A p) ↔
      A.IsSymmetric := by
  constructor
  · rintro ⟨p, _, _, pos, h⟩
    exact necessary pos h
  intro symm
  have hi := integrable_weight symm st
  have cw : Continuous (weight A) := by
    unfold weight
    have := A.continuous_of_finiteDimensional
    fun_prop
  have hz : 0 < ∫ x, weight A x := integral_pos_of_integrable_nonneg_nonzero cw hi
    (fun _ => (Real.exp_pos _).le) (x := 0) (Real.exp_pos _).ne'
  refine ⟨fun x => weight A x / ∫ y, weight A y, hi.div_const _, ?_,
    fun x => div_pos (Real.exp_pos _) hz, fun x y => ?_⟩
  · rw [integral_div, div_self hz.ne']
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, sufficient symm x y]

end
end LeanOptimization.OnlineControl.GaussianBalance

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let name := ``LeanOptimization.OnlineControl.GaussianBalance.reversible_iff
  let extra := (← collectAxioms name).filter fun a => !allowed.contains a
  unless extra.isEmpty do throwError "{name} depends on additional axioms {extra}"
  logInfo "Checked the normalized Gaussian detailed balance criterion for Exercise 4.4."

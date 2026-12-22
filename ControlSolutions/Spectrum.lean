module

public import LeanControl.Stabilization
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Exercises 4.2, 4.3 and 4.6. Matrix powers and stabilizability. -/

@[expose] public section

namespace ControlSolutions.Spectrum

open Matrix Filter Topology LeanOptimization.OnlineControl.Stabilization
open scoped Matrix.Norms.Operator
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Exercise 4.2. A linear embedding lets us choose any norm on the matrix space. -/
theorem powers (A : Matrix ι ι ℝ) (f : Matrix ι ι ℝ →ₗ[ℝ] G)
    (hf : Function.Injective f) :
    (rhoMatrix A < 1 ↔ Tendsto (fun n : ℕ => A ^ n) atTop (𝓝 0)) ∧
    (1 < rhoMatrix A → Tendsto (fun n : ℕ => ‖f (A ^ n)‖) atTop atTop) :=
  ⟨rhoMatrix_lt_one_iff A, fun h => rhoMatrix_gt_one_any_norm h f hf⟩

/-- Gelfand's formula transferred from the complexification to a real matrix. -/
theorem root (A : Matrix ι ι ℝ) :
    Tendsto (fun n : ℕ => ‖A ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 (rhoMatrix A).toReal) := by
  let M := A.map Complex.ofRealHom
  have fin : spectralRadius ℂ M ≠ ⊤ :=
    (spectralRadius_le_nnnorm M).trans_lt ENNReal.coe_lt_top |>.ne
  have ht := (ENNReal.tendsto_toReal fin).comp
    (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius M)
  have eq (r : ℝ) : ‖Complex.ofRealHom r‖₊ = ‖r‖₊ := Complex.nnnorm_real r
  simp only [Function.comp_def, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)] at ht
  simpa only [M, ← Matrix.map_pow, Matrix.linfty_opNorm_def, Matrix.map_apply, eq] using! ht

private theorem root_constant {c : ℝ} (h : 0 < c) :
    Tendsto (fun n : ℕ => c ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
  simpa [Function.comp_def] using
    (Real.continuousAt_const_rpow (b := (0 : ℝ)) h.ne').tendsto.comp
      tendsto_one_div_atTop_nhds_zero_nat

private theorem upper {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E →ₗ[ℝ] G) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, ‖f x‖ ≤ c * ‖x‖ := by
  let F := f.toContinuousLinearMap
  refine ⟨‖F‖ + 1, by positivity, fun x => ?_⟩
  exact (F.le_opNorm x).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x))

/-- The root limit is the same in every norm, without submultiplicativity. -/
theorem root_any (A : Matrix ι ι ℝ) (f : Matrix ι ι ℝ →ₗ[ℝ] G)
    (hf : Function.Injective f) :
    Tendsto (fun n : ℕ => ‖f (A ^ n)‖ ^ (1 / (n : ℝ))) atTop (𝓝 (rhoMatrix A).toReal) := by
  obtain ⟨K,hK,h⟩ := f.injective_iff_antilipschitz.mp hf
  have hk : 0 < (K : ℝ) := by exact_mod_cast hK
  obtain ⟨c,hc,hup⟩ := upper f
  have lo := (root_constant (inv_pos.mpr hk)).mul (root A)
  have hi := (root_constant hc).mul (root A)
  rw [one_mul] at lo hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi (fun n => ?_) (fun n => ?_)
  · rw [← Real.mul_rpow (inv_pos.mpr hk).le (norm_nonneg _)]
    exact Real.rpow_le_rpow (by positivity) ((inv_mul_le_iff₀ hk).mpr
      (h.le_mul_norm (map_zero f) _)) (by positivity)
  · rw [← Real.mul_rpow hc.le (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hup _) (by positivity)

/-- Each factor squares to zero, but their product is a rank-one projection. -/
theorem product :
    let X : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;0,0]
    let Y : Matrix (Fin 2) (Fin 2) ℝ := !![0,0;1,0]
    rhoMatrix X = 0 ∧ rhoMatrix Y = 0 ∧ rhoMatrix (X*Y) = 1 := by
  intro X Y
  constructor
  · obtain ⟨z,hz,h⟩ := spectrum.exists_nnnorm_eq_spectralRadius (X.map Complex.ofRealHom)
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
        Matrix.det_fin_two, Algebra.algebraMap_eq_smul_one] at hz
    simp [X] at hz
    simp [rhoMatrix, ← h, hz]
  constructor
  · obtain ⟨z,hz,h⟩ := spectrum.exists_nnnorm_eq_spectralRadius (Y.map Complex.ofRealHom)
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
        Matrix.det_fin_two, Algebra.algebraMap_eq_smul_one] at hz
    simp [Y] at hz
    simp [rhoMatrix, ← h, hz]
  · have eig (z : ℂ) : z ∈ spectrum ℂ ((X*Y).map Complex.ofRealHom) ↔ z = 1 ∨ z = 0 := by
      rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
        Matrix.det_fin_two, Algebra.algebraMap_eq_smul_one]
      simp [X, Y, sub_eq_zero]
    rw [rhoMatrix, spectralRadius_eq_of_unital]
    apply le_antisymm
    · refine iSup_le fun z => iSup_le fun hz => ?_
      rcases (eig z).mp hz with rfl|rfl <;> simp
    · exact le_iSup_of_le 1 (le_iSup_of_le ((eig 1).mpr (.inl rfl)) (by simp))

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup U] [Module ℝ U]

/-- Exercise 4.6. A strict contraction already works with zero control. -/
theorem sufficient (A : E →L[ℝ] E) (B : U →ₗ[ℝ] E) (h : ‖A‖ < 1) :
    Stabilizable A.toLinearMap B := by
  apply stabilizable_of_powerStable (K := 0)
  simp only [LinearMap.comp_zero, add_zero]
  intro x
  have hstep (n : ℕ) : ‖(A.toLinearMap ^ n) x‖ ≤ ‖A‖ ^ n * ‖x‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, pow_succ' ‖A‖, mul_assoc]
      exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg A))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg A) h).mul_const ‖x‖
  rw [zero_mul] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => norm_nonneg _) hstep

/-- Full actuation allows one-step cancellation for every drift matrix. -/
theorem cancel (A : E →ₗ[ℝ] E) : Stabilizable A LinearMap.id := by
  apply stabilizable_of_powerStable (K := -A)
  simp only [LinearMap.id_comp, add_neg_cancel]
  intro x
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [zero_pow hn.ne']

theorem unnecessary :
    let I := ContinuousLinearMap.id ℝ ℝ
    ‖I‖ = 1 ∧ Stabilizable I.toLinearMap LinearMap.id :=
  ⟨ContinuousLinearMap.norm_id, cancel _⟩

end
end ControlSolutions.Spectrum

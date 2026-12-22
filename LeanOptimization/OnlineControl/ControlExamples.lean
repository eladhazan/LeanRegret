module

public import LeanOptimization.OnlineControl.Stabilization
public import LeanOptimization.OnlineControl.FiniteMemory

/-!
# The one-step control cost and the constants in Exercise 4.5
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.ControlExamples

open Matrix Filter Topology

noncomputable section

/-- Starting at zero, the scalar system x' = x + εu can reach one
in one step only with input 1/ε. -/
theorem one_step_input {ε u : ℝ} (he : 0 < ε) (reach : 0 + ε * u = 1) :
    |u| = 1 / ε := by
  rw [zero_add, mul_comm] at reach
  have hu : u = 1 / ε := (eq_div_iff he.ne').mpr reach
  rw [hu, abs_of_pos (by positivity)]

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The two-dimensional shift in the Euclidean norm. -/
def shift : Plane →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap (show Plane →ₗ[ℝ] Plane from
    { toFun := fun v => !₂[v 1, 0]
      map_add' := by intro x y; ext i; fin_cases i <;> simp
      map_smul' := by intro r x; ext i; fin_cases i <;> simp })

theorem shift_norm : ‖shift‖ = 1 := by
  have eq (x : Plane) : shift x = !₂[x 1, 0] := rfl
  apply le_antisymm
  · refine shift.opNorm_le_bound zero_le_one fun v => ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp [eq, Fin.sum_univ_two, sq_nonneg]
  · have h := shift.le_opNorm !₂[0, 1]
    norm_num [eq, EuclideanSpace.norm_eq, Fin.sum_univ_two] at h
    exact h

/-- Exercise 4.5(b). The Euclidean shift has response at most two
but admits no geometric bound with the same ratio. -/
theorem shift_example :
    (∀ n, ∀ y : ℕ → Plane, ‖y 0‖ ≤ 1 →
      (∀ j < n, ‖y (j+1) - shift (y j)‖ ≤ 1) → ‖y n‖ ≤ 2) ∧
    ¬ ∃ k d : ℝ, 0 < d ∧ d ≤ 1 ∧ k/d ≤ 2 ∧
      ∀ i : ℕ, ‖shift ^ i‖ ≤ k * (1-d) ^ i := by
  apply FiniteMemory.nilpotent_ratio shift shift_norm
  intro v
  change (!₂[(0 : ℝ),0] : Plane) = 0
  ext i
  fin_cases i <;> simp

/-- Exercise 4.5(a). A bound on all forced trajectories gives strict
spectral stability even when γ = 1. -/
theorem radius_lt_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {γ : ℝ} (F : E →L[ℝ] E) (hg : 1 ≤ γ)
    (stable : ∀ n, ∀ y : ℕ → E, ‖y 0‖ ≤ 1 →
      (∀ j < n, ‖y (j+1) - F (y j)‖ ≤ 1) → ‖y n‖ ≤ γ) :
    Stabilization.rho F.toLinearMap < 1 := by
  have gp : 0 < γ := by linarith
  have nn : 0 ≤ 1-1/γ := sub_nonneg.mpr ((div_le_iff₀ gp).mpr (by simpa))
  have lt : 1-1/γ < 1 := sub_lt_self _ (by positivity)
  apply (Stabilization.rho_lt_one_iff _).mpr
  intro v
  have lim : Tendsto (fun n : ℕ => γ * (1-1/γ)^n * ‖v‖) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one nn lt).const_mul γ).mul_const ‖v‖
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun _ => norm_nonneg _) fun n => ?_
  rw [← ContinuousLinearMap.toLinearMap_pow]
  exact ((F ^ n).le_opNorm v).trans (mul_le_mul_of_nonneg_right
    (FiniteMemory.decay_of_stability F hg stable n) (norm_nonneg v))

open scoped Matrix.Norms.Operator
open Stabilization

/-- Exercise 4.5(a), with the quantitative bound. For any larger
candidate rate c, the powers divided by c^n tend to zero. -/
theorem radius_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {γ : ℝ} (F : E →L[ℝ] E) (hg : 1 ≤ γ)
    (stable : ∀ n, ∀ y : ℕ → E, ‖y 0‖ ≤ 1 →
      (∀ j < n, ‖y (j+1) - F (y j)‖ ≤ 1) → ‖y n‖ ≤ γ) :
    rho F.toLinearMap ≤ ENNReal.ofReal (1-1/γ) := by
  have gp : 0 < γ := by linarith
  have nn : 0 ≤ 1-1/γ := sub_nonneg.mpr ((div_le_iff₀ gp).mpr (by simpa))
  have fin := ((radius_lt_one F hg stable).trans_le le_top).ne
  rw [← ENNReal.ofReal_toReal fin]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_forall_gt_imp_ge_of_dense
  intro c hc
  have cp := nn.trans_lt hc
  let M := LinearMap.toMatrixAlgEquiv (stdOrthonormalBasis ℝ E).toBasis F.toLinearMap
  have hs : PowerStable (c⁻¹ • F.toLinearMap) := by
    intro v
    have lim : Tendsto (fun n : ℕ => γ * ((1-1/γ)/c)^n * ‖v‖) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg nn cp.le)
        ((div_lt_one cp).mpr hc)).const_mul γ).mul_const ‖v‖
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
      (fun _ => norm_nonneg _) fun n => ?_
    rw [smul_pow, LinearMap.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      ← ContinuousLinearMap.toLinearMap_pow]
    have ht := ((F ^ n).le_opNorm v).trans (mul_le_mul_of_nonneg_right
      (FiniteMemory.decay_of_stability F hg stable n) (norm_nonneg v))
    refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ c⁻¹ ^ n)).trans_eq ?_
    rw [div_pow, div_eq_mul_inv, inv_pow]
    ring
  have conv : Tendsto (fun n : ℕ => (c⁻¹ • M) ^ n) atTop (𝓝 0) := by
    simpa only [map_smul, M] using
      (powerStable_iff_matrix (stdOrthonormalBasis ℝ E).toBasis _).mp hs
  obtain ⟨n, hn, small⟩ := ((eventually_gt_atTop 0).and
    (conv.norm.eventually (gt_mem_nhds (by simp : ‖(0 : Matrix _ _ ℝ)‖ < 1)))).exists
  have eq (r : ℝ) : ‖Complex.ofRealHom r‖₊ = ‖r‖₊ := Complex.nnnorm_real r
  have lb : rho F.toLinearMap ^ n ≤ ENNReal.ofReal ‖M ^ n‖ := by
    change spectralRadius ℂ (M.map Complex.ofRealHom) ^ n ≤ _
    simpa only [← Matrix.map_pow, Matrix.linfty_opNorm_def, Matrix.map_apply, eq] using!
      radius_pow_le (M.map Complex.ofRealHom) hn
  have rb := ENNReal.toReal_mono ENNReal.ofReal_ne_top lb
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (norm_nonneg _)] at rb
  change ‖(c⁻¹ • M) ^ n‖ < 1 at small
  rw [smul_pow, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_pow,
    inv_mul_lt_iff₀ (by positivity), mul_one] at small
  exact le_of_not_gt fun h => (rb.trans_lt small).not_ge (pow_le_pow_left₀ cp.le h.le n)

end

end LeanOptimization.OnlineControl.ControlExamples

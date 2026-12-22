module

public import LeanOptimization.OnlineControl.Quadratic
public import LeanOptimization.OnlineControl.Stabilization

/-!
# Total cost of a stable trajectory

Hazan and Singh, *Introduction to Online Control*, Chapter 5.
The discrete Lyapunov equation gives a summable cost for a stabilizing
linear controller. Conversely, finite cost forces the state to converge
to zero when the state penalty is positive definite.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.Quadratic

open Finset Filter Topology

noncomputable section

variable {X U : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ X]
  {A : X →ₗ[ℝ] X} {B : U →ₗ[ℝ] X} {Q : Form X} {R : Form U}

private theorem joint (Q : Form X) : Continuous (fun p : X × X => Q p.1 p.2) := by
  let _ : IsModuleTopology ℝ X := isModuleTopologyOfFiniteDimensional
  exact IsModuleTopology.continuous_bilinear_of_finite_left Q

theorem form_continuous (Q : Form X) : Continuous (fun x => Q x x) :=
  (joint Q).comp (continuous_id.prodMk continuous_id)

omit [FiniteDimensional ℝ X] in
private theorem normalize_form (Q : Form X) {x : X} (hx : x ≠ 0) :
    Q (‖x‖⁻¹ • x) (‖x‖⁻¹ • x) * ‖x‖^2 = Q x x := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  have ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  field_simp

theorem PD.coercive (hq : PD Q) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖^2 ≤ Q x x := by
  rcases subsingleton_or_nontrivial X with tr | nt
  · exact ⟨1, one_pos, fun x => by simp [Subsingleton.elim x (0 : X)]⟩
  obtain ⟨v, hv, hm⟩ := (isCompact_sphere (0 : X) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) (form_continuous Q).continuousOn
  have nz : v ≠ 0 := by intro e; simp [e] at hv
  refine ⟨Q v v, hq.2 v nz, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have mem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : X) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    simpa using norm_smul_inv_norm (𝕜 := ℝ) hx
  exact (mul_le_mul_of_nonneg_right (hm mem) (sq_nonneg ‖x‖)).trans_eq
    (normalize_form Q hx)

private theorem form_bound (Q : Form X) :
    ∃ C : ℝ, ∀ x, ‖Q x x‖ ≤ C * ‖x‖^2 := by
  obtain ⟨C, hC⟩ := ((isCompact_sphere (0 : X) 1).image (form_continuous Q).norm).bddAbove
  refine ⟨C, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have mem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : X) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    simpa using norm_smul_inv_norm (𝕜 := ℝ) hx
  have hu : ‖Q (‖x‖⁻¹ • x) (‖x‖⁻¹ • x)‖ ≤ C := hC ⟨_, mem, rfl⟩
  have hu' := mul_le_mul_of_nonneg_right hu (sq_nonneg ‖x‖)
  rw [← normalize_form Q hx, norm_mul, Real.norm_of_nonneg (sq_nonneg ‖x‖)]
  exact hu'

theorem tendsto_zero_of_cost (hq : PD Q) (hr : PSD R)
    {x : ℕ → X} {u : ℕ → U} (h : Summable (fun t => Q (x t) (x t) + R (u t) (u t))) :
    Tendsto x atTop (𝓝 0) := by
  obtain ⟨c, hc, low⟩ := hq.coercive
  have root : Tendsto (fun t => Real.sqrt ((Q (x t) (x t) + R (u t) (u t)) / c))
      atTop (𝓝 0) := by
    simpa using (h.tendsto_atTop_zero.div_const c).sqrt
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds root
    (fun _ => norm_nonneg _) fun n => ?_
  apply (Real.sqrt_sq (norm_nonneg (x n))).symm.le.trans
  apply Real.sqrt_le_sqrt
  rw [le_div_iff₀ hc, mul_comm]
  exact (low (x n)).trans (le_add_of_nonneg_right (hr.2 (u n)))

/-- The discrete Lyapunov equation is solvable. Its homogeneous equation
forces the form to be unchanged under every power and hence to vanish. -/
theorem lyapunov_of_stable {M : X →ₗ[ℝ] X} (st : Stabilization.PowerStable M) (Q : Form X) :
    ∃ P : Form X, ∀ x y, P x y - P (M x) (M y) = Q x y := by
  let L : Form X →ₗ[ℝ] Form X :=
    { toFun := fun P => P - P.compl₁₂ M M
      map_add' := by
        intro P R
        ext x y
        simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.compl₁₂_apply]
        abel
      map_smul' := by
        intro c P
        ext x y
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply,
          RingHom.id_apply, smul_sub] }
  have ker (P : Form X) (hp : L P = 0) : P = 0 := by
    have fixed : P = P.compl₁₂ M M := sub_eq_zero.mp hp
    ext x y
    have eq (n : ℕ) : P ((M ^ n) x) ((M ^ n) y) = P x y := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
        exact (DFunLike.congr_fun (DFunLike.congr_fun fixed _) _).symm.trans ih
    have conv := ((joint P).tendsto _).comp ((st x).prodMk_nhds (st y))
    simp only [Function.comp_def, eq, map_zero] at conv
    exact tendsto_nhds_unique tendsto_const_nhds conv
  have inj : Function.Injective L := fun _ _ eq =>
    sub_eq_zero.mp (ker _ (by rw [map_sub, eq, sub_self]))
  obtain ⟨P, hp⟩ := LinearMap.injective_iff_surjective.mp inj Q
  exact ⟨P, fun x y => DFunLike.congr_fun (DFunLike.congr_fun hp x) y⟩

/-- A stable feedback has square-summable state. The Lyapunov differences
with identity right hand side telescope along the trajectory. -/
theorem summable_energy {M : X →ₗ[ℝ] X} (st : Stabilization.PowerStable M) (s : X) :
    Summable (fun n : ℕ => ‖(M ^ n) s‖ ^ 2) := by
  obtain ⟨P, hp⟩ := lyapunov_of_stable st (innerₗ X)
  let x := fun n : ℕ => (M ^ n) s
  let E := fun n => P (x n) (x n)
  have diff (n : ℕ) : ‖x n‖ ^ 2 = E n - E (n+1) := by
    simp only [E, x, pow_succ' M n, Module.End.mul_apply, hp]
    exact (real_inner_self_eq_norm_sq (x n)).symm
  refine ⟨E 0, (hasSum_iff_tendsto_nat_of_nonneg (fun _ => sq_nonneg _) _).mpr ?_⟩
  have conv : Tendsto E atTop (𝓝 0) := by
    simpa only [Function.comp_def, E, x, map_zero, LinearMap.zero_apply] using
      ((form_continuous P).tendsto _).comp (st s)
  change Tendsto (fun n => ∑ i ∈ range n, ‖x i‖ ^ 2) atTop (𝓝 (E 0))
  simp only [diff, sum_range_sub']
  simpa using (tendsto_const_nhds (x := E 0)).sub conv

/-- A stabilizable system has a trajectory with finite total quadratic
cost from every initial condition. The same linear feedback always works. -/
theorem stabilizable_cost (st : Stabilization.Stabilizable A B)
    (Q : Form X) (R : Form U) (s : X) :
    ∃ (x : ℕ → X) (u : ℕ → U), x 0 = s ∧ (∀ t, x (t+1) = A (x t) + B (u t)) ∧
      Summable (fun t => Q (x t) (x t) + R (u t) (u t)) := by
  obtain ⟨K, hK⟩ := Stabilization.stabilizable_iff_powerStable.mp st
  let M := A + B.comp K
  let x := fun n : ℕ => (M ^ n) s
  refine ⟨x, fun n => K (x n), by simp [x], fun n => ?_, ?_⟩
  · simp only [x, pow_succ', Module.End.mul_apply]
    rfl
  obtain ⟨C, hC⟩ := form_bound (Q + R.compl₁₂ K K)
  exact Summable.of_norm_bounded ((summable_energy hK s).mul_left C) (fun i => hC (x i))

end
end LeanOptimization.OnlineControl.Quadratic

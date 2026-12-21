module

public import LeanOptimization.OnlineControl.MatrixAzuma
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Rectangular matrix Azuma via symmetric dilation

For a map A : U → X the dilation sends (u,x) to (Aᵀx, Au).
Its dimension is the sum of the dimensions. Its largest eigenvalue
is the operator norm of A when A is nonzero.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.MatrixAzuma

open Finset Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

noncomputable section

variable {X U : Type*} [Fintype X] [Fintype U] [DecidableEq X] [DecidableEq U]

abbrev DilationSpace (X U : Type*) := WithLp 2 (EuclideanSpace ℝ U × EuclideanSpace ℝ X)

/-- The symmetric dilation is linear in the matrix. -/
def dilate : Matrix X U ℝ →ₗ[ℝ] Module.End ℝ (DilationSpace X U) where
  toFun A := {
    toFun v := WithLp.toLp 2 ((LinearMap.adjoint A.toEuclideanLin) v.snd,
      A.toEuclideanLin v.fst)
    map_add' v w := by simp [← WithLp.toLp_add]
    map_smul' r v := by simp [← WithLp.toLp_smul] }
  map_add' A B := by
    apply LinearMap.ext
    intro v
    simp [← WithLp.toLp_add]
  map_smul' r A := by
    apply LinearMap.ext
    intro v
    simp [← WithLp.toLp_smul]

omit [DecidableEq X] in
theorem dilate_symm (A : Matrix X U ℝ) : (dilate A).IsSymmetric := by
  intro v w
  change ⟪LinearMap.adjoint A.toEuclideanLin v.snd, w.fst⟫ +
      ⟪A.toEuclideanLin v.fst, w.snd⟫ =
    ⟪v.fst, LinearMap.adjoint A.toEuclideanLin w.snd⟫ +
      ⟪v.snd, A.toEuclideanLin w.fst⟫
  rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right, add_comm]

theorem dilate_bound (A : Matrix X U ℝ) (v : DilationSpace X U) (hv : ‖v‖ = 1) :
    ‖dilate A v‖ ^ 2 ≤ ‖A‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖LinearMap.adjoint A.toEuclideanLin v.snd‖ ^ 2 +
      ‖A.toEuclideanLin v.fst‖ ^ 2 ≤ _
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have b₁ := Aᴴ.l2_opNorm_mulVec v.snd
  rw [Matrix.l2_opNorm_conjTranspose] at b₁
  refine (add_le_add (pow_le_pow_left₀ (norm_nonneg _) b₁ 2)
    (pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec v.fst) 2)).trans ?_
  rw [mul_pow, mul_pow, ← mul_add, add_comm, ← WithLp.prod_norm_sq_eq_of_L2, hv]
  simp

private theorem rayleigh_reaches {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {D : E →ₗ[ℝ] E}
    (symm : D.IsSymmetric) (x : E) (hx : x ≠ 0) {r : ℝ}
    (ge : r * ‖x‖ ^ 2 ≤ ⟪D x, x⟫) : Reaches D r := by
  let : Nontrivial E := ⟨x, 0, hx⟩
  let f (y : {z : E // z ≠ 0}) := RCLike.re ⟪D y.val, y.val⟫ / ‖y.val‖ ^ 2
  have bound : BddAbove (Set.range f) := by
    refine ⟨‖D.toContinuousLinearMap‖, ?_⟩
    rintro _ ⟨y,rfl⟩
    exact (le_abs_self _).trans (D.toContinuousLinearMap.rayleighQuotient_le_norm y.val)
  refine ⟨iSup f, symm.hasEigenvalue_iSup_of_finiteDimensional, ?_⟩
  refine le_ciSup_of_le bound ⟨x,hx⟩ ?_
  change r ≤ RCLike.re ⟪D x,x⟫ / ‖x‖ ^ 2
  rw [RCLike.re_to_real, le_div_iff₀ (pow_pos (norm_pos_iff.mpr hx) 2)]
  exact ge


omit [DecidableEq X] in
/-- A maximizing unit vector u gives the Rayleigh quotient ‖A‖ on
the pair (‖Au‖u, Au). The positive threshold rules out the zero map. -/
theorem dilate_reaches (A : Matrix X U ℝ) {r : ℝ} (hr : 0 < r) (hit : r ≤ ‖A‖) :
    Reaches (dilate A) r := by
  rcases isEmpty_or_nonempty U with h | h
  · have zero : A = 0 := Matrix.ext fun _ i => isEmptyElim i
    rw [zero, norm_zero] at hit
    exact (hr.not_ge hit).elim
  let F := A.toEuclideanLin.toContinuousLinearMap
  obtain ⟨u, hu, top⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ U) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) F.continuous.norm.continuousOn
  have unit : ‖u‖ = 1 := by simpa using hu
  have large : r ≤ ‖F u‖ := by
    refine hit.trans (ContinuousLinearMap.opNorm_le_of_unit_norm (f := F) (norm_nonneg _) ?_)
    exact fun y hy => top (by simpa using hy)
  have pos : 0 < ‖F u‖ := hr.trans_le large
  let v : DilationSpace X U := WithLp.toLp 2 (‖F u‖ • u, F u)
  have hv : ‖v‖ ^ 2 = 2 * ‖F u‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [v, norm_smul, unit, two_mul]
  have nonzero : v ≠ 0 := by
    intro vz
    rw [vz, norm_zero] at hv
    exact (by positivity : 0 < 2 * ‖F u‖ ^ 2).ne' (by simpa using hv.symm)
  apply rayleigh_reaches (dilate_symm A) v nonzero
  change r * ‖v‖ ^ 2 ≤ ⟪LinearMap.adjoint A.toEuclideanLin (F u), ‖F u‖ • u⟫ +
    ⟪A.toEuclideanLin (‖F u‖ • u), F u⟫
  rw [hv, LinearMap.adjoint_inner_left, map_smul]
  change _ ≤ ⟪F u, ‖F u‖ • F u⟫ + ⟪‖F u‖ • F u, F u⟫
  rw [real_inner_smul_right, real_inner_smul_left, real_inner_self_eq_norm_sq]
  exact (mul_le_mul_of_nonneg_right large (by positivity : 0 ≤ 2 * ‖F u‖ ^ 2)).trans_eq
    (by ring)

private theorem dilation_dim (X U : Type*) [Fintype X] [Fintype U] :
    Module.finrank ℝ (DilationSpace X U) = Fintype.card X + Fintype.card U := by
  rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ U × EuclideanSpace ℝ X)).finrank_eq,
    Module.finrank_prod, finrank_euclideanSpace, finrank_euclideanSpace, add_comm]

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    {n : ℕ} {σ ε : ℝ} {p : Ω → ℝ} {label : ℕ → Ω → ι} {Z : ℕ → Ω → Matrix X U ℝ}

/-- Rectangular matrix Azuma for a sum Z of centered, bounded increments.
The partition is arbitrary and the mass need not be uniform. -/
theorem rectangular_azuma
    (mass : ∀ ω, 0 ≤ p ω) (total : ∑ ω, p ω = 1)
    (start : ∀ ω, Z 0 ω = 0)
    (known : ∀ t < n, ∀ ω ω', label t ω = label t ω' → Z t ω = Z t ω')
    (center : ∀ t < n, ∀ j, ∑ ω with label t ω = j, p ω • (Z (t+1) ω - Z t ω) = 0)
    (bound : ∀ t < n, ∀ ω, 0 < p ω → ‖Z (t+1) ω - Z t ω‖ ≤ σ)
    (hn : 0 < n) (hσ : 0 < σ) (hε : 0 < ε) :
    (∑ ω with (n : ℝ) * ε ≤ ‖Z n ω‖, p ω) ≤
      ((Fintype.card X : ℝ) + Fintype.card U) * Real.exp (-(n : ℝ) * ε ^ 2 / (8 * σ ^ 2)) := by
  classical
  have walk : Walk n σ p label (fun t ω => dilate (Z t ω)) := by
    refine ⟨mass, total, fun ω => by rw [start, map_zero],
      fun _ _ => dilate_symm _, fun t ht a b eq => congrArg dilate (known t ht a b eq), ?_, ?_⟩
    · intro t ht j
      simpa only [map_sum, map_smul, map_sub, map_zero] using congrArg dilate (center t ht j)
    · intro t ht ω hω v hv
      rw [← map_sub]
      exact (dilate_bound _ v hv).trans (pow_le_pow_left₀ (norm_nonneg _) (bound t ht ω hω) 2)
  have tail := matrix_azuma walk hn hσ hε
  rw [dilation_dim, Nat.cast_add] at tail
  refine le_trans ?_ tail
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun ω _ _ => mass ω)
  intro ω hω
  exact mem_filter.mpr ⟨mem_univ _, dilate_reaches _ (by positivity) (mem_filter.mp hω).2⟩

end
end LeanOptimization.OnlineControl.MatrixAzuma


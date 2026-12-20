module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Algebra.Order.Star.Real

/-!
# Nuclear norm of a real rectangular matrix

The two Gram matrices have the same nonzero eigenvalues with multiplicity.
Applying spectral calculus to their square roots identifies both traces
with the sum of Mathlib's singular values.

Hazan, *Optimization for Machine Learning*, Chapter 9, and
*Introduction to Online Convex Optimization*, Chapter 7.
-/

@[expose] public section

set_option autoImplicit false

namespace LeanOptimization.MatrixTheory
open Matrix Finset
open scoped MatrixOrder

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private theorem traceRootSpectrum {A : Matrix ι ι ℝ} (ha : A.PosSemidef) :
    (CFC.sqrt A).trace = (A.charpoly.roots.map Real.sqrt).sum := by
  rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ A, ha.1.cfc_eq,
    IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self,
    Matrix.one_mul, trace_diagonal, ha.1.roots_charpoly_eq_eigenvalues]
  simp [Function.comp_def, max_eq_left (ha.eigenvalues_nonneg _)]

private theorem zeroRoots (q : Polynomial ℝ) (hq : q ≠ 0) (n : ℕ) :
    ((Polynomial.X ^ n * q).roots.map Real.sqrt).sum = (q.roots.map Real.sqrt).sum := by
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hq),
    Polynomial.roots_X_pow]
  have h : (Multiset.map Real.sqrt (n • ({0} : Multiset ℝ))).sum = 0 := by
    induction n with
    | zero => simp
    | succ k ih => simp [succ_nsmul, ih]
  simp [h]

private theorem sameEigenvalues {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F G : E →ₗ[ℝ] E}
    (hf : F.IsSymmetric) (hg : G.IsSymmetric) (he : F = G)
    {n : ℕ} (hn : Module.finrank ℝ E = n) (i : Fin n) :
    hf.eigenvalues hn i = hg.eigenvalues hn i := by
  subst G
  rfl

/-- The trace identity follows from the characteristic polynomial
identity for rectangular products. Extra zero eigenvalues contribute zero. -/
theorem gram_root_traces (X : Matrix ι κ ℝ) :
    (CFC.sqrt (X * Xᴴ)).trace = (CFC.sqrt (Xᴴ * X)).trace := by
  rw [traceRootSpectrum (posSemidef_self_mul_conjTranspose X),
    traceRootSpectrum (posSemidef_conjTranspose_mul_self X),
    ← zeroRoots _ (charpoly_monic _).ne_zero (Fintype.card κ),
    charpoly_mul_comm', zeroRoots _ (charpoly_monic _).ne_zero]

/-- Both square-root traces equal the sum of the singular values of X,
including multiplicity. No SVD is required as input. -/
theorem nuclear_trace (X : Matrix ι κ ℝ) :
    let s := X.toEuclideanLin.singularValues
    (CFC.sqrt (X * Xᴴ)).trace = ∑ i ∈ s.support, s i ∧
    (CFC.sqrt (Xᴴ * X)).trace = ∑ i ∈ s.support, s i := by
  let T := X.toEuclideanLin
  have hn : Module.finrank ℝ (EuclideanSpace ℝ κ) = Fintype.card κ := finrank_euclideanSpace
  have ha := (posSemidef_conjTranspose_mul_self X).isHermitian
  have he : (Xᴴ * X).toEuclideanLin = T.adjoint ∘ₗ T := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    exact Matrix.toLpLin_mul 2 2 2 _ _
  have hroot : (CFC.sqrt (Xᴴ * X)).trace = ∑ i ∈ T.singularValues.support, T.singularValues i := by
    rw [traceRootSpectrum (posSemidef_conjTranspose_mul_self X), ha.roots_charpoly_eq_eigenvalues₀]
    have hs : T.singularValues.support ⊆ range (Fintype.card κ) := by
      intro i hi
      exact mem_range.mpr (by
        by_contra! h
        exact (Finsupp.mem_support_iff.mp hi) (T.singularValues_of_finrank_le (hn.trans_le h)))
    rw [sum_subset hs (fun _ _ h => Finsupp.notMem_support_iff.mp h),
      ← Fin.sum_univ_eq_sum_range]
    simp only [Multiset.map_map, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq]
    change ∑ i, Real.sqrt (ha.eigenvalues₀ i) =
      ∑ i : Fin (Fintype.card κ), T.singularValues i
    refine Fintype.sum_congr _ _ (fun i => ?_)
    rw [T.singularValues_fin hn, Matrix.IsHermitian.eigenvalues₀]
    congr 1
    exact sameEigenvalues _ _ he hn i
  exact ⟨(gram_root_traces X).trans hroot, hroot⟩

end LeanOptimization.MatrixTheory

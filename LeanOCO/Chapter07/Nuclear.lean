module

public import LeanOCO.Basic
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Algebra.Order.Star.Real

/-!
# Nuclear norm and rank, Chapter 7, Exercises 1 and 2

The rank bound uses Mathlib's finitely supported sequence of singular
values. The trace formulas use the book's rectangular SVD as input.
The two factors only need orthonormal columns, and zero singular values
are allowed.
-/

@[expose] public section

namespace LeanOCO.Chapter07

open Matrix
open scoped MatrixOrder

/-- Exercise 1. If each singular value is at most one, then their sum
is bounded by the rank. This includes the zero map. -/
theorem nuclear_le_rank {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (T : E →ₗ[ℝ] F) (h : ∀ i, T.singularValues i ≤ 1) :
    (∑ i ∈ T.singularValues.support, T.singularValues i) ≤
      (Module.finrank ℝ T.range : ℝ) := by
  calc
    _ ≤ ∑ _i ∈ T.singularValues.support, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

variable {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ] [DecidableEq ρ]
variable {X : Matrix ι κ ℝ} {U : Matrix ι ρ ℝ} {V : Matrix κ ρ ℝ} {σ : ρ → ℝ}

omit [Fintype ι] [Fintype κ] in
private theorem svd_adjoint (hX : X = U * diagonal σ * Vᴴ) :
    Xᴴ = V * diagonal σ * Uᴴ := by
  rw [hX, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_mul,
    diagonal_conjTranspose, star_trivial, Matrix.mul_assoc]

private theorem svd_trace_left [DecidableEq ι] (hX : X = U * diagonal σ * Vᴴ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hs : ∀ i, 0 ≤ σ i) :
    (CFC.sqrt (X * Xᴴ)).trace = ∑ i, σ i := by
  have hp : (U * diagonal σ * Uᴴ).PosSemidef :=
    (posSemidef_diagonal_iff.mpr hs).mul_mul_conjTranspose_same U
  have hg : X * Xᴴ = (U * diagonal σ * Uᴴ) * (U * diagonal σ * Uᴴ) := by
    rw [svd_adjoint hX, hX]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V, ← Matrix.mul_assoc Uᴴ U, hV, hU]
  rw [hg, CFC.sqrt_mul_self _ hp.nonneg, trace_mul_cycle, hU, Matrix.one_mul, trace_diagonal]

/-- Exercise 2. Both Gram matrices have positive square roots whose
traces equal the sum of the singular values of a rectangular SVD. -/
theorem nuclear_trace_of_svd [DecidableEq ι] [DecidableEq κ]
    (hX : X = U * diagonal σ * Vᴴ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hs : ∀ i, 0 ≤ σ i) :
    (CFC.sqrt (X * Xᴴ)).trace = ∑ i, σ i ∧
    (CFC.sqrt (Xᴴ * X)).trace = ∑ i, σ i := by
  refine ⟨svd_trace_left hX hU hV hs, ?_⟩
  simpa only [conjTranspose_conjTranspose] using svd_trace_left (svd_adjoint hX) hV hU hs

end LeanOCO.Chapter07

module

public import LeanOptimization.SecondOrder.LogDet
public import LeanOCO.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The log determinant inequality

Hazan, *Introduction to Online Convex Optimization*, Lemma 4.7. The
spectral proof works for arbitrary positive definite A and B. It does
not require that A dominates B in the positive semidefinite order.
-/

@[expose] public section

namespace LeanOCO.Chapter04

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℝ}

/-- Factor a positive definite real matrix by taking square roots of its
eigenvalues. The factor need not itself be symmetric. -/
theorem exists_mul_conjTranspose (ha : A.PosDef) :
    ∃ C : Matrix ι ι ℝ, A = C * Cᴴ :=
  LeanOptimization.OnlineNewton.exists_mul_conjTranspose ha

/-- Summing log x ≤ x − 1 over the eigenvalues gives the tangent
inequality at the identity. -/
theorem logdet_le_trace_sub_card (ha : A.PosDef) :
    Real.log A.det ≤ A.trace - Fintype.card ι :=
  LeanOptimization.OnlineNewton.logdet_le_trace_sub_card ha

/-- Lemma 4.7. Write A⁻¹ = C Cᵀ and apply the scalar spectral bound
to Cᵀ B C, whose trace equals that of A⁻¹ B. -/
theorem trace_sub_le_logdet (ha : A.PosDef) (hb : B.PosDef) :
    Matrix.trace (A⁻¹ * (A - B)) ≤ Real.log (A.det / B.det) :=
  LeanOptimization.OnlineNewton.trace_sub_le_logdet ha hb

end LeanOCO.Chapter04

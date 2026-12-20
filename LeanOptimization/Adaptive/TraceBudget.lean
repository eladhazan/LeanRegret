module

public import LeanOptimization.Adaptive.Benchmark

/-!
# Square roots and positive definite trace budgets

For a positive definite metric X, completing the square in the inverse
metric bounds tr(X⁻¹ S²) for every symmetric S. This gives a supporting
affine bound for the trace of the square root and the unique optimal
metric for any positive trace budget. The matrices need not commute.

For singular metrics, `PSD.trace_optimum` in the Pseudoinverse module
uses a range condition and the Moore–Penrose inverse.
-/

@[expose] public section

namespace LeanOptimization.Adaptive

open Matrix
open scoped MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X S A B : Matrix ι ι ℝ}

/-- The square root of a positive definite matrix is positive definite. -/
theorem sqrt_posDef (ha : A.PosDef) : (CFC.sqrt A).PosDef := by
  apply (CFC.sqrt_nonneg A).posSemidef.posDef_iff_isUnit.mpr
  apply (isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp
  rw [CFC.sq_sqrt A ha.posSemidef.nonneg]
  exact ha.isUnit

/-- Complete the square in the inner product weighted by the inverse of X.
Equality forces S to be a scalar multiple of X. -/
theorem trace_square_gap (hx : X.PosDef) (hs : S.IsHermitian) (c : ℝ) :
    2 * c * S.trace ≤ (X⁻¹ * (S * S)).trace + c ^ 2 * X.trace ∧
    (2 * c * S.trace = (X⁻¹ * (S * S)).trace + c ^ 2 * X.trace → S = c • X) := by
  have hd := (isUnit_iff_isUnit_det X).mp hx.isUnit
  have hv : X * (X⁻¹ * S) = S := mul_nonsing_inv_cancel_left _ _ hd
  have h := trace_solve_gap hs hx.posSemidef hv c
  rw [← solved_cost_hermitian hs hx.posSemidef hv (show X * X⁻¹ * X = X by
    rw [mul_nonsing_inv X hd, one_mul])] at h
  exact ⟨h.1, h.2.mp⟩

/-- An affine upper bound on the trace of the square root at any positive
definite base point A. The argument B may be singular. -/
theorem trace_sqrt_tangent (ha : A.PosDef) (hb : 0 ≤ B) :
    2 * (CFC.sqrt B).trace ≤
      ((CFC.sqrt A)⁻¹ * B).trace + (CFC.sqrt A).trace := by
  have h := (trace_square_gap (sqrt_posDef ha) (CFC.sqrt_nonneg B).posSemidef.isHermitian 1).1
  simpa only [mul_one, one_pow, one_mul, CFC.sqrt_mul_sqrt_self _ hb] using h

/-- The positive definite minimizer of tr(X⁻¹ A) under tr(X) ≤ b is
proportional to √A. It exhausts the budget and is unique. -/
theorem optimal_trace_budget [Nonempty ι] (ha : A.PosDef) {b : ℝ} (hb : 0 < b) :
    let P := CFC.sqrt A
    let Y := (P.trace / b)⁻¹ • P
    Y.PosDef ∧ Y.trace = b ∧ (Y⁻¹ * A).trace = P.trace ^ 2 / b ∧
      ∀ X : Matrix ι ι ℝ, X.PosDef → X.trace ≤ b →
        P.trace ^ 2 / b ≤ (X⁻¹ * A).trace ∧ ((X⁻¹ * A).trace = P.trace ^ 2 / b → X = Y) := by
  let P := CFC.sqrt A
  let c := P.trace / b
  let Y := c⁻¹ • P
  have hp : P.PosDef := sqrt_posDef ha
  have hc : 0 < c := div_pos hp.trace_pos hb
  have hcb : c * b = P.trace := div_mul_cancel₀ _ hb.ne'
  have hy : Y.PosDef := hp.smul (inv_pos.mpr hc)
  have hsolve (M : Matrix ι ι ℝ) (hm : M.PosDef) (V : Matrix ι ι ℝ) (hv : M * V = P) :
      (M⁻¹ * A).trace = (Vᴴ * M * V).trace := by
    have eq := solved_cost hp.posSemidef hm.posSemidef hv (show M * M⁻¹ * M = M by
      rw [mul_nonsing_inv M ((isUnit_iff_isUnit_det M).mp hm.isUnit), one_mul])
    rw [CFC.sqrt_mul_sqrt_self _ ha.posSemidef.nonneg] at eq
    exact eq
  obtain ⟨_, _, ⟨W, hw, hval⟩, hmin⟩ := trace_budget hp.posSemidef hb
  refine ⟨hy, ?_, (hsolve Y hy W hw).trans hval, ?_⟩
  · change (c⁻¹ • P).trace = b
    rw [trace_smul, smul_eq_mul, ← hcb, inv_mul_cancel_left₀ hc.ne']
  intro M hm ht
  have hv : M * (M⁻¹ * P) = P := mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det M).mp hm.isUnit)
  obtain ⟨hl, he⟩ := hmin M _ hm.posSemidef ht hv
  rw [hsolve M hm _ hv]
  exact ⟨hl, he (fun h => hp.trace_pos.ne' (by rw [h, trace_zero]))⟩

end LeanOptimization.Adaptive

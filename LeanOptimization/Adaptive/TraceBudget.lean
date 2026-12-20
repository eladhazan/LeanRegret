module

public import LeanOptimization.Adaptive.Full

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
  let D := S - c • X
  have he : (Dᴴ * X⁻¹ * D).trace =
      (X⁻¹ * (S * S)).trace + c ^ 2 * X.trace - 2 * c * S.trace := by
    have hd := (isUnit_iff_isUnit_det X).mp hx.isUnit
    have hD : Dᴴ = D := (hs.sub (hx.isHermitian.smul (by simp [IsSelfAdjoint] : IsSelfAdjoint c))).eq
    rw [hD]
    unfold D
    rw [sub_mul, smul_mul_assoc, mul_nonsing_inv X hd, mul_sub,
      sub_mul, sub_mul, smul_mul_assoc, one_mul, mul_smul_comm,
      nonsing_inv_mul_cancel_right X S hd, smul_mul_assoc, one_mul,
      trace_sub, trace_sub, trace_sub, trace_mul_comm (S * X⁻¹) S,
      ← Matrix.mul_assoc]
    simp only [trace_smul, smul_eq_mul]
    rw [trace_mul_comm (S * S) X⁻¹]
    ring
  constructor
  · exact sub_nonneg.mp (he ▸ (hx.inv.posSemidef.conjTranspose_mul_mul_same D).trace_nonneg :
      0 ≤ (X⁻¹ * (S * S)).trace + c ^ 2 * X.trace - 2 * c * S.trace)
  intro h
  have hz : ((CFC.sqrt X⁻¹ * D)ᴴ * (CFC.sqrt X⁻¹ * D)).trace = 0 := by
    rw [conjTranspose_mul, (sqrt_posDef hx.inv).isHermitian.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc (CFC.sqrt X⁻¹), CFC.sqrt_mul_sqrt_self _ hx.inv.posSemidef.nonneg,
      ← Matrix.mul_assoc, he, h, sub_self]
  have hd := trace_conjTranspose_mul_self_eq_zero_iff.mp hz
  apply sub_eq_zero.mp
  change D = 0
  have hu := (isUnit_iff_isUnit_det _).mp (sqrt_posDef hx.inv).isUnit
  rw [← nonsing_inv_mul_cancel_left _ D hu, hd, Matrix.mul_zero]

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
  have hcost : c * P.trace = P.trace ^ 2 / b := by unfold c; rw [div_mul_eq_mul_div, sq]
  have hsq : c ^ 2 * b = c * P.trace := by rw [sq, mul_assoc, hcb]
  have he : P * P = A := CFC.sqrt_mul_sqrt_self _ ha.posSemidef.nonneg
  have hy : Y.PosDef := hp.smul (inv_pos.mpr hc)
  have hu := (isUnit_iff_isUnit_det _).mp hy.isUnit
  refine ⟨hy, ?_, ?_, ?_⟩
  · change (c⁻¹ • P).trace = b
    rw [trace_smul, smul_eq_mul, ← hcb, inv_mul_cancel_left₀ hc.ne']
  · have eq : Y * (c • P) = A := by
      unfold Y
      rw [smul_mul_assoc, mul_smul_comm, inv_smul_smul₀ hc.ne', he]
    change (Y⁻¹ * A).trace = P.trace ^ 2 / b
    rw [← eq, nonsing_inv_mul_cancel_left _ _ hu, trace_smul, smul_eq_mul, hcost]
  intro M hm ht
  obtain ⟨hl, huniq⟩ := trace_square_gap hm hp.isHermitian c
  rw [he] at hl huniq
  have htr := (mul_le_mul_of_nonneg_left ht (sq_nonneg c)).trans_eq hsq
  refine ⟨by change P.trace ^ 2 / b ≤ _; linarith only [hl, htr, hcost], ?_⟩
  intro heq
  change (M⁻¹ * A).trace = P.trace ^ 2 / b at heq
  have hy' : P = c • M := huniq (by linarith only [hl, htr, hcost, heq])
  change M = c⁻¹ • P
  exact (inv_smul_smul₀ hc.ne' M).symm.trans (congrArg (c⁻¹ • ·) hy'.symm)

end LeanOptimization.Adaptive

module

public import LeanOptimization.OnlineControl.SystemID
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Stability and the controllability Gramian

The two deterministic norm hypotheses in the sample bound of Theorem 8.1
follow from stability and strong controllability. The rank condition matters
because Lean's matrix inverse is defined even for singular matrices.
-/

@[expose] public section
namespace LeanOptimization.OnlineControl.Identification
open Finset Matrix

variable {X J : Type*} [Fintype X] [Fintype J] [DecidableEq X]

/-- A single impulse followed by zero input exhibits the norm of `A`. -/
theorem bounded_of_gain {A : Matrix X X ℝ} {γ : ℝ}
    (gain : ∀ T, HasGain (fun _ => A.toEuclideanLin.toAddMonoidHom) T γ) :
    Bounded A γ := by
  intro v
  let z := WithLp.toLp 2 v
  let y : ℕ → EuclideanSpace ℝ X := fun t =>
    if t = 0 then 0 else if t = 1 then z else A.toEuclideanLin z
  have step : ∀ t < 2, ‖y (t+1) - A.toEuclideanLin (y t)‖ ≤ ‖z‖ := by
    intro t ht
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> simp [y]
  have bound : ‖A.toEuclideanLin z‖ ≤ γ * ‖z‖ :=
    gain 2 2 le_rfl _ (norm_nonneg _) y rfl step
  have sq := pow_le_pow_left₀ (norm_nonneg _) bound 2
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at sq
  exact sq

/-- Let `w = (C Cᵀ)⁻¹ v`. Then `Cᵀ w` has squared norm at most
`κ ‖v‖²`, and its inner product with `Cᵀ v` is `‖v‖²`. -/
theorem excited_of_gram {C : Matrix X J ℝ} {κ : ℝ}
    (hk : 0 < κ) (rank : C.rank = Fintype.card X)
    (op : ∀ z, ‖((C * Cᵀ)⁻¹).toEuclideanLin z‖ ≤ κ * ‖z‖) :
    Excited C (1 / Real.sqrt κ) := by
  intro v
  let G := C * Cᵀ
  let w := G⁻¹ *ᵥ v
  have unit : IsUnit G := mulVec_surjective_iff_isUnit.mp
    (mulVec_surjective_iff_rank_eq_card.mpr ((rank_self_mul_transpose C).trans rank))
  have solve : C *ᵥ (w ᵥ* C) = v := by
    rw [← mulVec_transpose, mulVec_mulVec]
    change G *ᵥ (G⁻¹ *ᵥ v) = v
    rw [mulVec_mulVec, mul_nonsing_inv G ((isUnit_iff_isUnit_det G).mp unit), one_mulVec]
  have pairing (u : X → ℝ) :
      ∑ j, (u ᵥ* C) j * (w ᵥ* C) j = ∑ i, u i * v i := by
    change (u ᵥ* C) ⬝ᵥ (w ᵥ* C) = u ⬝ᵥ v
    rw [← dotProduct_mulVec, solve]
  have wbound : ∑ i, (w i)^2 ≤ κ^2 * ∑ i, (v i)^2 := by
    have sq := pow_le_pow_left₀ (norm_nonneg _) (op (WithLp.toLp 2 v)) 2
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at sq
    exact sq
  have lower : 0 ≤ ∑ i, (v i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have upper : ∑ j, (w ᵥ* C) j ^ 2 ≤ κ * ∑ i, (v i)^2 := by
    simp_rw [sq ((w ᵥ* C) _)]
    rw [pairing w]
    apply le_of_sq_le_sq _ (mul_nonneg hk.le lower)
    refine (sum_mul_sq_le_sq_mul_sq univ w v).trans ?_
    rw [mul_pow, sq (∑ i, v i ^ 2), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right wbound lower
  rw [div_pow, one_pow, Real.sq_sqrt hk.le, one_div, inv_mul_le_iff₀ hk]
  rcases lower.eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg hk.le (sum_nonneg fun _ _ => sq_nonneg _)
  have cs := sum_mul_sq_le_sq_mul_sq univ (v ᵥ* C) (w ᵥ* C)
  rw [pairing v] at cs
  simp_rw [← sq] at cs
  apply le_of_mul_le_mul_right _ h
  rw [← sq, mul_comm κ, mul_assoc]
  exact cs.trans (mul_le_mul_of_nonneg_left upper (sum_nonneg fun _ _ => sq_nonneg _))

end LeanOptimization.OnlineControl.Identification

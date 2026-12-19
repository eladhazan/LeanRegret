module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith

/-!
# Chapter 10. Least squares in one Newton step

Let B be the adjoint of A and write H = BA. The argument uses just
two properties of the Moore–Penrose inverse P of H, namely HPH = H
and self-adjointness of HP. It applies also to rank-deficient data.
-/

@[expose] public section

namespace LeanOptML.Chapter10

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {A : E →ₗ[ℝ] F} {B : F →ₗ[ℝ] E} {P : E →ₗ[ℝ] E}

/-- The projector HP fixes every right-hand side B b of the normal equations. -/
theorem normal_projection (hadj : ∀ v w, inner ℝ (A v) w = inner ℝ v (B w))
    (hpinv : ∀ v, B (A (P (B (A v)))) = B (A v))
    (hs : ∀ v w, inner ℝ (B (A (P v))) w = inner ℝ v (B (A (P w))))
    (b : F) : B (A (P (B b))) = B b := by
  let r := B b - B (A (P (B b)))
  have hz (v : E) : inner ℝ (B (A v)) r = 0 := by
    unfold r
    rw [inner_sub_right, ← hs, hpinv, sub_self]
  have har : A r = 0 := by
    have h : ‖A r‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, hadj, real_inner_comm]
      exact hz r
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
  have he : ‖r‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    change inner ℝ r (B b - B (A (P (B b)))) = 0
    rw [inner_sub_right, ← hadj, ← hadj, har, inner_zero_left, inner_zero_left, sub_self]
  exact (sub_eq_zero.mp (show B b - B (A (P (B b))) = 0 from
    norm_eq_zero.mp (sq_eq_zero_iff.mp he))).symm

/-- The normal equations imply global optimality by orthogonality. -/
theorem least_squares_optimality (hadj : ∀ v w, inner ℝ (A v) w = inner ℝ v (B w))
    {b : F} {z : E} (hn : B (A z - b) = 0) (y : E) :
    ‖A z - b‖ ^ 2 / 2 ≤ ‖A y - b‖ ^ 2 / 2 := by
  rw [show A y - b = A (y-z) + (A z - b) by rw [map_sub]; abel,
    norm_add_sq_real, hadj, hn, inner_zero_right]
  linarith only [sq_nonneg ‖A (y-z)‖]

/-- Section 10.1 and Exercise 1. The initial point x is arbitrary.
In particular, x = 0 gives the closed-form solution P(B b). -/
theorem least_squares_newton (hadj : ∀ v w, inner ℝ (A v) w = inner ℝ v (B w))
    (hpinv : ∀ v, B (A (P (B (A v)))) = B (A v))
    (hs : ∀ v w, inner ℝ (B (A (P v))) w = inner ℝ v (B (A (P w))))
    (b : F) (x y : E) :
    ‖A (x - P (B (A x - b))) - b‖ ^ 2 / 2 ≤ ‖A y - b‖ ^ 2 / 2 := by
  apply least_squares_optimality hadj
  rw [map_sub, map_sub, map_sub, normal_projection hadj hpinv hs, map_sub]
  abel

end LeanOptML.Chapter10

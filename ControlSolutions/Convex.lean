module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Convex.Function
public import LeanControl.Quadratic
public import Mathlib.Tactic.Linarith

/-! Exercise 5.5. Convexity of a real quadratic form. -/

@[expose] public section

namespace ControlSolutions.Convex

open Matrix

variable {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)

theorem symmetrize (x : ι → ℝ) :
    x ⬝ᵥ (((1/2 : ℝ) • (M + Mᵀ)) *ᵥ x) = x ⬝ᵥ (M *ᵥ x) := by
  rw [smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, mulVec_transpose,
      dotProduct_comm x (x ᵥ* M), ← dotProduct_mulVec, smul_eq_mul]
  ring

/-- The deficit in the convexity inequality is a multiple of the same
quadratic form applied to the difference of the endpoints. -/
theorem gap (x y : ι → ℝ) {a b : ℝ} (hab : a+b=1) :
    a * (x ⬝ᵥ (M *ᵥ x)) + b * (y ⬝ᵥ (M *ᵥ y)) -
    ((a • x + b • y) ⬝ᵥ (M *ᵥ (a • x + b • y))) =
    a*b * ((x-y) ⬝ᵥ (M *ᵥ (x-y))) := by
  rw [show b = 1-a by linarith]
  simp only [mulVec_add, mulVec_sub, mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_sub, smul_eq_mul]
  ring

theorem criterion :
    ConvexOn ℝ Set.univ (fun x => x ⬝ᵥ (M *ᵥ x)) ↔
    ((1/2 : ℝ) • (M + Mᵀ)).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro h
    refine ⟨IsHermitian.ext fun i j => by simp [add_comm], fun x => ?_⟩
    rw [star_trivial, symmetrize]
    have hm := h.2 (Set.mem_univ x) (Set.mem_univ (0 : ι → ℝ))
      (show (0 : ℝ) ≤ 1/2 by norm_num) (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
    simp only [smul_zero, add_zero, mulVec_smul, dotProduct_smul, smul_dotProduct,
        zero_dotProduct, smul_eq_mul] at hm
    linarith
  · rintro ⟨_,h⟩
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have hd := h (x-y)
    rw [star_trivial, symmetrize] at hd
    simp only [smul_eq_mul]
    rw [← sub_nonneg, gap M x y hab]
    exact mul_nonneg (mul_nonneg ha hb) hd

end ControlSolutions.Convex

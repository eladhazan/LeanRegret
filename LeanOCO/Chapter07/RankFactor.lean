module

public import LeanOCO.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Rank constraint in matrix completion

The inner dimension of a factorization bounds the rank from above.
To realize a prescribed inner dimension, use a basis of the range and
pad its coordinate vector by zeros.
-/

@[expose] public section

namespace LeanOCO.Chapter07

/-- Split inclusion of the first r coordinates, also for r = 0. -/
private theorem first_coordinates {r k : ℕ} (h : r ≤ k) :
    ∃ (J : (Fin r → ℝ) →ₗ[ℝ] (Fin k → ℝ)) (P : (Fin k → ℝ) →ₗ[ℝ] (Fin r → ℝ)),
      ∀ x, P (J x) = x := by
  let J : (Fin r → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun x i => if hi : i.val < r then x ⟨i.val, hi⟩ else 0
      map_add' := by
        intro x y
        funext i
        by_cases hi : i.val < r <;> simp [hi]
      map_smul' := by
        intro c x
        funext i
        by_cases hi : i.val < r <;> simp [hi] }
  let P : (Fin k → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := fun x i => x (Fin.castLE h i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  refine ⟨J, P, fun x => ?_⟩
  funext i
  change (if hi : i.val < r then x ⟨i.val, hi⟩ else 0) = x i
  rw [dite_eq_left i.isLt]

/-- Section 7.2. Factorization through k coordinates characterizes rank
at most k. Neither factor is required to have full rank. -/
theorem rank_le_iff_factor {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (k : ℕ) :
    X.rank ≤ k ↔ ∃ (U : Matrix ι (Fin k) ℝ) (V : Matrix (Fin k) κ ℝ), X = U * V := by
  classical
  constructor
  · intro hk
    let R := LinearMap.range X.mulVecLin
    let e : R ≃ₗ[ℝ] (Fin X.rank → ℝ) := (Module.finBasis ℝ R).equivFun
    obtain ⟨J, P, h⟩ := first_coordinates hk
    let U := R.subtype.comp (e.symm.toLinearMap.comp P)
    let V := J.comp (e.toLinearMap.comp X.mulVecLin.rangeRestrict)
    have hf : U.comp V = Matrix.toLin' X := by
      apply LinearMap.ext
      intro x
      change R.subtype (e.symm (P (J (e (X.mulVecLin.rangeRestrict x))))) = X.mulVecLin x
      rw [h, e.symm_apply_apply]
      rfl
    refine ⟨LinearMap.toMatrix' U, LinearMap.toMatrix' V, ?_⟩
    rw [← LinearMap.toMatrix'_comp, hf, LinearMap.toMatrix'_toLin']
  · rintro ⟨U, V, rfl⟩
    exact (Matrix.rank_mul_le_left U V).trans
      (U.rank_le_card_width.trans (Fintype.card_fin k).le)

end LeanOCO.Chapter07

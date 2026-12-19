module

public import LeanOCO.Basic
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The sampling map of a Dikin ellipsoid

Hazan, *Introduction to Online Convex Optimization*, §6.5, Algorithm 24.
An orthonormal eigenbasis supplies the positive square root of the local
Hessian. Its inverse maps the Euclidean unit ball to the unit ball of
the local norm.
-/

@[expose] public section

namespace LeanOCO.Chapter06

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]

/-- The positive square root is invertible, symmetric and squares to H. -/
theorem exists_hessian_root (H : E →L[ℝ] E)
    (hs : ∀ a b, inner ℝ (H a) b = inner ℝ a (H b))
    (hp : ∀ a, a ≠ 0 → 0 < inner ℝ (H a) a) :
    ∃ B : E ≃L[ℝ] E, (∀ a b, inner ℝ (B a) b = inner ℝ a (B b)) ∧
      (∀ a, 0 ≤ inner ℝ (B a) a) ∧ ∀ a, B (B a) = H a := by
  have h : H.toLinearMap.IsSymmetric := hs
  let b := h.eigenvectorBasis rfl
  let d := h.eigenvalues rfl
  have he (i) : H (b i) = d i • b i := h.apply_eigenvectorBasis rfl i
  have hd (i) : 0 < d i := by
    have hi := hp (b i) (b.orthonormal.ne_zero i)
    rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq,
      b.orthonormal.1 i, one_pow, mul_one] at hi
    exact hi
  let S := b.toBasis.constr ℝ (fun i => Real.sqrt (d i) • b i)
  have heS (i) : S (b i) = Real.sqrt (d i) • b i :=
    b.toBasis.constr_basis ℝ _ i
  have hsq : S.comp S = H.toLinearMap := by
    apply b.toBasis.ext
    intro i
    change S (S (b i)) = H (b i)
    rw [heS, map_smul, heS, smul_smul, Real.mul_self_sqrt (hd i).le, he]
  have hsquare (x : E) : S (S x) = H x := DFunLike.congr_fun hsq x
  have hinj : Function.Injective S := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    by_contra hn
    have hpos := hp x hn
    rw [← hsquare, hx, map_zero, inner_zero_left] at hpos
    exact lt_irrefl _ hpos
  let B := LinearEquiv.ofBijective S ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hform (x y : E) : inner ℝ (S x) y =
      ∑ i, inner ℝ (b i) x * (Real.sqrt (d i) * inner ℝ (b i) y) := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, heS, sum_inner, real_inner_smul_left,
      OrthonormalBasis.repr_apply_apply]
  refine ⟨B.toContinuousLinearEquiv, ?_, ?_, hsquare⟩
  · intro x y
    change inner ℝ (S x) y = inner ℝ x (S y)
    rw [real_inner_comm (S y) x, hform, hform]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro x
    change 0 ≤ inner ℝ (S x) x
    rw [hform]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [mul_left_comm, ← sq]
    positivity

/-- Algorithm 24. Take A = H^(-1/2), so the inverse is self-adjoint
and carries the Hessian norm to the ambient norm. -/
theorem exists_dikinMap (H : E →L[ℝ] E)
    (hs : ∀ a b, inner ℝ (H a) b = inner ℝ a (H b))
    (hp : ∀ a, a ≠ 0 → 0 < inner ℝ (H a) a) :
    ∃ A : E ≃L[ℝ] E, (∀ a b, inner ℝ (A.symm a) b = inner ℝ a (A.symm b)) ∧
      ∀ h, ‖A.symm h‖ = Real.sqrt (inner ℝ (H h) h) := by
  obtain ⟨B, hB, _, hsq⟩ := exists_hessian_root H hs hp
  refine ⟨B.symm, hB, fun h => ?_⟩
  rw [← hsq, hB, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rfl

/-- For a local norm specified by a positive quadratic form, symmetry
of its representing operator need not be a separate assumption.
Symmetrization leaves the quadratic form unchanged. -/
theorem exists_dikinMap_of_pos (H : E →L[ℝ] E)
    (hp : ∀ a, a ≠ 0 → 0 < inner ℝ (H a) a) :
    ∃ A : E ≃L[ℝ] E, (∀ a b, inner ℝ (A.symm a) b = inner ℝ a (A.symm b)) ∧
      ∀ h, ‖A.symm h‖ = Real.sqrt (inner ℝ (H h) h) := by
  let M := (1 / 2 : ℝ) • (H + ContinuousLinearMap.adjoint H)
  have hs (x y : E) : inner ℝ (M x) y = inner ℝ x (M y) := by
    simp only [M, smul_apply, add_apply,
      real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    ring
  have hq (x : E) : inner ℝ (M x) x = inner ℝ (H x) x := by
    simp only [M, smul_apply, add_apply,
      real_inner_smul_left, inner_add_left, ContinuousLinearMap.adjoint_inner_left]
    rw [real_inner_comm (H x) x]
    ring
  obtain ⟨A, hA, hn⟩ := exists_dikinMap M hs (fun x hx => by rw [hq]; exact hp x hx)
  exact ⟨A, hA, fun x => (hn x).trans (congrArg Real.sqrt (hq x))⟩

end LeanOCO.Chapter06

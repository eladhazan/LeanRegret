module

public import LeanOCO.Chapter07.MatrixCompletion
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Symmetric gradients for Algorithm 26

On symmetric decisions the antisymmetric part of the gradient has zero
pairing. A top eigenvector of the symmetric part of the negative gradient
therefore gives a linear minimization oracle, even for asymmetric masks.
-/

@[expose] public section

namespace LeanOCO.Chapter07

variable {ι : Type*} [Fintype ι]

/-- The orthogonal projection of an array onto the symmetric matrices. -/
noncomputable def symmetricPart (g : FrobeniusMatrix ι) : FrobeniusMatrix ι :=
  WithLp.toLp 2 (fun p : ι × ι => (g p + g p.swap) / 2)

/-- The linear objective does not change on any symmetric decision. -/
theorem symmetricPart_inner (g X : FrobeniusMatrix ι)
    (hX : ∀ i j, X (i, j) = X (j, i)) :
    inner ℝ (symmetricPart g) X = inner ℝ g X := by
  have ht : (∑ i, ∑ j, g (j, i) * X (i, j)) = ∑ i, ∑ j, g (i, j) * X (i, j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by rw [hX j i]
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, Real.inner_apply]
  change (∑ i, ∑ j, (g (i, j) + g (j, i)) / 2 * X (i, j)) =
    ∑ i, ∑ j, g (i, j) * X (i, j)
  simp only [div_mul_eq_mul_div, add_mul, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [ht]
  ring

/-- A symmetric part also preserves every Rayleigh form. -/
theorem rayleigh_symmetricPart (g : FrobeniusMatrix ι) (v : EuclideanSpace ℝ ι) :
    rayleigh (symmetricPart g) v = rayleigh g v :=
  symmetricPart_inner g (outerSquare v) fun i j => mul_comm (v i) (v j)

/-- The matrix representation used by Mathlib's spectral theorem. -/
noncomputable def symMatrix (g : FrobeniusMatrix ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => symmetricPart g (i, j)

omit [Fintype ι] in
theorem symMatrix_hermitian (g : FrobeniusMatrix ι) : (symMatrix g).IsHermitian := by
  change (symMatrix g).conjTranspose = symMatrix g
  ext i j
  rw [Matrix.conjTranspose_apply, star_trivial]
  change (g (j, i) + g (i, j)) / 2 = (g (i, j) + g (j, i)) / 2
  rw [add_comm]

variable [DecidableEq ι]

theorem rayleigh_symMatrix (g : FrobeniusMatrix ι) (v : EuclideanSpace ℝ ι) :
    rayleigh g v = inner ℝ ((symMatrix g).toEuclideanLin v) v := by
  rw [← rayleigh_symmetricPart g, rayleigh_eq_sum, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.inner_apply]
  change _ = (∑ j, symmetricPart g (i, j) * v j) * v i
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- A unit top eigenvector maximizes the original, possibly nonsymmetric
Rayleigh form. The eigenvector equation refers to the symmetric part. -/
theorem exists_top_direction [Nonempty ι] (g : FrobeniusMatrix ι) :
    ∃ (v : EuclideanSpace ℝ ι) (r : ℝ), ‖v‖ = 1 ∧
      (symMatrix g).toEuclideanLin v = r • v ∧
      ∀ w : EuclideanSpace ℝ ι, ‖w‖ = 1 → rayleigh g w ≤ rayleigh g v := by
  classical
  have h := symMatrix_hermitian g
  let b := h.eigenvectorBasis
  let d := h.eigenvalues
  let A := (symMatrix g).toEuclideanLin
  have he (i : ι) : A (b i) = d i • b i := by
    apply WithLp.ofLp_injective 2
    exact h.mulVec_eigenvectorBasis i
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ d Finset.univ_nonempty
  refine ⟨b j, d j, b.orthonormal.1 j, he j, ?_⟩
  intro w hw
  rw [rayleigh_symMatrix, rayleigh_symMatrix]
  change inner ℝ (A w) w ≤ inner ℝ (A (b j)) (b j)
  rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow, mul_one]
  calc
    inner ℝ (A w) w ≤ d j * inner ℝ w w := by
      have h1 := congrArg (fun u => inner ℝ (A u) w) (b.sum_repr w)
      have h2 := congrArg (fun u => inner ℝ u w) (b.sum_repr w)
      dsimp only at h1 h2
      rw [← h1, ← h2]
      simp only [map_sum, map_smul, he, sum_inner, real_inner_smul_left,
        OrthonormalBasis.repr_apply_apply, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := mul_le_mul_of_nonneg_right (hj i hi) (sq_nonneg (inner ℝ (b i) w))
      linarith only [hi']
    _ = d j := by rw [real_inner_self_eq_norm_sq, hw, one_pow, mul_one]

/-- Algorithm 26 can always take its direction from a symmetric eigensolve.
The same direction minimizes the original linear objective. -/
theorem eigenvector_oracle [Nonempty ι] {k : ℝ} (hk : 0 ≤ k) (g : FrobeniusMatrix ι) :
    ∃ (v : EuclideanSpace ℝ ι) (r : ℝ), ‖v‖ = 1 ∧
      (symMatrix (-g)).toEuclideanLin v = r • v ∧
      traceAtom k v ∈ traceHull ι k ∧
      ∀ X ∈ traceHull ι k, inner ℝ g (traceAtom k v) ≤ inner ℝ g X := by
  obtain ⟨v, r, hv, he, hm⟩ := exists_top_direction (-g)
  exact ⟨v, r, hv, he, matrix_oracle hk hv hm⟩

end LeanOCO.Chapter07

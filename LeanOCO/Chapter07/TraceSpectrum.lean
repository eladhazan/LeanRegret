module

public import LeanOCO.Chapter07.MatrixOracle
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Convex.Combination

/-!
# The fixed-trace feasible set in Algorithm 26

The spectral decomposition realizes each positive semidefinite matrix of
trace k as a convex combination of the atoms k vvᵀ. For Exercise 3(a) we
let the trace vary from zero to one and compare the two optimal values
by showing that the objectives have exactly the same upper bounds.
-/

@[expose] public section

namespace LeanOCO.Chapter07

open Matrix

variable {ι : Type*} [Fintype ι] {x : FrobeniusMatrix ι} {k : ℝ}

/-- View an array indexed by pairs as a square matrix. -/
def squareMatrix (x : FrobeniusMatrix ι) : Matrix ι ι ℝ :=
  Matrix.of (fun i j => x (i, j))

/-- The spectral theorem gives the reverse inclusion in the atomic
description of the fixed-trace spectrahedron, even at zero trace. -/
theorem mem_traceHull_of_posSemidef [Nonempty ι] (hx : (squareMatrix x).PosSemidef)
    (ht : ∑ i, x (i, i) = k) : x ∈ traceHull ι k := by
  classical
  let b := hx.1.eigenvectorBasis
  let d := hx.1.eigenvalues
  have hv (i : ι) : ‖b i‖ = 1 := b.orthonormal.1 i
  have htr : (squareMatrix x).trace = k := ht
  rcases (hx.trace_nonneg.trans_eq htr).eq_or_lt with h0 | hk
  · obtain ⟨i⟩ := ‹Nonempty ι›
    have hz := hx.trace_eq_zero_iff.mp (htr.trans h0.symm)
    have he : x = traceAtom k (b i) := by
      ext p
      rw [← h0, traceAtom, zero_smul]
      exact congrArg (fun A : Matrix ι ι ℝ => A p.1 p.2) hz
    exact he.symm ▸ traceAtom_mem k (hv i)
  have hd : ∑ i, d i = k := hx.1.trace_eq_sum_eigenvalues.symm.trans htr
  have hw : ∑ i, d i / k = 1 := by rw [← Finset.sum_div, hd, div_self hk.ne']
  have hs : (∑ i, (d i / k) • traceAtom k (b i)) ∈ traceHull ι k :=
    (traceHull_convex ι k).sum_mem (fun i _ => div_nonneg (hx.eigenvalues_nonneg i) hk.le)
      hw (fun i _ => traceAtom_mem k (hv i))
  suffices he : x = ∑ i, (d i / k) • traceAtom k (b i) from he.symm ▸ hs
  have hspec : squareMatrix x =
      Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) hx.1.eigenvectorUnitary (diagonal d) :=
    hx.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hspec
  apply PiLp.ext
  rintro ⟨i,j⟩
  let P : FrobeniusMatrix ι →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : ι × ι => ℝ) (i,j)
  change (squareMatrix x) i j = P (∑ l, (d l / k) • traceAtom k (b l))
  conv_lhs => rw [hspec, Matrix.mul_apply]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, star_trivial]
  change b l i * d l * b l j = d l / k * (k * (b l i * b l j))
  rw [← mul_assoc (d l / k), div_mul_cancel₀ _ hk.ne']
  ring

/-- Exercise 3(a). The trace budget and the vector ball give the same
optimal value. The proof also applies to nonsymmetric objectives. -/
theorem traceBudget_upper_iff [Nonempty ι] (g : FrobeniusMatrix ι) (r : ℝ) :
    (∀ z : FrobeniusMatrix ι, (squareMatrix z).PosSemidef → (∑ i, z (i,i)) ≤ 1 →
      inner ℝ g z ≤ r) ↔
    (∀ v : EuclideanSpace ℝ ι, ‖v‖ ≤ 1 → rayleigh g v ≤ r) := by
  constructor
  · intro h v hv
    apply h (outerSquare v)
    · have hp := Matrix.posSemidef_vecMulVec_self_star v.ofLp
      rw [star_trivial] at hp
      exact hp
    · change ∑ i, v i * v i ≤ 1
      simp only [← pow_two, ← EuclideanSpace.real_norm_sq_eq]
      exact pow_le_one₀ (norm_nonneg _) hv
  · intro h z hz ht
    let s := ∑ i, z (i,i)
    have hs : 0 ≤ s := hz.trace_nonneg
    have hm : z ∈ traceHull ι s := mem_traceHull_of_posSemidef hz rfl
    have hu : -r ≤ inner ℝ (-g) z := by
      apply traceHull_inner_ge hm
      intro v hv
      rw [inner_neg_left, neg_le_neg_iff, traceAtom_eq_outerSquare hs]
      apply h
      rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.mpr ht
    rwa [inner_neg_left, neg_le_neg_iff] at hu

end LeanOCO.Chapter07

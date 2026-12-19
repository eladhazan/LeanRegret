module

public import LeanOCO.Chapter07.Symmetric
public import LeanOCO.Chapter07.TraceSpectrum

/-!
# Algorithm 26 on the positive semidefinite fixed-trace set

The feasible set is written in matrix coordinates. The search directions
come from a symmetric eigensolve on the negative masked residual.
-/

@[expose] public section

namespace LeanOCO.Chapter07

open Matrix

variable {ι : Type*} [Fintype ι] [Nonempty ι] {k : ℝ}

/-- Spectral and atomic descriptions of the same fixed-trace set. -/
theorem mem_traceHull_iff_posSemidef (hk : 0 ≤ k) {x : FrobeniusMatrix ι} :
    x ∈ traceHull ι k ↔ (squareMatrix x).PosSemidef ∧ (∑ i, x (i, i)) = k := by
  refine ⟨fun hm => ⟨?_, traceHull_trace hm⟩, fun h => mem_traceHull_of_posSemidef h.1 h.2⟩
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · change (squareMatrix x)ᴴ = squareMatrix x
    ext i j
    rw [Matrix.conjTranspose_apply, star_trivial]
    exact traceHull_symmetric hm j i
  · intro w
    rw [star_trivial]
    have h := traceHull_psd hk hm (WithLp.toLp 2 w)
    rw [rayleigh_eq_sum] at h
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← mul_assoc]
    exact h

variable [DecidableEq ι]

/-- Theorem 7.1 applied to Algorithm 26. A single choice of unit top
eigenvectors works for every observation mask, target and initial point.
The rate holds against every feasible comparator. -/
theorem matrixCompletion_psd_rate (hk : 0 ≤ k) :
    ∃ v : FrobeniusMatrix ι → EuclideanSpace ℝ ι,
      (∀ g, ‖v g‖ = 1 ∧ (∃ r : ℝ, (symMatrix (-g)).toEuclideanLin (v g) = r • v g) ∧
        ∀ w : EuclideanSpace ℝ ι, ‖w‖ = 1 → rayleigh (-g) w ≤ rayleigh (-g) (v g)) ∧
      ∀ (Ω : Finset (ι × ι)) (M X U : FrobeniusMatrix ι),
        (squareMatrix X).PosSemidef → (∑ i, X (i, i)) = k →
        (squareMatrix U).PosSemidef → (∑ i, U (i, i)) = k →
        ∀ T : ℕ, 0 < T →
        let Y := matrixCompletion Ω M v k X T
        (squareMatrix Y).PosSemidef ∧ (∑ i, Y (i, i)) = k ∧
        observedLoss Ω M Y - observedLoss Ω M U ≤ 4 * k ^ 2 / ((T : ℝ) + 1) := by
  obtain ⟨v, hv⟩ := Classical.axiomOfChoice
    (fun g : FrobeniusMatrix ι => exists_top_direction (-g))
  refine ⟨v, ?_, ?_⟩
  · intro g
    obtain ⟨r, hn, he, hm⟩ := hv g
    exact ⟨hn, ⟨r, he⟩, hm⟩
  · intro Ω M X U hx htx hu htu T ht
    have ho (g : FrobeniusMatrix ι) : ‖v g‖ = 1 ∧ ∀ w : EuclideanSpace ℝ ι, ‖w‖ = 1 →
        rayleigh (-g) w ≤ rayleigh (-g) (v g) := by
      obtain ⟨_, hn, _, hm⟩ := hv g
      exact ⟨hn, hm⟩
    obtain ⟨hy, hrate⟩ := matrixCompletion_rate Ω M v hk ho
      (mem_traceHull_of_posSemidef hx htx) (mem_traceHull_of_posSemidef hu htu) ht
    obtain ⟨hp, htr⟩ := (mem_traceHull_iff_posSemidef hk).mp hy
    exact ⟨hp, htr, hrate⟩

end LeanOCO.Chapter07

module

public import LeanOCO.Chapter04.WeightedProjection
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Order
public import LeanOptimization.Adaptive.Full

/-!
# AdaGrad with a full matrix: variation of the metric

Hazan, *Introduction to Online Convex Optimization*, §5.6, Lemma 5.15.
A rank-one update of the squared metric increases the metric itself in
the positive semidefinite order. The proof uses the eigenvectors of the
difference of the square roots. The roots can be singular and need not
commute.
-/

@[expose] public section

namespace LeanOCO.Chapter05

open Matrix Finset
open scoped MatrixOrder

variable {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ} {d g : ι → ℝ} {D : ℝ}

/-- The full AdaGrad metric exists even for a singular Gram matrix. -/
theorem exists_psd_sqrt (ha : A.PosSemidef) :
    ∃ S : Matrix ι ι ℝ, S.PosSemidef ∧ S * S = A :=
  LeanOptimization.Adaptive.exists_psd_sqrt ha

/-- Monotonicity of the positive semidefinite square root. If `B - A`
had a negative eigenvalue with eigenvector v, then `‖A v‖² > ‖B v‖²`,
contrary to the order of the squares. -/
theorem psd_sqrt_mono (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hs : (B * B - A * A).PosSemidef) : (B - A).PosSemidef :=
  LeanOptimization.Adaptive.psd_sqrt_mono ha hb hs

/-- Bound a positive semidefinite quadratic form by the trace times
the Euclidean norm squared, using Cauchy–Schwarz on the rows of its root. -/
theorem energy_le_trace (ha : A.PosSemidef) (d : ι → ℝ) :
    energy A d ≤ (d ⬝ᵥ d) * A.trace :=
  LeanOptimization.Adaptive.energy_le_trace ha d

/-- The single-round estimate behind the full-matrix part of Lemma 5.15. -/
theorem full_drift (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hs : B * B = A * A + vecMulVec g g) (hd : d ⬝ᵥ d ≤ D ^ 2) :
    energy B d - energy A d ≤ D ^ 2 * (B.trace - A.trace) :=
  LeanOptimization.Adaptive.full_drift ha hb hs hd

/-- Lemma 5.15. Summing the metric increments telescopes their traces.
The displacement may be different at each time. -/
theorem full_drift_sum {H : ℕ → Matrix ι ι ℝ} {x g : ℕ → ι → ℝ} {u : ι → ℝ} {T : ℕ}
    (h0 : H 0 = 0) (hh : ∀ t ≤ T, (H t).PosSemidef)
    (hs : ∀ t < T, H (t+1) * H (t+1) = H t * H t + vecMulVec (g t) (g t))
    (hd : ∀ t < T, (x t - u) ⬝ᵥ (x t - u) ≤ D ^ 2) :
    ∑ t ∈ range T, (energy (H (t+1)) (x t - u) - energy (H t) (x t - u)) ≤
      D ^ 2 * (H T).trace := by
  have hstep (t : ℕ) (ht : t < T) := full_drift (hh _ ht.le) (hh (t+1) ht) (hs t ht) (hd t ht)
  refine (sum_le_sum (s := range T) fun t ht => hstep t (mem_range.mp ht)).trans_eq ?_
  rw [← mul_sum, sum_range_sub (fun t => (H t).trace), h0, trace_zero, sub_zero]

end LeanOCO.Chapter05

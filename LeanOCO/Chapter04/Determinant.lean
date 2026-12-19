module

public import LeanOCO.Basic
public import LeanOCO.Chapter04.LogDet
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Online Newton step and the log determinant

Theorem 4.5 in Hazan, *Introduction to Online Convex Optimization*, §4.4.
Lean indexes plays from zero. The matrix for the update after play `t` is
`A (t+1)`. The rank-one determinant identity bounds the leverage
costs by a telescoping sum. Applying Lemma 4.7 at a scalar matrix of the
same trace retains the dimension in the denominator of the logarithm.
-/

@[expose] public section

namespace LeanOCO.Chapter04

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : ℕ → Matrix ι ι ℝ} {g : ℕ → ι → ℝ} {ε G : ℝ} {T : ℕ}

/-- The regularizer makes all matrix iterates positive definite. -/
theorem ons_posDef (hε : 0 < ε) (h0 : A 0 = ε • (1 : Matrix ι ι ℝ))
    (hstep : ∀ t < T, A (t+1) = A t + vecMulVec (g t) (g t))
    (t : ℕ) (ht : t ≤ T) : (A t).PosDef :=
  LeanOptimization.OnlineNewton.ons_posDef hε h0 hstep t ht

/-- The trace is the initial trace plus the sum of squared gradient norms. -/
theorem ons_trace (h0 : A 0 = ε • (1 : Matrix ι ι ℝ))
    (hstep : ∀ t < T, A (t+1) = A t + vecMulVec (g t) (g t)) :
    (A T).trace = ε * Fintype.card ι + ∑ t ∈ range T, g t ⬝ᵥ g t :=
  LeanOptimization.OnlineNewton.ons_trace h0 hstep

/-- For one rank-one update, the leverage cost is bounded by the change
in log determinant. -/
theorem ons_leverage_step {M N : Matrix ι ι ℝ} {v : ι → ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hstep : N = M + vecMulVec v v) :
    v ⬝ᵥ (N⁻¹ *ᵥ v) ≤ Real.log N.det - Real.log M.det :=
  LeanOptimization.OnlineNewton.ons_leverage_step hM hN hstep

theorem ons_leverage_telescope (hε : 0 < ε) (h0 : A 0 = ε • (1 : Matrix ι ι ℝ))
    (hstep : ∀ t < T, A (t+1) = A t + vecMulVec (g t) (g t)) :
    ∑ t ∈ range T, g t ⬝ᵥ ((A (t+1))⁻¹ *ᵥ g t) ≤
      Real.log (A T).det - Real.log (A 0).det :=
  LeanOptimization.OnlineNewton.ons_leverage_telescope hε h0 hstep

/-- Compare a positive definite matrix with a scalar matrix of at least
the same trace. This is the arithmetic-geometric mean inequality for
the eigenvalues, derived here from the log determinant inequality. -/
theorem logdet_le_scalar {M : Matrix ι ι ℝ} (hM : M.PosDef) {a : ℝ} (ha : 0 < a)
    (htr : M.trace ≤ a * Fintype.card ι) :
    Real.log M.det ≤ (Fintype.card ι : ℝ) * Real.log a :=
  LeanOptimization.OnlineNewton.logdet_le_scalar hM ha htr

variable [Nonempty ι]

/-- A bound using only the realized gradient energy. -/
theorem ons_leverage_sum_data (hε : 0 < ε) (h0 : A 0 = ε • (1 : Matrix ι ι ℝ))
    (hstep : ∀ t < T, A (t+1) = A t + vecMulVec (g t) (g t)) :
    ∑ t ∈ range T, g t ⬝ᵥ ((A (t+1))⁻¹ *ᵥ g t) ≤
      (Fintype.card ι : ℝ) * Real.log
        (1 + (∑ t ∈ range T, g t ⬝ᵥ g t) / ((Fintype.card ι : ℝ) * ε)) :=
  LeanOptimization.OnlineNewton.ons_leverage_sum_data hε h0 hstep

/-- The sharper uniform bound obtained by averaging over the dimension. -/
theorem ons_leverage_sum_sharp (hε : 0 < ε) (h0 : A 0 = ε • (1 : Matrix ι ι ℝ))
    (hstep : ∀ t < T, A (t+1) = A t + vecMulVec (g t) (g t))
    (hg : ∀ t < T, g t ⬝ᵥ g t ≤ G ^ 2) :
    ∑ t ∈ range T, g t ⬝ᵥ ((A (t+1))⁻¹ *ᵥ g t) ≤
      (Fintype.card ι : ℝ) * Real.log (1 + T * G ^ 2 / ((Fintype.card ι : ℝ) * ε)) :=
  LeanOptimization.OnlineNewton.ons_leverage_sum_sharp hε h0 hstep hg

/-- The leverage sum in the proof of Theorem 4.5. -/
theorem ons_leverage_sum (hε : 0 < ε) (h0 : A 0 = ε • (1 : Matrix ι ι ℝ))
    (hstep : ∀ t < T, A (t+1) = A t + vecMulVec (g t) (g t))
    (hg : ∀ t < T, g t ⬝ᵥ g t ≤ G ^ 2) :
    ∑ t ∈ range T, g t ⬝ᵥ ((A (t+1))⁻¹ *ᵥ g t) ≤
      (Fintype.card ι : ℝ) * Real.log (1 + T * G ^ 2 / ε) :=
  LeanOptimization.OnlineNewton.ons_leverage_sum hε h0 hstep hg

end LeanOCO.Chapter04

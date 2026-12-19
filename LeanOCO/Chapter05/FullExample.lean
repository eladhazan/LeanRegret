module

public import LeanOCO.Chapter05.Full
public import LeanOCO.Chapter05.DiagonalExample

/-!
# Scalar equivalence and the full-matrix example

On a single coordinate the two branches of Algorithm 19 have the same
metric, update and optimal fixed cost. The one-dimensional test of
Theorem 5.12 therefore applies to the full-matrix branch as well.
-/

@[expose] public section

namespace LeanOCO.Chapter05

open Matrix Finset

variable {K : Set (Unit → ℝ)} {η : ℝ} {T : ℕ} {x g : ℕ → Unit → ℝ}

private theorem unit_diagonal_square (g : ℕ → Unit → ℝ) (t : ℕ) :
    diagonal (diagScale g t) * diagonal (diagScale g t) =
       ∑ s ∈ range t, vecMulVec (g s) (g s) := by
  ext i j
  cases i
  cases j
  rw [diagonal_mul_diagonal, diagonal_apply_eq, ← sq, diagScale_sq, Matrix.sum_apply]
  simp only [vecMulVec_apply, sq]

private theorem unit_diagonal_energy (d a y : Unit → ℝ) :
    energy (diagonal d) (y - a) = diagDistSq d a y := by
  simp [energy, dotProduct, mulVec, diagDistSq]
  ring

/-- Convert any scalar diagonal trajectory, including a zero scale, to
a trajectory of the full-matrix algorithm. -/
theorem diag_to_full (run : IsDiagRun K η T x g) :
    IsFullRun K η T x g (fun t => diagonal (diagScale g t))
      (fun t i => g t i / diagScale g (t+1) i) := by
  refine ⟨run.mem 0 (Nat.zero_le T), fun t _ => PosSemidef.diagonal (diagScale_nonneg g t),
    fun t _ => unit_diagonal_square g t, ?_, ?_⟩
  · intro t _
    funext i
    cases i
    simp only [mulVec, dotProduct, Fintype.sum_unique, diagonal_apply_eq]
    by_cases hz : diagScale g (t+1) () = 0
    · simp [hz, grad_zero_of_diagScale_zero t () hz]
    exact mul_div_cancel₀ _ hz
  · intro t ht
    refine ⟨run.mem (t+1) ht, fun u hu => ?_⟩
    have he : x t - η • (fun i => g t i / diagScale g (t+1) i) = diagStep η g t (x t) := by
      funext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, diagStep, mul_div_assoc]
    rw [he, unit_diagonal_energy, unit_diagonal_energy]
    exact run.project t ht u hu

theorem unit_full_cost_eq_diagonal (g : ℕ → Unit → ℝ) (T : ℕ) :
    Real.sqrt (sInf (fullDualCosts g T)) = Real.sqrt (diagFixedMinimum g T) := by
  rw [full_trace_eq_sqrt_min (PosSemidef.diagonal (diagScale_nonneg g T))
    (unit_diagonal_square g T), sqrt_diagFixedMinimum]
  simp [diagTrace, Matrix.trace]

/-- At the learning rate in the printed statement of Theorem 5.12,
the full update can incur more than √2 times the root optimal cost.
Every post-update square root in the example is positive definite. -/
theorem full_printed_bound_counterexample :
    let K : Set (Unit → ℝ) := {w | w () ∈ Set.Icc (0 : ℝ) 1}
    Convex ℝ K ∧ (0 : Unit → ℝ) ∈ K ∧ (1 : Unit → ℝ) ∈ K ∧
    (∀ a ∈ K, ∀ b ∈ K, (a - b) ⬝ᵥ (a - b) ≤ (1 : ℝ) ^ 2) ∧
    ∃ x g S v, IsFullRun K 1 649 x g S v ∧ x 0 = 0 ∧
      (∀ t < 649, (S (t+1)).PosDef) ∧
      let f := fun t (z : Unit → ℝ) => g t () * z ()
      (∀ t < 649, ∀ u ∈ K, f t (x t) + g t ⬝ᵥ (u - x t) ≤ f t u) ∧
      Real.sqrt 2 * 1 * Real.sqrt (sInf (fullDualCosts g 649)) <
        ∑ t ∈ range 649, (f t (x t) - f t 0) := by
  obtain ⟨hc, h0, h1, hd, x, g, run, hx, hp, hl, hr⟩ := diag_printed_bound_counterexample
  refine ⟨hc, h0, h1, ?_, x, g, _, _, diag_to_full run, hx, ?_, hl, ?_⟩
  · intro a ha b hb
    have h := pow_le_pow_left₀ (abs_nonneg _) (hd a ha b hb ()) 2
    rw [sq_abs] at h
    simpa [dotProduct, sq] using h
  · intro t ht
    exact PosDef.diagonal fun i => by cases i; exact hp t ht
  · rw [unit_full_cost_eq_diagonal]
    exact hr

end LeanOCO.Chapter05

module

public import LeanOCO.Chapter03.SGD
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Using a training algorithm as an oracle

Supplement to Section 14.3. The perturbation g is fixed for the duration of training on
m past examples. The uniform mean below averages only over the example index.
-/

@[expose] public section

namespace LeanOCO.OracleRegret

open Finset InnerProductSpace
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {f : ℕ → E → ℝ}

/-- The perturbed objective in average units, with m = t − 1. -/
noncomputable def trainingMean (m : ℕ) (f : ℕ → E → ℝ) (σ : ℝ) (g x : E) : ℝ :=
  (m : ℝ)⁻¹ * (∑ s ∈ range m, f s x) - σ / m * ⟪g, x⟫

/-- The uniform mean of the proposed stochastic gradients is the gradient
of the perturbed objective. No convexity is required. -/
theorem training_gradient [CompleteSpace E] {d : ℕ → E} {x : E}
    (hm : 0 < m) (hd : ∀ s < m, HasGradientAt (f s) (d s) x) (σ : ℝ) (g : E) :
    HasGradientAt (trainingMean m f σ g)
      ((m : ℝ)⁻¹ • ∑ s ∈ range m, (d s - (σ / m) • g)) x := by
  have hsum := HasFDerivAt.fun_sum (u := range m)
    (fun s hs => (hd s (mem_range.mp hs)).hasFDerivAt)
  have h := (hsum.const_smul (m : ℝ)⁻¹).sub
    ((toDual ℝ E g).hasFDerivAt.const_smul (σ / m))
  rw [sum_sub_distrib, sum_const, card_range, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ (by positivity : (m : ℝ) ≠ 0), hasGradientAt_iff_hasFDerivAt,
    map_sub, map_smulₛₗ, map_smulₛₗ, map_sum]
  simpa using! h

/-- Exact conversion from error in the average to error in the sum.
Taking u to be a minimizer gives the oracle tolerance mδ. -/
theorem training_error (hm : 0 < m) (f : ℕ → E → ℝ) (σ δ : ℝ) (g x u : E) :
    trainingMean m f σ g x ≤ trainingMean m f σ g u + δ ↔
    (∑ s ∈ range m, f s x) - σ * ⟪g, x⟫ ≤
      (∑ s ∈ range m, f s u) - σ * ⟪g, u⟫ + m * δ := by
  have scale (y : E) :
      m * trainingMean m f σ g y = (∑ s ∈ range m, f s y) - σ * ⟪g, y⟫ := by
    unfold trainingMean
    field_simp
  rw [← mul_le_mul_iff_right₀ (show 0 < (m : ℝ) by positivity), mul_add, scale, scale]

/-- A tolerance of 1/√(t+1) on the perturbed sum adds at most 2√T to regret. -/
theorem training_budget (T : ℕ) :
    (∑ t ∈ range T, 1 / Real.sqrt ((t : ℝ) + 1)) ≤ 2 * Real.sqrt T := by
  simpa [Chapter03.ogdRate, LeanOptimization.convexRate] using
    Chapter03.sum_steps_le (D := 1) (G := 1) (by norm_num) (by norm_num) T

end LeanOCO.OracleRegret

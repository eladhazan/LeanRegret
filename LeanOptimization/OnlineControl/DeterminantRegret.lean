module

public import LeanOptimization.OnlineControl.SquareLoss

/-!
# VAW bounds in terms of initial and final determinants

The ratio keeps the exact bound for any regularization and all comparators.
-/
@[expose] public section

namespace LeanOptimization.OnlineControl.DeterminantRegret

open Matrix Finset SquareLoss

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {a : ℕ → ι → ℝ} {b : ℕ → ℝ} {T : ℕ} {μ Y : ℝ}

/-- The same determinant used in the online Newton proof. -/
theorem ratio (hμ : 0 < μ) :
    (1 + μ⁻¹ • ∑ t ∈ range T, vecMulVec (a t) (a t)).det =
      (precision μ a T).det / (precision μ a 0).det := by
  have he : 1 + μ⁻¹ • ∑ t ∈ range T, vecMulVec (a t) (a t) = μ⁻¹ • precision μ a T := by
    rw [precision, smul_add, inv_smul_smul₀ hμ.ne']
  rw [he, initial, det_smul, det_smul, det_one, mul_one, inv_pow, div_eq_mul_inv, mul_comm]

/-- Theorem A.2, including the zero comparator. -/
theorem unshifted (hμ : 0 < μ) (hb : ∀ t < T, |b t| ≤ Y) (u : ι → ℝ) :
    (∑ t ∈ range T, (vaw μ a b t - b t)^2 / 2) -
      (∑ t ∈ range T, (a t ⬝ᵥ u - b t)^2 / 2) ≤
      μ / 2 * (u ⬝ᵥ u) + Y^2 / 2 *
        Real.log ((precision μ a T).det / (precision μ a 0).det) := by
  rw [← ratio hμ]
  exact vaw_regret hμ hb u

/-- Theorem A.3, after centering both predictions and the label. -/
theorem shifted {z c : ℕ → ℝ} (hμ : 0 < μ)
    (hb : ∀ t < T, |z t - c t| ≤ Y) (u : ι → ℝ) :
    (∑ t ∈ range T, (vaw μ a (fun i => z i - c i) t + c t - z t)^2 / 2) -
      (∑ t ∈ range T, (a t ⬝ᵥ u + c t - z t)^2 / 2) ≤
      μ / 2 * (u ⬝ᵥ u) + Y^2 / 2 *
        Real.log ((precision μ a T).det / (precision μ a 0).det) := by
  rw [← ratio hμ]
  exact shifted_regret hμ hb u

end LeanOptimization.OnlineControl.DeterminantRegret

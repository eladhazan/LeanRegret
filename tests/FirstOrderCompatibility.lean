import LeanOCO.Chapter02.Averaging
import LeanOCO.Chapter02.Descent
import LeanOCO.Chapter03.SGD

/-! Check the original exercise definitions by reduction, including the direction
of each support inequality and the convention for the first index. -/

namespace BookTests.FirstOrderCompatibility

open Finset LeanOCO.Chapter02 LeanOCO.Chapter03

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem release_lower (K : Set E) (f : E → ℝ) (g : E → E) (α : ℝ) :
    LowerModelOn K f g α ↔
      ∀ x ∈ K, ∀ y ∈ K, f x + inner ℝ (g x) (y - x) + α / 2 * ‖y - x‖ ^ 2 ≤ f y :=
  Iff.rfl

theorem release_upper (K : Set E) (f : E → ℝ) (g : E → E) (β : ℝ) :
    UpperModelOn K f g β ↔
      ∀ x ∈ K, ∀ y ∈ K, f y ≤ f x + inner ℝ (g x) (y - x) + β / 2 * ‖y - x‖ ^ 2 :=
  Iff.rfl

example (K : Set E) (x y : E) :
    IsProjection K y x = LeanOptimization.IsProjection K y x := rfl

omit [InnerProductSpace ℝ E] in
theorem release_objective (f : E → ℝ) (c : E) (ρ : ℝ) (z : E) :
    ridgeObjective f c ρ z = f z + ρ / 2 * ‖z - c‖ ^ 2 := rfl

theorem release_ridge (β : ℝ) (T : ℕ) : contractionRidge β T = 2 * β * Real.log T / T := rfl

theorem release_ogdRate (D G : ℝ) (t : ℕ) :
    ogdRate D G t = D / (G * Real.sqrt ((t : ℝ) + 1)) := rfl

theorem release_ogdStrongRate (α : ℝ) (t : ℕ) :
    ogdStrongRate α t = 1 / (α * ((t : ℝ) + 1)) := rfl

theorem release_sgdAverage (T : ℕ) (x : ℕ → E) :
    sgdAverage T x = (T : ℝ)⁻¹ • ∑ t ∈ range T, x t := rfl

example (α : ℝ) (t : ℕ) : averagingRate α t = 2 / (α * ((t : ℝ) + 2)) := rfl

example (f : ℕ → E → ℝ) (x : ℕ → E) (u : E) : LeanOptimization.regret f x 0 u = 0 := by
  simp [LeanOptimization.regret]

end BookTests.FirstOrderCompatibility

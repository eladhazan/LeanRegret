module

public import LeanOCO.Basic
public import LeanOptimization.FirstOrder.Projection
meta import LeanOCO.BookAliases
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Projection and first-order optimality

Hazan, *Introduction to Online Convex Optimization*, §§2.1.1–2.1.2,
Theorems 2.1 and 2.2 (arXiv:1909.05207v3).

The projection inequality needs only a closest point and convexity.
For existence, a nonempty closed convex set in a real Hilbert space suffices,
even if it is unbounded. Theorem 2.2 makes differentiability at the minimizer
explicit. Convexity of the feasible set ensures that each feasible comparison
point gives a one-sided feasible direction.
-/

@[expose] public section

namespace LeanOCO.Chapter02

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `IsProjection K y x` means that `x` is a nearest point of `K` to `y`. -/
abbrev IsProjection (K : Set E) (y x : E) : Prop :=
  LeanOptimization.IsProjection K y x

run_cmd
  LeanOCO.bookAliases `LeanOptimization.IsProjection `LeanOCO.Chapter02.IsProjection
    [`mk, `mem, `minimizes, `rec, `recOn, `casesOn]

variable {K : Set E} {x y z : E}

/-- The residual points outward from the convex feasible set. -/
theorem IsProjection.inner_le_zero (hp : IsProjection K y x) (hK : Convex ℝ K)
    (hz : z ∈ K) : inner ℝ (y - x) (z - x) ≤ 0 :=
  LeanOptimization.IsProjection.inner_le_zero hp hK hz

/-- Strengthened Pythagorean inequality with the projection residual retained. -/
theorem IsProjection.pythagorean (hp : IsProjection K y x) (hK : Convex ℝ K)
    (hz : z ∈ K) : ‖y - x‖ ^ 2 + ‖x - z‖ ^ 2 ≤ ‖y - z‖ ^ 2 :=
  LeanOptimization.IsProjection.pythagorean hp hK hz

/-- Theorem 2.1. Projection never increases the distance to a feasible comparator. -/
theorem IsProjection.norm_sub_le (hp : IsProjection K y x) (hK : Convex ℝ K)
    (hz : z ∈ K) : ‖x - z‖ ≤ ‖y - z‖ :=
  LeanOptimization.IsProjection.norm_sub_le hp hK hz

/-- The projections of two points are no farther apart than the original points.
This version compares two projected iterates. -/
theorem IsProjection.nonexpansive {w : E} (hp : IsProjection K y x)
    (hq : IsProjection K w z) (hK : Convex ℝ K) : ‖x - z‖ ≤ ‖y - w‖ :=
  LeanOptimization.IsProjection.nonexpansive hp hq hK

/-- Projections are unique on convex sets, whenever they exist. -/
theorem IsProjection.unique (hp : IsProjection K y x) (hq : IsProjection K y z)
    (hK : Convex ℝ K) : x = z :=
  LeanOptimization.IsProjection.unique hp hq hK

/-- Existence in a real Hilbert space, by the Hilbert projection theorem. -/
theorem exists_projection [CompleteSpace E] (hne : K.Nonempty) (hcl : IsClosed K)
    (hK : Convex ℝ K) (y : E) : ∃ x, IsProjection K y x :=
  LeanOptimization.exists_projection hne hcl.isComplete hK y

/-- The existence and uniqueness exercise in §2.1.1. -/
theorem existsUnique_projection [CompleteSpace E] (hne : K.Nonempty) (hcl : IsClosed K)
    (hK : Convex ℝ K) (y : E) : ∃! x, IsProjection K y x :=
  LeanOptimization.existsUnique_projection hne hcl.isComplete hK y

/-- The Euclidean projection map used by projected gradient algorithms. -/
noncomputable def projection [CompleteSpace E] (hne : K.Nonempty) (hcl : IsClosed K)
    (hK : Convex ℝ K) (y : E) : E :=
  (exists_projection hne hcl hK y).choose

theorem projection_spec [CompleteSpace E] (hne : K.Nonempty) (hcl : IsClosed K)
    (hK : Convex ℝ K) (y : E) : IsProjection K y (projection hne hcl hK y) :=
  (exists_projection hne hcl hK y).choose_spec

/-- Theorem 2.2. A differentiable minimum over a convex set has nonnegative
directional derivative toward every feasible point. -/
theorem first_order_optimality [CompleteSpace E] {f : E → ℝ} {g : E}
    (hK : Convex ℝ K) (hx : x ∈ K) (hmin : IsMinOn f K x)
    (hgrad : HasGradientAt f g x) (hy : y ∈ K) :
    0 ≤ inner ℝ g (y - x) := by
  exact hmin.isLocalMinOn.hasFDerivWithinAt_nonneg hgrad.hasFDerivAt.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset (hK.segment_subset hx hy))

end LeanOCO.Chapter02

module

public import LeanOCO.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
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
structure IsProjection (K : Set E) (y x : E) : Prop where
  mem : x ∈ K
  minimizes : ∀ z ∈ K, ‖y - x‖ ≤ ‖y - z‖

variable {K : Set E} {x y z : E}

/-- The residual points outward from the convex feasible set. -/
theorem IsProjection.inner_le_zero (hp : IsProjection K y x) (hK : Convex ℝ K)
    (hz : z ∈ K) : inner ℝ (y - x) (z - x) ≤ 0 := by
  let : Nonempty K := ⟨⟨x, hp.mem⟩⟩
  have heq : ‖y - x‖ = ⨅ w : K, ‖y - (w : E)‖ := by
    refine le_antisymm (le_ciInf fun w => hp.minimizes w w.property) ?_
    exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩ (⟨x, hp.mem⟩ : K)
  exact (norm_eq_iInf_iff_real_inner_le_zero hK hp.mem).mp heq z hz

/-- Strengthened Pythagorean inequality with the projection residual retained. -/
theorem IsProjection.pythagorean (hp : IsProjection K y x) (hK : Convex ℝ K)
    (hz : z ∈ K) : ‖y - x‖ ^ 2 + ‖x - z‖ ^ 2 ≤ ‖y - z‖ ^ 2 := by
  have hs := norm_sub_sq_real (y - x) (z - x)
  rw [sub_sub_sub_cancel_right, norm_sub_rev z x] at hs
  linarith only [hs, hp.inner_le_zero hK hz]

/-- Theorem 2.1. Projection never increases the distance to a feasible comparator. -/
theorem IsProjection.norm_sub_le (hp : IsProjection K y x) (hK : Convex ℝ K)
    (hz : z ∈ K) : ‖x - z‖ ≤ ‖y - z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans (hp.pythagorean hK hz)

/-- The projections of two points are no farther apart than the original points.
This version compares two projected iterates. -/
theorem IsProjection.nonexpansive {w : E} (hp : IsProjection K y x)
    (hq : IsProjection K w z) (hK : Convex ℝ K) : ‖x - z‖ ≤ ‖y - w‖ := by
  by_cases hx : x = z
  · simpa only [hx, sub_self, norm_zero] using norm_nonneg (y - w)
  have ha := hp.inner_le_zero hK hq.mem
  rw [← neg_sub x z, inner_neg_right] at ha
  have hb := hq.inner_le_zero hK hp.mem
  have hpair : ‖x - z‖ ^ 2 ≤ inner ℝ (y - w) (x - z) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left] at ha hb ⊢
    linarith only [ha, hb]
  rw [sq] at hpair
  exact le_of_mul_le_mul_right (hpair.trans (real_inner_le_norm _ _))
    (norm_pos_iff.mpr (sub_ne_zero.mpr hx))

/-- Projections are unique on convex sets, whenever they exist. -/
theorem IsProjection.unique (hp : IsProjection K y x) (hq : IsProjection K y z)
    (hK : Convex ℝ K) : x = z := by
  have h := hp.nonexpansive hq hK
  simpa [sub_eq_zero] using h

/-- Existence in a real Hilbert space, by the Hilbert projection theorem. -/
theorem exists_projection [CompleteSpace E] (hne : K.Nonempty) (hcl : IsClosed K)
    (hK : Convex ℝ K) (y : E) : ∃ x, IsProjection K y x := by
  obtain ⟨x, hx, heq⟩ := exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hK y
  refine ⟨x, hx, ?_⟩
  intro z hz
  rw [heq]
  exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩ (⟨z, hz⟩ : K)

/-- The existence and uniqueness exercise in §2.1.1. -/
theorem existsUnique_projection [CompleteSpace E] (hne : K.Nonempty) (hcl : IsClosed K)
    (hK : Convex ℝ K) (y : E) : ∃! x, IsProjection K y x := by
  obtain ⟨x, hx⟩ := exists_projection hne hcl hK y
  exact ⟨x, hx, fun _ hz => hz.unique hx hK⟩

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

module

public import LeanOptimization.Adaptive.Metric
public import LeanOCO.Basic
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Projection in a positive semidefinite quadratic form

The weighted projection used in Algorithms 12 and 19 may have multiple
minimizers when the matrix is singular. The potential inequality holds for
every minimizer. Solving H v = g avoids choosing an inverse on the null space.
-/

@[expose] public section

namespace LeanOCO

open Matrix

variable {ι : Type*} [Fintype ι] {H : Matrix ι ι ℝ}
variable {K : Set (ι → ℝ)} {x y u g v : ι → ℝ}

/-- Squared matrix seminorm. -/
noncomputable def energy (H : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ := v ⬝ᵥ (H *ᵥ v)

/-- Exact constrained minimization, allowing arbitrary ties. -/
structure IsWeightedProjection (K : Set (ι → ℝ)) (H : Matrix ι ι ℝ)
    (y x : ι → ℝ) : Prop where
  mem : x ∈ K
  minimizes : ∀ u ∈ K, energy H (y - x) ≤ energy H (y - u)

/-- The shared metric library accepts every minimizer of the book's quadratic form. -/
theorem IsWeightedProjection.adaptive (hp : IsWeightedProjection K H y x) :
    LeanOptimization.Adaptive.IsWeightedProjection K H y x :=
  ⟨hp.mem, hp.minimizes⟩

theorem energy_nonneg (hh : H.PosSemidef) (v : ι → ℝ) : 0 ≤ energy H v := by
  simpa [energy] using hh.dotProduct_mulVec_nonneg v

theorem weighted_symm (hh : H.PosSemidef) (v w : ι → ℝ) :
    v ⬝ᵥ (H *ᵥ w) = w ⬝ᵥ (H *ᵥ v) :=
  LeanOptimization.Adaptive.weighted_symm hh v w

theorem energy_sub_smul (hh : H.PosSemidef) (x v : ι → ℝ) (a : ℝ) :
    energy H (x - a • v) =
      energy H x - 2 * a * (x ⬝ᵥ (H *ᵥ v)) + a^2 * energy H v :=
  LeanOptimization.Adaptive.energy_sub_smul hh x v a

/-- A minimizer exists on nonempty compact K even for a singular form. -/
theorem exists_weightedProjection (hc : IsCompact K) (hne : K.Nonempty)
    (H : Matrix ι ι ℝ) (y : ι → ℝ) : ∃ x, IsWeightedProjection K H y x := by
  obtain ⟨x, hp⟩ := LeanOptimization.Adaptive.exists_weightedProjection hc hne H y
  exact ⟨x, hp.mem, hp.minimizes⟩

/-- The first variation along any feasible chord is nonnegative. -/
theorem IsWeightedProjection.stationary (hp : IsWeightedProjection K H y x)
    (hK : Convex ℝ K) (hh : H.PosSemidef) (hu : u ∈ K) :
    (y - x) ⬝ᵥ (H *ᵥ (u - x)) ≤ 0 :=
  hp.adaptive.stationary hK hh hu

theorem IsWeightedProjection.pythagorean (hp : IsWeightedProjection K H y x)
    (hK : Convex ℝ K) (hh : H.PosSemidef) (hu : u ∈ K) :
    energy H (y - x) + energy H (x - u) ≤ energy H (y - u) :=
  hp.adaptive.pythagorean hK hh hu

/-- Shared one-step inequality for online Newton step and AdaGrad. -/
theorem IsWeightedProjection.step (hh : H.PosSemidef) (hK : Convex ℝ K)
    (hu : u ∈ K) (hv : H *ᵥ v = g) {η : ℝ} {z : ι → ℝ}
    (hp : IsWeightedProjection K H (x - η • v) z) :
    2 * η * (g ⬝ᵥ (x - u)) ≤
      energy H (x - u) - energy H (z - u) + η^2 * (g ⬝ᵥ v) :=
  hp.adaptive.step hh hK hu hv

end LeanOCO

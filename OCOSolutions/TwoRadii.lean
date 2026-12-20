module

public import OCOSolutions.Geometry

@[expose] public section

/-!
# Exercise 6.5. A two-radius comparison

The strong-convexity specialization of LeanRegret’s two-radius inequality
is used in both the fixed and varying radius proofs.
-/

set_option autoImplicit false
namespace OCOSolutions.Geometry
open MeasureTheory Metric
open LeanOCO.Chapter06 LeanOCO.Chapter06.FKM

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {x u : E} {F : E → ℝ} {δ R H : ℝ}
local notation "Dir" => sphere (0 : E) 1
local notation "dimE" => (Module.finrank ℝ E : ℝ)

/-- The smaller sampling sphere is strictly inside the domain. -/
theorem query_interior (hc : Convex ℝ K) (hb : closedBall (0 : E) 1 ⊆ K)
    (hd : 0 < δ) (hdR : δ < R) (hR : R ≤ 1) (hx : x ∈ shrink K R) (v : Dir) :
    query δ x v ∈ interior K :=
  query_mem_interior hc hb hd hdR hR hx v

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

/-- A single FKM estimate controls the loss incurred at the smaller
radius, compared with any fixed decision in the original domain. -/
theorem two_radius_comparison (hc : Convex ℝ K) (hb : closedBall (0 : E) 1 ⊆ K)
    (hd : 0 < δ) (hdR : δ < R) (hR : R ≤ 1) (hmatch : R - δ = δ / dimE)
    (hx : x ∈ shrink K R) (hu : u ∈ K) (hH : 0 < H) (hsc : StrongConvexOn K H F)
    (hunit : ∀ y ∈ K, |F y| ≤ 1) :
    sphereAverage μ δ F x - F u + H/2 * ‖x - (1-R) • u‖^2 ≤
      inner ℝ (x - (1-R) • u) (∫ v, estimate δ F x v ∂uniformSphere μ) + 2*R :=
  two_radius_bound μ hc hb hd hdR hR hmatch hx hu hH.le hsc hunit

end
end OCOSolutions.Geometry

module

public import Mathlib.Analysis.Convex.Strong
public import LeanOCO.Chapter02.Polyak

/-!
# Supporting vectors of a strongly convex function

Mathlib states strong convexity along chords. The algorithms use a
quadratic lower bound at the current iterate. A supporting vector at
one endpoint suffices, even on the relative boundary of a convex set.
-/

@[expose] public section

namespace LeanOptML

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {f : E → ℝ} {α : ℝ} {x y v : E}

/-- A relative subgradient of a strongly convex function supports the
quadratic lower bound with the same parameter. No derivative is needed. -/
theorem strong_lower_of_subgradient (hc : StrongConvexOn K α f)
    (hx : x ∈ K) (hy : y ∈ K)
    (hv : ∀ z ∈ K, f x + inner ℝ v (z - x) ≤ f z) :
    f x + inner ℝ v (y - x) + α / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  let c := α / 2 * ‖y - x‖ ^ 2
  suffices h : c ≤ f y - f x - inner ℝ v (y - x) by
    dsimp only [c] at h
    linarith only [h]
  have hl : Tendsto (fun s : ℝ => c * (1 - s)) (𝓝[>] 0) (𝓝 c) := by
    have hcont : Continuous (fun s : ℝ => c * (1 - s)) :=
      continuous_const.mul (continuous_const.sub continuous_id)
    simpa only [sub_zero, mul_one] using (hcont.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  apply le_of_tendsto hl
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with s hs
  have hp := hs.1
  have hq := sub_pos.mpr hs.2
  have hw : s + (1 - s) = 1 := by ring
  have hz : s • y + (1 - s) • x ∈ K := hc.1 hy hx hp.le hq.le hw
  have hlower := hv _ hz
  have hupper := hc.2 hy hx hp.le hq.le hw
  rw [show s • y + (1 - s) • x - x = s • (y - x) by
        rw [sub_smul, one_smul, smul_sub]
        abel, real_inner_smul_right] at hlower
  simp only [smul_eq_mul] at hupper
  apply le_of_mul_le_mul_left _ hp
  dsimp only [c]
  linarith only [hlower, hupper]

/-- Feed Mathlib strong convexity and any selection of supporting
vectors into the Polyak estimates of LeanOCO. -/
theorem lowerModel_of_strongConvexOn {g : E → E}
    (hc : StrongConvexOn Set.univ α f) (hg : LeanOCO.Chapter02.LowerModel f g 0) :
    LeanOCO.Chapter02.LowerModel f g α := by
  intro a b
  apply strong_lower_of_subgradient hc (Set.mem_univ a) (Set.mem_univ b)
  intro z _
  simpa only [zero_div, zero_mul, add_zero] using hg a z

end LeanOptML

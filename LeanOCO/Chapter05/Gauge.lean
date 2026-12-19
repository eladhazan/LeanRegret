module

public import Mathlib.Analysis.Convex.Gauge

/-!
# When the gauge is a norm

Mathlib's `gauge_def'` writes the Minkowski functional as the infimum
of the positive scales r with r⁻¹ • x in K. The segment assumption is
`StarConvex ℝ 0 K`. In the reverse direction we need the unit ball
identity before we know that K is convex.
-/

@[expose] public section

namespace LeanOCO.Chapter05

open Filter Set
open scoped Topology Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

/-- The closed unit ball recovers a closed, absorbent set containing every
segment from zero to one of its points. -/
theorem gauge_le_one_iff_mem (hc : IsClosed K) (hs : StarConvex ℝ 0 K)
    (ha : Absorbent ℝ K) {x : E} : gauge K x ≤ 1 ↔ x ∈ K := by
  refine ⟨fun hx => ?_, gauge_le_one_of_mem⟩
  have hmem : ∀ᶠ r : ℝ in 𝓝[<] 1, r • x ∈ K := by
    filter_upwards [Ico_mem_nhdsLT one_pos] with r ⟨hr, hr'⟩
    have hlt : gauge K (r • x) < 1 := by
      rw [gauge_smul_of_nonneg hr]
      exact (mul_le_of_le_one_right hr hx).trans_lt hr'
    obtain ⟨y, hy, hxy⟩ := mem_openSegment_of_gauge_lt_one ha hlt
    exact hs.openSegment_subset hy hxy
  rw [← hc.closure_eq]
  refine mem_closure_of_tendsto ?_ hmem
  exact Tendsto.mono_left (Continuous.tendsto' (by fun_prop) _ _ (one_smul _ _)) inf_le_left

/-- Chapter 5, Exercise 8. The four norm axioms for the gauge are equivalent
to convexity of the underlying compact symmetric star-shaped neighborhood. -/
theorem gauge_isNorm_iff_convex (hc : IsCompact K) (hsym : ∀ x ∈ K, -x ∈ K)
    (hi : 0 ∈ interior K) (hs : StarConvex ℝ 0 K) :
    ((∀ x, 0 ≤ gauge K x) ∧
      (∀ x, gauge K x = 0 ↔ x = 0) ∧
      (∀ (a : ℝ) (x : E), gauge K (a • x) = |a| * gauge K x) ∧
      (∀ x y, gauge K (x + y) ≤ gauge K x + gauge K y)) ↔ Convex ℝ K := by
  have ha : Absorbent ℝ K := absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp hi)
  constructor
  · rintro ⟨_, _, hscale, htri⟩ x hx y hy a b ha₀ hb₀ hab
    apply (gauge_le_one_iff_mem hc.isClosed hs ha).mp
    refine (htri _ _).trans ?_
    rw [hscale, hscale, abs_of_nonneg ha₀, abs_of_nonneg hb₀]
    exact (add_le_add (mul_le_of_le_one_right ha₀ (gauge_le_one_of_mem hx))
      (mul_le_of_le_one_right hb₀ (gauge_le_one_of_mem hy))).trans_eq hab
  · intro hK
    refine ⟨gauge_nonneg, fun _ => gauge_eq_zero ha (hc.isVonNBounded ℝ), ?_, gauge_add_le hK ha⟩
    intro a x
    rw [← smul_eq_mul, ← gauge_smul_of_nonneg (abs_nonneg a)]
    rcases abs_choice a with h | h
    · rw [h]
    · rw [h, neg_smul, gauge_neg hsym]

end LeanOCO.Chapter05

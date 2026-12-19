module

public import LeanOCO.Chapter06.Barrier
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Barrier comparison via exponential concavity

Hazan, *Introduction to Online Convex Optimization*, Lemma 6.11.
The gradient-parameter inequality implies concavity of exp(−R/ν).
Its positivity along the open chord gives a bound up to the boundary
without assigning a finite value to the barrier there.
-/

@[expose] public section

namespace LeanOCO.Chapter06

open Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Minkowski gauge relative to x. The scale must be positive in the
defining set because the inverse of zero in Lean is zero. -/
noncomputable def radialGauge (K : Set E) (x y : E) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ x + t⁻¹ • (y - x) ∈ K}

variable [CompleteSpace E] {K : Set E} {R : E → ℝ} {dR : E → E}
  {H : E → E →L[ℝ] E} {ν : ℝ} {x y u : E} {t δ : ℝ}

namespace IsBarrier

theorem radial_mem (hB : IsBarrier K R dR H ν) (hx : x ∈ interior K)
    (hu : u ∈ K) (ht : t ∈ Ico (0 : ℝ) 1) :
    x + t • (u - x) ∈ interior K := by
  rw [show x + t • (u - x) = (1-t) • x + t • u by
    rw [sub_smul, one_smul, smul_sub]; abel]
  exact hB.convex.combo_interior_self_mem_interior hx hu (sub_pos.mpr ht.2) ht.1 (by ring)

/-- Exp-concavity on every radial segment, with the endpoint excluded. -/
theorem radial_concave (hB : IsBarrier K R dR H ν) (hx : x ∈ interior K) (hu : u ∈ K) :
    ConcaveOn ℝ (Ico (0 : ℝ) 1) (fun s => Real.exp (-ν⁻¹ * R (x + s • (u - x)))) := by
  let w := u - x
  let F : ℝ → ℝ := fun s => Real.exp (-ν⁻¹ * R (x + s • w))
  let G : ℝ → ℝ := fun s => inner ℝ (dR (x + s • w)) w
  let A : ℝ → ℝ := fun s => inner ℝ (H (x + s • w) w) w
  let F' : ℝ → ℝ := fun s => F s * (-ν⁻¹ * G s)
  let F'' : ℝ → ℝ := fun s => F s * (ν⁻¹) ^ 2 * (G s ^ 2 - ν * A s)
  have hν := hB.param_pos
  have hm (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) : x + s • w ∈ interior K :=
    hB.radial_mem hx hu hs
  have hd (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) : HasDerivAt F (F' s) s :=
    ((hB.chord_grad (hm s hs)).const_mul (-ν⁻¹)).exp
  have hd' (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) : HasDerivAt F' (F'' s) s := by
    have hg : HasDerivAt G (A s) s := hB.chord_hess (hm s hs)
    convert (hd s hs).fun_mul (hg.const_mul (-ν⁻¹)) using 1
    unfold F'' F'
    field_simp
    ring
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ico 0 1)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).hasDerivWithinAt)
    (fun s hs => (hd' s (interior_subset hs)).hasDerivWithinAt) ?_
  intro s hs
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    (sub_nonpos.mpr (hB.parameter _ (hm s (interior_subset hs)) w))

private theorem radial_exp (hB : IsBarrier K R dR H ν)
    (hx : x ∈ interior K) (hu : u ∈ K) (ht : t ∈ Ico (0 : ℝ) 1) :
    (1 - t) * Real.exp (-ν⁻¹ * R x) ≤ Real.exp (-ν⁻¹ * R (x + t • (u - x))) := by
  have hlim : Tendsto (fun s : ℝ => (1 - t / s) * Real.exp (-ν⁻¹ * R x)) (𝓝[<] 1)
      (𝓝 ((1 - t) * Real.exp (-ν⁻¹ * R x))) := by
    have hl : ContinuousAt (fun s : ℝ => (1 - t / s) * Real.exp (-ν⁻¹ * R x)) 1 := by
      fun_prop (disch := norm_num)
    simpa [ContinuousWithinAt] using hl.continuousWithinAt (s := Iio 1)
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsLT ht.2] with s hs
  have hs0 := ht.1.trans_lt hs.1
  have ht0 := div_nonneg ht.1 hs0.le
  have ht1 := sub_nonneg.mpr ((div_le_one hs0).mpr hs.1.le)
  have h := (hB.radial_concave hx hu).2 (left_mem_Ico.mpr zero_lt_one)
    (show s ∈ Ico (0 : ℝ) 1 from ⟨hs0.le, hs.2⟩) ht1 ht0 (by ring)
  simp only [smul_eq_mul, zero_smul, add_zero, mul_zero, zero_add, div_mul_cancel₀ _ hs0.ne'] at h
  exact (le_add_of_nonneg_right (mul_nonneg ht0 (Real.exp_pos _).le)).trans h

private theorem log_bound (hB : IsBarrier K R dR H ν) (hδ : 0 < δ)
    (he : δ * Real.exp (-ν⁻¹ * R x) ≤ Real.exp (-ν⁻¹ * R y)) :
    R y - R x ≤ ν * Real.log (1 / δ) := by
  have hl := Real.log_le_log (mul_pos hδ (Real.exp_pos _)) he
  rw [Real.log_mul hδ.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at hl
  rw [one_div, Real.log_inv]
  have hν := hB.param_pos
  field_simp at hl
  linarith only [hl]

/-- The comparison required by Theorem 6.13. The comparator u may
itself be on the boundary. The contraction is centered at x. -/
theorem radial (hB : IsBarrier K R dR H ν) (hx : x ∈ interior K)
    (hu : u ∈ K) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    x + (1 - δ) • (u - x) ∈ interior K ∧
      R (x + (1 - δ) • (u - x)) - R x ≤ ν * Real.log (1 / δ) := by
  have ht : 1 - δ ∈ Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr hδ', sub_lt_self _ hδ⟩
  refine ⟨hB.radial_mem hx hu ht, hB.log_bound hδ ?_⟩
  simpa only [sub_sub_cancel] using hB.radial_exp hx hu ht

omit [CompleteSpace E] in
theorem gauge_lt_one (x : E) (hy : y ∈ interior K) : radialGauge K x y < 1 := by
  have hc : ContinuousAt (fun s : ℝ => x + s⁻¹ • (y - x)) 1 := by
    fun_prop (disch := norm_num)
  have hm : ∀ᶠ s in 𝓝[<] (1 : ℝ), x + s⁻¹ • (y - x) ∈ K :=
    hc.continuousWithinAt.eventually (mem_interior_iff_mem_nhds.mp (by simpa using hy))
  obtain ⟨s, hs, hmem⟩ := ((show ∀ᶠ s : ℝ in 𝓝[<] 1, s ∈ Ioo (0 : ℝ) 1
    from Ioo_mem_nhdsLT zero_lt_one).and hm).exists
  exact lt_of_le_of_lt (csInf_le (s := {t : ℝ | 0 < t ∧ x + t⁻¹ • (y - x) ∈ K})
    ⟨0, fun _ ht => ht.1.le⟩ ⟨hs.1, hmem⟩) hs.2

/-- Lemma 6.11 for the actual infimum in the definition of the gauge. -/
theorem gauge_bound (hB : IsBarrier K R dR H ν) (hx : x ∈ interior K) (hy : y ∈ interior K) :
    R y - R x ≤ ν * Real.log (1 / (1 - radialGauge K x y)) := by
  have ha := Real.exp_pos (-ν⁻¹ * R x)
  have hb := Real.exp_pos (-ν⁻¹ * R y)
  apply hB.log_bound (sub_pos.mpr (gauge_lt_one x hy))
  have hl : 1 - Real.exp (-ν⁻¹ * R y) / Real.exp (-ν⁻¹ * R x) ≤ radialGauge K x y := by
    refine le_csInf ⟨1, zero_lt_one, by simpa using interior_subset hy⟩ ?_
    rintro s ⟨hs, hu⟩
    rw [sub_le_comm, le_div_iff₀ ha]
    by_cases hs' : s < 1
    · have h := hB.radial_exp hx hu ⟨hs.le, hs'⟩
      simpa only [add_sub_cancel_left, smul_inv_smul₀ hs.ne', add_sub_cancel] using h
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt hs')) ha.le).trans hb.le
  exact (le_div_iff₀ ha).mp (sub_le_comm.mp hl)

end IsBarrier

end LeanOCO.Chapter06

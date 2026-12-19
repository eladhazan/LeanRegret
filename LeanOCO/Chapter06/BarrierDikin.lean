module

public import LeanOCO.Chapter06.Barrier

/-!
# Dikin ellipsoid feasibility for Algorithm 24

The third derivative inequality controls the Hessian along every
interior portion of a Dikin radius. At any fixed fraction below one
the barrier value therefore has a finite upper bound. The closed
sublevel condition prevents the ray from reaching the boundary early.
For closed K the endpoint itself is feasible.
-/

@[expose] public section

namespace LeanOCO.Chapter06.IsBarrier

open Set Filter Topology LeanOCO.Chapter05

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {K : Set E} {R : E → ℝ} {dR : E → E} {H : E → E →L[ℝ] E} {ν : ℝ}
variable {x w : E} {b t : ℝ}

private theorem ray_mem (hB : IsBarrier K R dR H ν) (hx : x ∈ interior K)
    (ht : x + t • w ∈ interior K) (ht0 : 0 < t) (s : ℝ) (hs : s ∈ Icc 0 t) :
    x + s • w ∈ interior K := by
  have hh := hB.chord_mem hx ht (show s / t ∈ Icc (0 : ℝ) 1 from
    ⟨div_nonneg hs.1 ht0.le, (div_le_one ht0).mpr hs.2⟩)
  simpa only [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ ht0.ne'] using hh

/-- A common sublevel containing all feasible points on the truncated
radius. No estimate uniform as b tends to one is needed. -/
private theorem ray_sublevel (hB : IsBarrier K R dR H ν) (hx : x ∈ interior K)
    (hw : hessianNorm (H x) w ≤ 1) (hb : b < 1)
    (ht : t ∈ Icc 0 b) (hm : x + t • w ∈ interior K) :
    R (x + t • w) ≤ R x + (ν * ((1 - b)⁻¹) ^ 2 + 1) := by
  have hν := hB.param_pos
  let L := ν * ((1 - b)⁻¹) ^ 2 + 1
  have hL : 0 ≤ L := by unfold L; positivity
  by_cases hw0 : w = 0
  · simpa only [hw0, smul_zero, add_zero] using le_add_of_nonneg_right (a := R x) hL
  rcases ht.1.eq_or_lt with he | ht0
  · simpa only [← he, zero_smul, add_zero] using le_add_of_nonneg_right (a := R x) hL
  have hmem := hB.ray_mem hx hm ht0
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => R (x + s • w))
    (fun s : ℝ => inner ℝ (dR (x + s • w)) w) ht0
    (fun s hs => (hB.chord_grad (hmem s hs)).continuousAt.continuousWithinAt)
    (fun s hs => hB.chord_grad (hmem s (Ioo_subset_Icc_self hs)))
  have hq := hB.pos _ (hmem s (Ioo_subset_Icc_self hs)) w hw0
  have hi := (abs_le.mp (hB.inverse_length hw0 hs.1.le
    (fun r hr => hmem r ⟨hr.1, hr.2.trans hs.2.le⟩))).1
  have ha := (one_le_inv₀ (Real.sqrt_pos.mpr (hB.pos _ hx w hw0))).mpr hw
  have hlen : hessianNorm (H (x + s • w)) w ≤ (1 - b)⁻¹ := by
    apply (le_inv_comm₀ (Real.sqrt_pos.mpr hq) (sub_pos.mpr hb)).mpr
    change 1 ≤ (hessianNorm (H x) w)⁻¹ at ha
    change 1 - b ≤ (hessianNorm (H (x + s • w)) w)⁻¹
    linarith only [ha, hi, hs.2, ht.2]
  have hsquare := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlen 2
  rw [Real.sq_sqrt hq.le] at hsquare
  have hpar := hB.parameter _ (hmem s (Ioo_subset_Icc_self hs)) w
  have hbound : inner ℝ (dR (x + s • w)) w ≤ L := by
    unfold L
    nlinarith only [hpar, mul_le_mul_of_nonneg_left hsquare hν.le,
      sq_nonneg (inner ℝ (dR (x + s • w)) w - 1)]
  rw [he, zero_smul, add_zero, sub_zero, div_le_iff₀ ht0] at hbound
  have hu : L * t ≤ L := mul_le_of_le_one_right hL (ht.2.trans hb.le)
  exact sub_le_iff_le_add'.mp (hbound.trans hu)

/-- Every fraction below one along a Dikin radius stays in the interior. -/
theorem dikin_interior (hB : IsBarrier K R dR H ν) (hx : x ∈ interior K)
    (hw : Real.sqrt (inner ℝ (H x w) w) ≤ 1) (hb : b ∈ Ico (0 : ℝ) 1) :
    x + b • w ∈ interior K := by
  let z : ℝ → E := fun s => x + s • w
  let M := R x + (ν * ((1 - b)⁻¹) ^ 2 + 1)
  let A := z ⁻¹' interior K
  let B := z ⁻¹' {u ∈ interior K | R u ≤ M}
  have hz : Continuous z := by unfold z; fun_prop
  have ho : IsOpen A := isOpen_interior.preimage hz
  have hc : IsClosed B := (hB.closed_sublevel M).preimage hz
  have hcover : Icc (0 : ℝ) b ⊆ A ∪ Bᶜ := by
    intro s hs
    by_cases h : s ∈ B
    · exact Or.inl h.1
    exact Or.inr h
  by_contra h
  have h0 : (Icc (0 : ℝ) b ∩ A).Nonempty :=
    ⟨0, left_mem_Icc.mpr hb.1, by simpa [A, z] using hx⟩
  have h1 : (Icc (0 : ℝ) b ∩ Bᶜ).Nonempty :=
    ⟨b, right_mem_Icc.mpr hb.1, fun h' => h h'.1⟩
  obtain ⟨s, hs, hin, hout⟩ := isPreconnected_Icc A Bᶜ ho hc.isOpen_compl hcover h0 h1
  exact hout ⟨hin, hB.ray_sublevel hx hw hb.2 hs hin⟩

/-- Feasibility at radius one uses closedness of the decision set.
The endpoint need not be an interior point. -/
theorem dikin (hB : IsBarrier K R dR H ν) (hcl : IsClosed K)
    (hx : x ∈ interior K) (hw : Real.sqrt (inner ℝ (H x w) w) ≤ 1) :
    x + w ∈ K := by
  have hz : Continuous (fun s : ℝ => x + s • w) := by fun_prop
  have hl : Tendsto (fun s : ℝ => x + s • w) (𝓝[<] 1) (𝓝 (x + w)) := by
    simpa [ContinuousWithinAt] using hz.continuousWithinAt (x := 1) (s := Iio 1)
  apply hcl.mem_of_tendsto hl
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with s hs
  exact interior_subset (hB.dikin_interior hx hw hs)

end LeanOCO.Chapter06.IsBarrier

module

public import LeanOCO.Chapter06.Barrier

/-!
# Full rank of the barrier Hessian on a bounded body

In §6.5, the third derivative inequality propagates zero curvature along
a chord. The gradient bound then makes the barrier constant on that chord.
Its closed sublevels prevent the chord from ending at a finite boundary.
Thus no nonzero direction of zero curvature is possible on a bounded body.
-/

@[expose] public section

namespace LeanOCO.Chapter06.IsBarrier

open Set

/-- The regularized reciprocal square root is 1-Lipschitz. This avoids
dividing by the curvature at points where it might vanish. -/
private theorem inverse_sqrt_change {q : ℝ → ℝ} {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε)
    (hq : ∀ s ∈ Icc 0 t, 0 ≤ q s)
    (hdq : ∀ s ∈ Icc 0 t, ∃ c : ℝ, HasDerivAt q c s ∧ |c| ≤ 2 * Real.sqrt (q s) ^ 3) :
    |(Real.sqrt (q t + ε))⁻¹ - (Real.sqrt (q 0 + ε))⁻¹| ≤ t := by
  let F (s : ℝ) := (Real.sqrt (q s + ε))⁻¹
  have hd (s : ℝ) (hs : s ∈ Icc 0 t) : ∃ c, HasDerivAt F c s ∧ |c| ≤ 1 := by
    have hp : 0 < q s + ε := add_pos_of_nonneg_of_pos (hq s hs) hε
    have hpos := Real.sqrt_pos.mpr hp
    obtain ⟨c, hc, hb⟩ := hdq s hs
    refine ⟨_, ((hc.add_const ε).sqrt hp.ne').inv hpos.ne', ?_⟩
    rw [abs_div, abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sqrt (q s + ε)),
      abs_of_pos (by positivity : 0 < Real.sqrt (q s + ε) ^ 2)]
    rw [div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    have hu : Real.sqrt (q s) ≤ Real.sqrt (q s + ε) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right hε.le)
    exact (hb.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hu 3) (by norm_num))).trans_eq (by ring)
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope F (deriv F) ht
    (fun s hs => (hd s hs).choose_spec.1.continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Ioo_subset_Icc_self hs)).choose_spec.1.differentiableAt.hasDerivAt)
  obtain ⟨v, hv, hb⟩ := hd c (Ioo_subset_Icc_self hc)
  rw [hv.deriv] at he
  rw [he, abs_div, sub_zero, abs_of_pos ht, div_le_iff₀ ht, one_mul] at hb
  exact hb

/-- A single sufficiently small regularization rules out positive curvature
at the other end of a chord starting in a flat direction. -/
theorem curvature_zero {q : ℝ → ℝ} {t : ℝ} (ht : 0 < t) (h0 : q 0 = 0)
    (hq : ∀ s ∈ Icc 0 t, 0 ≤ q s)
    (hdq : ∀ s ∈ Icc 0 t, ∃ c : ℝ, HasDerivAt q c s ∧ |c| ≤ 2 * Real.sqrt (q s) ^ 3) :
    q t = 0 := by
  by_contra hn
  have hp := lt_of_le_of_ne (hq t (right_mem_Icc.mpr ht.le)) (Ne.symm hn)
  let M := (Real.sqrt (q t))⁻¹ + t + 1
  have hM : 0 < M := by unfold M; positivity
  have hi := inverse_sqrt_change ht (by positivity : 0 < (M⁻¹) ^ 2) hq hdq
  rw [h0, zero_add, Real.sqrt_sq (by positivity : 0 ≤ M⁻¹), inv_inv] at hi
  have hu : (Real.sqrt (q t + (M⁻¹)^2))⁻¹ ≤ (Real.sqrt (q t))⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
  have hlo := (abs_le.mp hi).1
  change -t ≤ (Real.sqrt (q t + (M⁻¹)^2))⁻¹ - ((Real.sqrt (q t))⁻¹ + t + 1) at hlo
  linarith only [hu, hlo]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {K : Set E} {R : E → ℝ} {dR : E → E} {H : E → E →L[ℝ] E} {ν : ℝ}

/-- Definition 6.10 on a bounded domain. No positive definiteness or
invertibility assumption is needed to construct the barrier used below. -/
theorem of_bounded (hK : Bornology.IsBounded K) (hconv : Convex ℝ K) (hν : 0 < ν)
    (hcl : ∀ a : ℝ, IsClosed {z ∈ interior K | R z ≤ a})
    (hgrad : ∀ z ∈ interior K, HasGradientAt R (dR z) z)
    (hhess : ∀ z ∈ interior K, HasFDerivAt dR (H z) z)
    (hthird : ∀ x w : E, ∀ t : ℝ, x + t • w ∈ interior K →
      ∃ c : ℝ, HasDerivAt (fun s : ℝ => inner ℝ (H (x + s • w) w) w) c t ∧
        |c| ≤ 2 * Real.sqrt (inner ℝ (H (x + t • w) w) w) ^ 3)
    (hpar : ∀ z ∈ interior K, ∀ w : E, inner ℝ (dR z) w ^ 2 ≤ ν * inner ℝ (H z w) w) :
    IsBarrier K R dR H ν := by
  refine ⟨hconv, hν, hcl, hgrad, hhess, ?_, hthird, hpar⟩
  intro x hx w hw
  have hnon (z : E) (hz : z ∈ interior K) : 0 ≤ inner ℝ (H z w) w := by
    have hp := (sq_nonneg _).trans (hpar z hz w)
    exact nonneg_of_mul_nonneg_right hp hν
  by_contra h
  have hzero := le_antisymm (le_of_not_gt h) (hnon x hx)
  let z : ℝ → E := fun s => x + s • w
  have hz0 : z 0 = x := by simp [z]
  have flat (t : ℝ) (ht : 0 < t) (hm : z t ∈ interior K) : R (z t) ≤ R x := by
    have hmem (s : ℝ) (hs : s ∈ Icc 0 t) : z s ∈ interior K := by
      have hr := (div_le_one ht).mpr hs.2
      have hm' := hconv.interior hx hm (sub_nonneg.mpr hr) (div_nonneg hs.1 ht.le)
        (sub_add_cancel 1 (s / t))
      unfold z at hm' ⊢
      rw [sub_smul, one_smul, smul_add, smul_smul, div_mul_cancel₀ _ ht.ne'] at hm'
      simpa only [← add_assoc, sub_add_cancel] using hm'
    have hd (s : ℝ) (hs : s ∈ Icc 0 t) :
        HasDerivAt (fun r : ℝ => R (z r)) (inner ℝ (dR (z s)) w) s := by
      have hz : HasDerivAt z w s := by
        simpa [z] using ((hasDerivAt_id s).smul_const w).const_add x
      exact (hgrad _ (hmem s hs)).hasFDerivAt.comp_hasDerivAt s hz
    obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope (fun r : ℝ => R (z r))
      (fun r : ℝ => inner ℝ (dR (z r)) w) ht
      (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
      (fun r hr => hd r (Ioo_subset_Icc_self hr))
    have hs' (r : ℝ) (hr : r ∈ Icc 0 s) := hmem r ⟨hr.1, hr.2.trans hs.2.le⟩
    have hq : inner ℝ (H (z s) w) w = 0 :=
      curvature_zero (q := fun r => inner ℝ (H (z r) w) w) hs.1
        (by simpa only [hz0] using hzero)
        (fun r hr => hnon _ (hs' r hr)) (fun r hr => hthird x w r (hs' r hr))
    have hg := hpar _ (hmem s (Ioo_subset_Icc_self hs)) w
    rw [hq, mul_zero] at hg
    have hv : inner ℝ (dR (z s)) w = 0 := by nlinarith only [hg]
    rw [hv, hz0, sub_zero, eq_div_iff ht.ne', zero_mul] at he
    exact sub_nonpos.mp (le_of_eq he.symm)
  -- The ray cannot leave a closed sublevel while still in the interior.
  obtain ⟨C, hC⟩ := hK.exists_norm_le
  let b := (C + ‖x‖ + 1) / ‖w‖
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC x (interior_subset hx))
  have hw' := norm_pos_iff.mpr hw
  have hb : 0 < b := by unfold b; positivity
  have hout : z b ∉ interior K := by
    intro hi
    have hn := (norm_sub_le (z b) x).trans (add_le_add (hC _ (interior_subset hi)) (le_refl ‖x‖))
    have he : z b - x = b • w := by unfold z; abel
    rw [he, norm_smul, Real.norm_of_nonneg hb.le] at hn
    unfold b at hn
    rw [div_mul_cancel₀ _ hw'.ne'] at hn
    linarith
  let A := z ⁻¹' interior K
  let B := z ⁻¹' {u ∈ interior K | R u ≤ R x}
  have hz : Continuous z := by unfold z; fun_prop
  have ho : IsOpen A := isOpen_interior.preimage hz
  have hc : IsClosed B := (hcl (R x)).preimage hz
  have hcover : Icc (0 : ℝ) b ⊆ A ∪ Bᶜ := by
    intro s _
    by_cases hs : s ∈ B
    · exact Or.inl hs.1
    exact Or.inr hs
  have h0 : (Icc (0 : ℝ) b ∩ A).Nonempty :=
    ⟨0, left_mem_Icc.mpr hb.le, by simpa only [A, mem_preimage, hz0] using hx⟩
  have h1 : (Icc (0 : ℝ) b ∩ Bᶜ).Nonempty :=
    ⟨b, right_mem_Icc.mpr hb.le, fun h' => hout h'.1⟩
  obtain ⟨s, hs, hin, hout'⟩ := isPreconnected_Icc A Bᶜ ho hc.isOpen_compl hcover h0 h1
  apply hout'
  refine ⟨hin, ?_⟩
  rcases hs.1.eq_or_lt with hs0 | hs0
  · rw [← hs0, hz0]
  exact flat s hs0 hin

/-- Positive definiteness gives full rank, stated as injectivity of the Hessian. -/
theorem hessian_injective (hB : IsBarrier K R dR H ν) {x : E} (hx : x ∈ interior K) :
    Function.Injective (H x) := by
  intro v w hv
  by_contra h
  have hp := hB.pos x hx (v - w) (sub_ne_zero.mpr h)
  rw [map_sub, hv, sub_self, inner_zero_left] at hp
  exact lt_irrefl _ hp

end LeanOCO.Chapter06.IsBarrier

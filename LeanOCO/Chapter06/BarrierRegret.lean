module

public import LeanOCO.Chapter06.BarrierRadial
public import LeanOCO.Chapter06.BarrierDikin
public import LeanOCO.Chapter05.RFTL

/-!
# Pathwise regret for the SCRiBLe barrier update

Algorithm 24 and Theorem 6.13 in Hazan, *Introduction to Online Convex
Optimization*. The optimization domain is contracted about the initial
barrier minimizer. Two constrained first-order inequalities give the
stability estimate, including at the boundary of the contracted domain.
-/

@[expose] public section

namespace LeanOCO.Chapter06.IsBarrier

open LeanOCO.Chapter05 Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {K : Set E} {R : E → ℝ} {dR : E → E} {H : E → E →L[ℝ] E} {ν : ℝ}
variable {x₀ u y : E} {x g : ℕ → E} {T t : ℕ} {η δ M : ℝ}

theorem rftl_interior (hB : IsBarrier K R dR H ν)
    (run : IsRFTLRun ((fun z => x₀ + (1 - δ) • (z - x₀)) '' K) R g x η T)
    (hx₀ : x₀ ∈ interior K) (hδ : 0 < δ) (hδ' : δ ≤ 1) (ht : t ≤ T) :
    x t ∈ interior K := by
  obtain ⟨z, hz, he⟩ := run.mem t ht
  rw [← he]
  exact (hB.radial hx₀ hz hδ hδ').1

private theorem contract_convex (hB : IsBarrier K R dR H ν) (x₀ : E) (δ : ℝ) :
    Convex ℝ ((fun z => x₀ + (1 - δ) • (z - x₀)) '' K) := by
  rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ a b ha hb hab
  refine ⟨_, hB.convex hv hw ha hb hab, ?_⟩
  dsimp only
  rw [smul_add a, smul_add b, add_add_add_comm, ← add_smul, hab, one_smul,
    smul_comm a (1 - δ), smul_comm b (1 - δ), ← smul_add, smul_sub a, smul_sub b,
    sub_add_sub_comm, ← add_smul, hab, one_smul]

private theorem optimality (hB : IsBarrier K R dR H ν) {C : Set E}
    (run : IsRFTLRun C R g x η T) (hC : Convex ℝ C)
    (hx : x t ∈ interior K) (ht : t ≤ T) (hy : y ∈ C) :
    0 ≤ inner ℝ (dR (x t) + η • ∑ s ∈ range t, g s) (y - x t) := by
  let p := η • ∑ s ∈ range t, g s
  have hm : IsMinOn (rftlObjective R g η t) C (x t) := fun z hz => run.optimal t ht z hz
  have hd : HasGradientAt (rftlObjective R g η t) (dR (x t) + p) (x t) := by
    have he : rftlObjective R g η t = fun z => R z + (InnerProductSpace.toDual ℝ E p) z := by
      funext z
      rw [InnerProductSpace.toDual_apply_apply, show p = η • ∑ s ∈ range t, g s from rfl,
        real_inner_smul_left, sum_inner]
      rfl
    rw [he, hasGradientAt_iff_hasFDerivAt, map_add]
    exact (hB.grad _ hx).hasFDerivAt.fun_add (InnerProductSpace.toDual ℝ E p).hasFDerivAt
  exact LeanOCO.Chapter02.first_order_optimality hC (run.mem t ht) hm hd hy

/-- The pathwise part of Theorem 6.13. The upper bound M on the
estimated gradients is in the local dual norms at the current iterates. -/
theorem rftl_bound (hB : IsBarrier K R dR H ν)
    (run : IsRFTLRun ((fun z => x₀ + (1 - δ) • (z - x₀)) '' K) R g x η T)
    (hstart : x 0 = x₀) (hx₀ : x₀ ∈ interior K) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hM : 0 ≤ M) (hsmall : η * M ≤ 1 / 4)
    (hg : ∀ t < T, ∀ h : E, |inner ℝ (g t) h| ≤ M * Real.sqrt (inner ℝ (H (x t) h) h))
    (hu : u ∈ K) :
    ∑ t ∈ range T, inner ℝ (g t) (x t - (x₀ + (1 - δ) • (u - x₀))) ≤
      2 * η * M ^ 2 * T + (ν * Real.log (1 / δ)) / η := by
  let C := (fun z => x₀ + (1 - δ) • (z - x₀)) '' K
  let v := x₀ + (1 - δ) • (u - x₀)
  have hc : Convex ℝ C := hB.contract_convex x₀ δ
  have hv : v ∈ C := ⟨u, hu, rfl⟩
  have hstab (t : ℕ) (ht : t < T) : inner ℝ (g t) (x t - x (t + 1)) ≤ 2 * η * M ^ 2 := by
    have h0 := hB.rftl_interior run hx₀ hδ hδ' ht.le
    have h1 := hB.rftl_interior run hx₀ hδ hδ' (Nat.succ_le_of_lt ht)
    have hprev := hB.optimality run hc h0 ht.le (run.mem (t + 1) ht)
    have hnext := hB.optimality run hc h1 ht (run.mem t ht.le)
    rw [sum_range_succ, smul_add] at hnext
    exact hB.shift_bound h0 h1 hprev hnext (hg t ht _) run.positive hM hsmall
  have hs : ∑ t ∈ range T, inner ℝ (g t) (x t - x (t + 1)) ≤ 2 * η * M ^ 2 * T := by
    refine (sum_le_sum (fun t ht => hstab t (mem_range.mp ht))).trans_eq ?_
    rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
  have hr : R v - R (x 0) ≤ ν * Real.log (1 / δ) := by
    rw [hstart]
    exact (hB.radial hx₀ hu hδ hδ').2
  have hh := run.regret_le_stability (f := fun t z => inner ℝ (g t) z) hv
    (fun t _ => by rw [inner_sub_right, add_sub_cancel])
  simp only [← inner_sub_right] at hh
  exact hh.trans (add_le_add hs (div_le_div_of_nonneg_right hr run.positive.le))

/-- A stationary point minimizes the barrier over its entire domain.
This follows directly from the secant estimate. -/
theorem center_min (hB : IsBarrier K R dR H ν) (hx₀ : x₀ ∈ interior K)
    (hzero : dR x₀ = 0) : IsMinOn R (interior K) x₀ := by
  intro z hz
  let w := z - x₀
  have hm (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : x₀ + s • w ∈ interior K :=
    hB.chord_mem hx₀ hz hs
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => R (x₀ + s • w))
    (fun s : ℝ => inner ℝ (dR (x₀ + s • w)) w) zero_lt_one
    (fun s hs => (hB.chord_grad (hm s hs)).continuousAt.continuousWithinAt)
    (fun s hs => hB.chord_grad (hm s (Set.Ioo_subset_Icc_self hs)))
  have hs := hB.secant hx₀ (hm c (Set.Ioo_subset_Icc_self hc))
  have hl := le_trans (div_nonneg (sq_nonneg _)
    (add_nonneg zero_le_one (Real.sqrt_nonneg _))) hs
  rw [hzero, inner_zero_left, sub_zero, add_sub_cancel_left, real_inner_smul_right] at hl
  have hpos := nonneg_of_mul_nonneg_right hl hc.1
  rw [he, one_smul, show x₀ + w = z by unfold w; abel, zero_smul, add_zero, sub_zero,
    div_one] at hpos
  exact sub_nonneg.mp hpos

/-- On a compact body, each contracted-domain objective really has a
minimizer. A prescribed stationary center can be used as the first play. -/
theorem exists_rftl (hB : IsBarrier K R dR H ν) (hc : IsCompact K)
    (hx₀ : x₀ ∈ interior K) (hzero : dR x₀ = 0) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hη : 0 < η) (g : ℕ → E) (T : ℕ) :
    ∃ x : ℕ → E, x 0 = x₀ ∧ IsRFTLRun ((fun z => x₀ + (1 - δ) • (z - x₀)) '' K) R g x η T := by
  let C := (fun z => x₀ + (1 - δ) • (z - x₀)) '' K
  have hc' : IsCompact C := hc.image (by fun_prop)
  have h0 : x₀ ∈ C := ⟨x₀, interior_subset hx₀, by simp⟩
  have hC : C ⊆ interior K := by
    rintro _ ⟨u, hu, rfl⟩
    exact (hB.radial hx₀ hu hδ hδ').1
  have hR : ContinuousOn R C :=
    fun z hz => (hB.grad z (hC hz)).hasFDerivAt.continuousAt.continuousWithinAt
  obtain ⟨x, run⟩ := exists_rftlRun hc' ⟨x₀, h0⟩ hR hη g T
  refine ⟨fun t => if t = 0 then x₀ else x t, by simp, hη, ?_, ?_⟩
  · intro t ht
    split
    · exact h0
    exact run.mem t ht
  · intro t ht z hz
    split
    · next he =>
        subst t
        simpa [rftlObjective] using (show R x₀ ≤ R z from hB.center_min hx₀ hzero (hC hz))
    exact run.optimal t ht z hz

/-- The initialization in Algorithm 24 exists on a compact body.
The closed sublevel through any interior point is compact and contains
a minimizer of the barrier over its entire domain. -/
theorem exists_center (hB : IsBarrier K R dR H ν) (hc : IsCompact K)
    (hne : (interior K).Nonempty) : ∃ z ∈ interior K, dR z = 0 := by
  obtain ⟨y, hy⟩ := hne
  let S := {v ∈ interior K | R v ≤ R y}
  have hS : IsCompact S := hc.of_isClosed_subset (hB.closed_sublevel (R y))
    (fun _ hv => interior_subset hv.1)
  have hyS : y ∈ S := ⟨hy, le_rfl⟩
  have hcon : ContinuousOn R S :=
    fun v hv => (hB.grad v hv.1).hasFDerivAt.continuousAt.continuousWithinAt
  obtain ⟨z, hz, hmin⟩ := hS.exists_isMinOn ⟨y, hyS⟩ hcon
  have hm : IsMinOn R (interior K) z := by
    intro v hv
    rcases le_total (R v) (R y) with h | h
    · exact hmin ⟨hv, h⟩
    exact hz.2.trans h
  have hd := (hm.isLocalMin (isOpen_interior.mem_nhds hz.1)).hasFDerivAt_eq_zero
    (hB.grad z hz.1).hasFDerivAt
  refine ⟨z, hz.1, (InnerProductSpace.toDual ℝ E).injective ?_⟩
  rw [map_zero]
  exact hd

end LeanOCO.Chapter06.IsBarrier

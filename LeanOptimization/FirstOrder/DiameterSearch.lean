module

public import LeanOptimization.FirstOrder.UnknownScales
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-! # Discovering a diameter bound with a projection oracle

Hazan, *Optimization for Machine Learning*, Exercise 4.2.

There are two coordinate probes per dimension in a pass. Neither the test
nor the doubling schedule uses any information about the diameter. -/

set_option autoImplicit false
noncomputable section
namespace LeanOptimization.UnknownScales

open Finset

variable {n : ℕ}
variable {K : Set (EuclideanSpace ℝ (Fin n))}
    {P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {a u v : EuclideanSpace ℝ (Fin n)} {U : ℝ}

/-- A pass over the two orientations of every coordinate. -/
def passes (P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (a : EuclideanSpace ℝ (Fin n)) (U : ℝ) : Prop :=
  ∀ i : Fin n, ∀ s : ℝ, s = U ∨ s = -U →
    ‖P (a + EuclideanSpace.single i s) - a‖ ≤ U / (4 * Real.sqrt n)

private theorem probe_bound (hc : Convex ℝ K) (hb : Bornology.IsBounded K)
    (hp : ∀ y, IsProjection K y (P y)) (hu : u ∈ K) :
    inner ℝ v (u - a) ≤ (‖v‖ + Metric.diam K) * ‖P (a + v) - a‖ := by
  set z := P (a + v)
  have hz : IsProjection K (a + v) z := hp _
  have hz' := (norm_eq_iInf_iff_real_inner_le_zero hc hz.mem).mp hz.nearest u hu
  rw [show a + v - z = v - (z - a) by abel, inner_sub_left] at hz'
  have hd : ‖u - z‖ ≤ Metric.diam K := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hb hu hz.mem
  calc
    inner ℝ v (u - a) = inner ℝ v (u - z) + inner ℝ v (z - a) := by
      rw [← inner_add_right, sub_add_sub_cancel]
    _ ≤ ‖z - a‖ * Metric.diam K + ‖v‖ * ‖z - a‖ := by
      apply add_le_add _ ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
      exact (sub_nonpos.mp hz').trans (((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
        (mul_le_mul_of_nonneg_left hd (norm_nonneg _)))
    _ = _ := by ring

private theorem coordinate (hc : Convex ℝ K) (hb : Bornology.IsBounded K)
    (hp : ∀ y, IsProjection K y (P y)) (ht : passes P a U) (hU : 0 < U)
    (hu : u ∈ K) (i : Fin n) :
    |(u - a) i| ≤ (U + Metric.diam K) / (4 * Real.sqrt n) := by
  have h (s : ℝ) (hs : s = U ∨ s = -U) :
      s * (u - a) i ≤ U * ((U + Metric.diam K) / (4 * Real.sqrt n)) := by
    have hv : ‖EuclideanSpace.single i s‖ = U := by
      rw [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]
      rcases hs with hs|hs <;> rw [hs] <;> simp [abs_of_pos hU]
    have h := probe_bound (v := EuclideanSpace.single i s) (a := a) hc hb hp hu
    rw [hv, EuclideanSpace.inner_single_left] at h
    simp only [starRingEnd_apply, star_trivial] at h
    refine h.trans ((mul_le_mul_of_nonneg_left (ht i s hs)
      (add_nonneg hU.le Metric.diam_nonneg)).trans_eq ?_)
    ring
  apply le_of_mul_le_mul_left _ hU
  rcases le_total 0 ((u - a) i) with hpos | hneg
  · rw [abs_of_nonneg hpos]
    exact h U (.inl rfl)
  · rw [abs_of_nonpos hneg, mul_neg, ← neg_mul]
    exact h (-U) (.inr rfl)

/-- The signed coordinate tests certify an upper bound on every pairwise distance. -/
theorem certified (hn : 0 < n) (hc : Convex ℝ K) (hb : Bornology.IsBounded K)
    (hp : ∀ y, IsProjection K y (P y)) (ht : passes P a U) (hU : 0 < U) :
    Metric.diam K ≤ U := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos_of_pos hnR
  let R := (U + Metric.diam K) / (4 * Real.sqrt n)
  have hR : 0 ≤ R := div_nonneg (add_nonneg hU.le Metric.diam_nonneg) (by positivity)
  have point (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ K) : ‖x - a‖ ≤ (U + Metric.diam K) / 4 := by
    apply le_of_sq_le_sq _ (div_nonneg (add_nonneg hU.le Metric.diam_nonneg) (by norm_num))
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _i : Fin n, R ^ 2 := Finset.sum_le_sum fun i _ =>
        sq_le_sq.mpr (by rw [abs_of_nonneg hR]; exact coordinate hc hb hp ht hU hx i)
      _ = (n : ℝ) * R ^ 2 := by simp
      _ = _ := by
        rw [show (n : ℝ) * R ^ 2 = (Real.sqrt n * R) ^ 2 by
          rw [mul_pow, Real.sq_sqrt (by positivity)]]
        unfold R
        field_simp
  have hd : Metric.diam K ≤ (U + Metric.diam K) / 2 := by
    apply Metric.diam_le_of_forall_dist_le
      (div_nonneg (add_nonneg hU.le Metric.diam_nonneg) (by norm_num))
    intro x hx y hy
    have h := dist_triangle_right x y a
    rw [dist_eq_norm x a, dist_eq_norm y a] at h
    linarith only [h, point x hx, point y hy]
  linarith

/-- Doubling terminates. The least successful index is bounded by any
index whose radius is at least four times √n times the true diameter. -/
theorem find_bound (hn : 0 < n) (hc : Convex ℝ K) (hb : Bornology.IsBounded K)
    (hp : ∀ y, IsProjection K y (P y)) (ha : a ∈ K) :
    ∃ k : ℕ, passes P a (2 ^ k) ∧ Metric.diam K ≤ (2 : ℝ)^k ∧
      (∀ j < k, ¬ passes P a (2 ^ j)) ∧
      ∀ m : ℕ, 4 * Real.sqrt n * Metric.diam K ≤ (2 : ℝ)^m → k ≤ m := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos_of_pos hnR
  have big (m : ℕ) (h : 4 * Real.sqrt n * Metric.diam K ≤ (2 : ℝ)^m) :
      passes P a (2 ^ m) := by
    intro i s _
    rw [le_div_iff₀ (by positivity), mul_comm]
    have hd := Metric.dist_le_diam_of_mem hb (hp (a + EuclideanSpace.single i s)).mem ha
    rw [dist_eq_norm] at hd
    exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans h
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (4 * Real.sqrt n * Metric.diam K)
    (show (1 : ℝ) < 2 by norm_num)
  have hex : ∃ k : ℕ, passes P a (2 ^ k) := ⟨m, big m hm.le⟩
  exact ⟨Nat.find hex, Nat.find_spec hex,
    certified hn hc hb hp (Nat.find_spec hex) (by positivity),
    fun _ hj => Nat.find_min hex hj, fun m h => Nat.find_min' hex (big m h)⟩

/-- Select the first passing scale before any losses are observed. The same
scale guarantees feasibility and bounds regret by the square root of the
realized gradient energy for every horizon, with no gradient bound supplied. -/
theorem unknown_scales_energy (hn : 0 < n) (hc : Convex ℝ K) (hk : IsCompact K)
    (hp : ∀ y, IsProjection K y (P y)) :
    ∃ k : ℕ, passes P (P 0) (2 ^ k) ∧ (∀ j < k, ¬ passes P (P 0) (2 ^ j)) ∧
    ∀ g : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ t, (play P (P 0) (2 ^ k) g t).x ∈ K) ∧
      ∀ (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (T : ℕ), ∀ u ∈ K,
        (∀ t < T, f t (play P (P 0) (2 ^ k) g t).x +
          inner ℝ (g t) (u - (play P (P 0) (2 ^ k) g t).x) ≤ f t u) →
        ∑ t ∈ range T, (f t (play P (P 0) (2 ^ k) g t).x - f t u) ≤
          28 * Metric.diam K * Real.sqrt (∑ t ∈ range T, ‖g t‖ ^ 2) := by
  obtain ⟨k, test, hu, first, _⟩ := find_bound hn hc hk.isBounded hp (hp 0).mem
  have hd (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ K) (y) (hy : y ∈ K) :
      ‖x - y‖ ≤ Metric.diam K := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hk.isBounded hx hy
  exact ⟨k, test, first, fun g =>
    ⟨feasible g hc (hp 0).mem hp hd hu (by positivity),
     fun f T => energy_regret g f T hc (hp 0).mem hp hd hu (by positivity)⟩⟩

/-- With bounded gradients, the first successful search index works for
every horizon and loss sequence. Only the conclusion uses the diameter. -/
theorem unknown_scales (hn : 0 < n) (hc : Convex ℝ K) (hk : IsCompact K)
    (hp : ∀ y, IsProjection K y (P y)) :
    ∃ k : ℕ, passes P (P 0) (2 ^ k) ∧ (∀ j < k, ¬ passes P (P 0) (2 ^ j)) ∧
    ∀ (g : ℕ → EuclideanSpace ℝ (Fin n)) (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
      (T : ℕ) (G : ℝ), 0 ≤ G → (∀ t < T, ‖g t‖ ≤ G) →
      ∀ u ∈ K, (∀ t < T, f t (play P (P 0) (2 ^ k) g t).x +
        inner ℝ (g t) (u - (play P (P 0) (2 ^ k) g t).x) ≤ f t u) →
        ∑ t ∈ range T, (f t (play P (P 0) (2 ^ k) g t).x - f t u) ≤
          28 * Metric.diam K * G * Real.sqrt T := by
  obtain ⟨k, test, hu, first, _⟩ := find_bound hn hc hk.isBounded hp (hp 0).mem
  refine ⟨k, test, first, ?_⟩
  intro g f T G hG hg u hm hsub
  apply regret g f T hc (hp 0).mem hp _ hu (by positivity) hG hg u hm hsub
  intro x hx y hy
  rw [← dist_eq_norm]
  exact Metric.dist_le_diam_of_mem hk.isBounded hx hy

end LeanOptimization.UnknownScales

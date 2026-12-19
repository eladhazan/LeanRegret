module

public import LeanOCO.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Dyadic lifetimes in Algorithm 33

Hazan, *Introduction to Online Convex Optimization*, §10.5.1.
At level k an expert born on a multiple of 2^k lives through age
4·2^k + 1. Taking the union over levels selects the longest applicable
lifetime, which is the one at the largest power dividing the start.
-/

@[expose] public section

namespace LeanOCO.Chapter10

open Finset

/-- The properties of the pool needed by the exponential update. -/
structure Schedule (S : ℕ → Finset ℕ) : Prop where
  dates : ∀ t, S t ⊆ Icc 1 t
  born : ∀ t, 1 ≤ t → t ∈ S t
  older : ∀ t, (S (t+1)).erase (t+1) ⊆ S t

theorem full_schedule : Schedule (fun t => Icc 1 t) := by
  refine ⟨fun _ => Subset.rfl, fun _ ht => mem_Icc.mpr ⟨ht,le_rfl⟩, ?_⟩
  intro t i hi
  simp only [mem_erase, mem_Icc] at hi ⊢
  omega

/-- An expert cannot reenter the working set after it leaves. -/
theorem Schedule.persist {S : ℕ → Finset ℕ} (h : Schedule S)
    {i r t : ℕ} (hi : i ∈ S t) (hir : i ≤ r) (hrt : r ≤ t) : i ∈ S r := by
  induction t with
  | zero => simpa [show r = 0 by omega] using hi
  | succ t ih =>
    by_cases he : r = t+1
    · simpa [he] using hi
    · exact ih (h.older t (mem_erase.mpr ⟨by omega, hi⟩)) (by omega)

/-- At most six successive multiples are inspected at any given level. -/
def level (t d : ℕ) : Finset ℕ :=
  ((range 6).image (fun j => (t/d-j)*d)).filter (fun i => 1 ≤ i ∧ i ≤ t ∧ t ≤ i + 4*d + 1)

/-- FLH2 working set at time t. -/
def alive (t : ℕ) : Finset ℕ :=
  (range (Nat.log 2 t + 1)).biUnion fun k => level t (2^k)

theorem mem_level {i t d : ℕ} (hd : 0 < d) :
    i ∈ level t d ↔ 1 ≤ i ∧ i ≤ t ∧ d ∣ i ∧ t ≤ i + 4*d + 1 := by
  rw [level, mem_filter]
  constructor
  · rintro ⟨hj,hi,hit,ha⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp hj
    exact ⟨hi,hit,dvd_mul_left _ _,ha⟩
  · rintro ⟨hi,hit,hm,ha⟩
    have hu := Nat.div_le_div_right hit (c := d)
    have hq : t/d < i/d+6 := by
      rw [Nat.div_lt_iff_lt_mul hd, add_mul, Nat.div_mul_cancel hm]
      omega
    refine ⟨mem_image.mpr ⟨t/d - i/d, mem_range.mpr (by omega), ?_⟩, hi, hit, ha⟩
    rw [Nat.sub_sub_self hu, Nat.div_mul_cancel hm]

theorem mem_alive {i t : ℕ} :
    i ∈ alive t ↔ 1 ≤ i ∧ i ≤ t ∧ ∃ k : ℕ, 2^k ∣ i ∧ t ≤ i + 4*2^k + 1 := by
  rw [alive, mem_biUnion]
  constructor
  · rintro ⟨k,_,h⟩
    obtain ⟨hi,hit,hm,ha⟩ := (mem_level (by positivity)).mp h
    exact ⟨hi,hit,k,hm,ha⟩
  · rintro ⟨hi,hit,k,hm,ha⟩
    have hk : 2^k ≤ t := (Nat.le_of_dvd hi hm).trans hit
    exact ⟨k, mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) hk)),
      (mem_level (by positivity)).mpr ⟨hi,hit,hm,ha⟩⟩

theorem alive_schedule : Schedule alive := by
  refine ⟨fun t i hi => ?_, fun t ht => ?_, fun t i hi => ?_⟩
  · exact mem_Icc.mpr ⟨(mem_alive.mp hi).1,(mem_alive.mp hi).2.1⟩
  · exact mem_alive.mpr ⟨ht,le_rfl,0,by simp,by omega⟩
  · obtain ⟨hne,hi'⟩ := mem_erase.mp hi
    obtain ⟨hi,hit,k,hm,ha⟩ := mem_alive.mp hi'
    exact mem_alive.mpr ⟨hi,by omega,k,hm,by omega⟩

/-- The number of active base learners, including the newest one. -/
theorem alive_card (t : ℕ) : (alive t).card ≤ 6 * (Nat.log 2 t + 1) := by
  unfold alive
  rw [mul_comm]
  refine (card_biUnion_le_card_mul _ _ 6 ?_).trans_eq (by rw [card_range])
  intro k _
  exact (card_filter_le _ _).trans (card_image_le.trans (card_range _).le)

/-- Theorem 10.7 in the per-round cost model. Charge each active learner
its update and the arithmetic for its weight. -/
theorem flh2_work {t T V : ℕ} (ht : t ≤ T) {cost : ℕ → ℕ}
    (hc : ∀ i ∈ alive t, cost i ≤ V) :
    ∑ i ∈ alive t, cost i ≤ 6 * (Nat.log 2 T + 1) * V := by
  have hcard := (alive_card t).trans (Nat.mul_le_mul_left 6
    (Nat.add_le_add_right (Nat.log_mono_right ht) 1))
  calc
    _ ≤ ∑ _i ∈ alive t, V := sum_le_sum hc
    _ = (alive t).card * V := by rw [sum_const, Nat.nsmul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right V hcard

/-- Every interval ending now has a surviving expert in its first half. -/
theorem alive_cover {r t : ℕ} (hr : 1 ≤ r) (hrt : r ≤ t) :
    ∃ i ∈ alive t, r ≤ i ∧ 2 * (i-r) ≤ t-r := by
  by_cases h : t-r < 2
  · exact ⟨r, mem_alive.mpr ⟨hr,hrt,0,by simp,by omega⟩, le_rfl, by omega⟩
  let k := Nat.log 2 ((t-r)/2)
  let d := 2^k
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ (t-r)/2 := Nat.pow_log_le_self _ (by omega)
  have hlt : (t-r)/2 < d*2 := by
    simpa only [pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) ((t-r)/2)
  let i := ((r-1)/d + 1)*d
  have hi : r ≤ i := by
    have he : r-1 < i := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self ((r-1)/d))
    omega
  have hi' : i ≤ r-1+d := by
    unfold i
    rw [add_mul, one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have hage : t ≤ i + 4*d + 1 := by omega
  exact ⟨i, mem_alive.mpr ⟨by omega,by omega,k,dvd_mul_left _ _,hage⟩, hi, by omega⟩

/-- Lemma 10.10. All intervals shorter than 2^(q+1) have the
same bound qM. The initial level q = 1 covers up to three rounds
because even the shortest lifetime exceeds two. -/
theorem cover_level {s r q : ℕ} {a : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hr : 1 ≤ r) (hrs : r ≤ s) (hq : 1 ≤ q) (hlen : s+1-r < 2^(q+1))
    (h : ∀ i j, r ≤ i → i ≤ j → j ≤ s → i ∈ alive j →
      ∑ t ∈ Ico i (j+1), a t ≤ M) :
    ∑ t ∈ Ico r (s+1), a t ≤ q*M := by
  suffices hh : ∀ k j : ℕ, j ≤ s+1 → r ≤ j → j-r < 2^(k+1+1) →
      ∑ t ∈ Ico r j, a t ≤ ((k+1 : ℕ) : ℝ)*M by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
    exact hh k (s+1) le_rfl (by omega) hlen
  intro k
  induction k with
  | zero =>
    intro j hj hrj hk
    norm_num at hk
    by_cases he : j = r
    · rw [he, Ico_self, sum_empty]
      positivity
    have hi : r ∈ alive (j-1) :=
      mem_alive.mpr ⟨hr,by omega,0,by simp,by norm_num; omega⟩
    have hb := h r (j-1) le_rfl (by omega) (by omega) hi
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hb
    simpa using hb
  | succ k ih =>
    intro j hj hrj hk
    by_cases he : j = r
    · rw [he, Ico_self, sum_empty]
      positivity
    obtain ⟨i,hi,hri,hhalf⟩ := alive_cover hr (show r ≤ j-1 by omega)
    have hij := (mem_alive.mp hi).2.1
    simp only [pow_succ] at hk
    have hp := ih i (by omega) hri (by simp only [pow_succ]; omega)
    have hq := h i (j-1) hri hij (by omega) hi
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hq
    rw [← sum_Ico_consecutive a hri (by omega : i ≤ j), Nat.cast_succ, add_mul, one_mul]
    exact add_le_add hp hq

/-- A bound stated just in terms of the interval length, including
a singleton. The level bound is sharper for lengths of at least two. -/
theorem cover_bound {s r : ℕ} {a : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hr : 1 ≤ r) (hrs : r ≤ s)
    (h : ∀ i j, r ≤ i → i ≤ j → j ≤ s → i ∈ alive j →
      ∑ t ∈ Ico i (j+1), a t ≤ M) :
    ∑ t ∈ Ico r (s+1), a t ≤ ((Nat.log 2 (s+1-r) : ℝ) + 1) * M := by
  have hlen : s+1-r < 2^(Nat.log 2 (s+1-r)+1+1) := by
    have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (s+1-r)
    rw [pow_succ]
    omega
  simpa only [Nat.cast_succ] using
    cover_level hM hr hrs (Nat.succ_pos _) hlen h

end LeanOCO.Chapter10

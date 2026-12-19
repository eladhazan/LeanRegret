module

public import LeanOCO.Basic

/-!
# Farkas' alternative by elimination

A nonnegative solution of Ax ≥ b exists unless a nonnegative combination
of the rows gives 0 ≥ d for some d > 0. We eliminate one variable at a
time. Each positive coefficient gives a lower bound, which we compare
against all the upper bounds before reinserting that variable.
-/

@[expose] public section

namespace LeanOCO.Chapter08.LP

open Finset

universe u v
variable {I : Type u} {J : Type v}

/-- Choose a single nonnegative coordinate satisfying all residual constraints.
The second hypothesis compares every lower bound with every upper bound. -/
private theorem extend_coord [Fintype I] (a b : I → ℝ)
    (hz : ∀ i, a i ≤ 0 → b i ≤ 0)
    (hp : ∀ i j, 0 < a i → a j < 0 → -a j * b i + a i * b j ≤ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ i, b i ≤ a i * t := by
  classical
  by_cases h : ∃ i, 0 < b i
  · obtain ⟨i,hi⟩ := h
    let s := univ.filter (fun j => 0 < b j)
    obtain ⟨k,hk,hmax⟩ := exists_max_image s (fun j => b j / a j)
      ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    have ha (j : I) (hj : 0 < b j) : 0 < a j := lt_of_not_ge fun h' => hj.not_ge (hz j h')
    have hb := (mem_filter.mp hk).2
    have ht := div_pos hb (ha k hb)
    refine ⟨_, ht.le, fun j => ?_⟩
    rcases lt_or_ge (a j) 0 with hj | hj
    · rw [← mul_div_assoc, le_div_iff₀ (ha k hb)]
      linarith only [hp k j (ha k hb) hj]
    by_cases hj' : 0 < b j
    · rw [mul_comm, ← div_le_iff₀ (ha j hj')]
      exact hmax j (mem_filter.mpr ⟨mem_univ _,hj'⟩)
    exact (le_of_not_gt hj').trans (mul_nonneg hj ht.le)
  · push Not at h
    exact ⟨0, le_rfl, fun i => by simpa using h i⟩

/-- All constraints left after eliminating the coordinate with column a.
An inactive index contributes a harmless zero row. -/
private noncomputable def combine (a : I → ℝ) (q : I ⊕ I × I) (k : I) : ℝ := by
  classical
  exact match q with
    | .inl i => if a i ≤ 0 then (if i = k then 1 else 0) else 0
    | .inr (i,j) => if 0 < a i ∧ a j < 0 then
        (-a j) * (if i = k then 1 else 0) + a i * (if j = k then 1 else 0) else 0

private theorem combine_nonneg (a : I → ℝ) (q : I ⊕ I × I) (k : I) :
    0 ≤ combine a q k := by
  classical
  rcases q with i | ⟨i,j⟩
  · simp only [combine]
    split_ifs <;> norm_num
  · simp only [combine]
    split
    · next h =>
        have hi := h.1
        have hj := neg_pos.mpr h.2
        split_ifs <;> simp <;> linarith
    · exact le_rfl

variable [Fintype I]

private theorem combine_single (a b : I → ℝ) {i : I} (h : a i ≤ 0) :
    (∑ k, combine a (.inl i) k * b k) = b i := by
  classical
  simp [combine, h]

private theorem combine_pair (a b : I → ℝ) {i j : I} (h : 0 < a i ∧ a j < 0) :
    (∑ k, combine a (.inr (i,j)) k * b k) = -a j * b i + a i * b j := by
  classical
  simp [combine, h, add_mul, sum_add_distrib]

private theorem combine_column (a : I → ℝ) (q : I ⊕ I × I) :
    (∑ k, combine a q k * a k) ≤ 0 := by
  classical
  rcases q with i | ⟨i,j⟩
  · by_cases h : a i ≤ 0
    · rwa [combine_single a a h]
    simp [combine,h]
  · by_cases h : 0 < a i ∧ a j < 0
    · rw [combine_pair a a h]
      linarith
    simp [combine,h]

private theorem lift_combination {Q : Type*} [Fintype Q] (w : Q → I → ℝ) (u : Q → ℝ)
    (f : I → ℝ) :
    (∑ i, (∑ q, u q * w q i) * f i) = ∑ q, u q * ∑ i, w q i * f i := by
  simp only [sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

private theorem solve (S : Finset J) (A : I → J → ℝ) (b : I → ℝ)
    (h : ∀ y : I → ℝ, (∀ i, 0 ≤ y i) → (∀ j ∈ S, ∑ i, y i * A i j ≤ 0) →
      ∑ i, y i * b i ≤ 0) :
    ∃ x : J → ℝ, (∀ j, 0 ≤ x j) ∧ ∀ i, b i ≤ ∑ j ∈ S, A i j * x j := by
  classical
  induction S using Finset.induction_on generalizing I with
  | empty =>
    refine ⟨fun _ => 0, fun _ => le_rfl, fun i => ?_⟩
    have hi := h (fun k => if i = k then 1 else 0)
      (fun _ => by split <;> norm_num) (by simp)
    simpa using hi
  | @insert k S hk ih =>
    let a := fun i => A i k
    let Y := combine a
    let A' := fun q j => ∑ i, Y q i * A i j
    let b' := fun q => ∑ i, Y q i * b i
    have h' (z : I ⊕ I × I → ℝ) (hz : ∀ q, 0 ≤ z q)
        (hc : ∀ j ∈ S, ∑ q, z q * A' q j ≤ 0) : ∑ q, z q * b' q ≤ 0 := by
      unfold b'
      rw [← lift_combination Y z b]
      refine h _ (fun i => sum_nonneg fun q _ =>
        mul_nonneg (hz q) (combine_nonneg a q i)) ?_
      intro j hj
      rw [lift_combination Y z (fun i => A i j)]
      rcases mem_insert.mp hj with rfl | hj'
      · exact sum_nonpos fun q _ => mul_nonpos_of_nonneg_of_nonpos (hz q) (combine_column _ _)
      · exact hc j hj'
    obtain ⟨x,hx,hb⟩ := ih A' b' h'
    let r := fun i => b i - ∑ j ∈ S, A i j * x j
    have hr (q : I ⊕ I × I) : ∑ i, Y q i * r i ≤ 0 := by
      unfold r
      simp only [mul_sub, sum_sub_distrib, mul_sum]
      rw [sum_comm (s := univ) (t := S), sub_nonpos]
      simpa only [A', b', sum_mul, mul_assoc] using hb q
    obtain ⟨t,ht,ht'⟩ := extend_coord a r
      (fun i hi => (combine_single a r hi).symm.trans_le (hr (.inl i)))
      (fun i j hi hj => (combine_pair a r ⟨hi,hj⟩).symm.trans_le (hr (.inr (i,j))))
    refine ⟨Function.update x k t, fun j => ?_, fun i => ?_⟩
    · by_cases hj : j = k
      · simpa [hj]
      simpa [hj] using hx j
    · rw [sum_insert hk, Function.update_self]
      have he : (∑ j ∈ S, A i j * Function.update x k t j) = ∑ j ∈ S, A i j * x j := by
        refine sum_congr rfl fun j hj => ?_
        rw [Function.update_of_ne (show j ≠ k by rintro rfl; contradiction)]
      rw [he]
      exact sub_le_iff_le_add.mp (ht' i)

variable [Fintype J]

/-- Farkas' alternative for a finite system with nonnegative variables. -/
theorem farkas (A : I → J → ℝ) (b : I → ℝ) :
    (∃ x : J → ℝ, (∀ j, 0 ≤ x j) ∧ ∀ i, b i ≤ ∑ j, A i j * x j) ∨
    (∃ y : I → ℝ, (∀ i, 0 ≤ y i) ∧ (∀ j, ∑ i, y i * A i j ≤ 0) ∧ 0 < ∑ i, y i * b i) := by
  by_cases h : ∀ y : I → ℝ, (∀ i, 0 ≤ y i) → (∀ j, ∑ i, y i * A i j ≤ 0) →
      ∑ i, y i * b i ≤ 0
  · exact .inl (solve univ A b (fun y hy hc => h y hy fun j => hc j (mem_univ _)))
  push Not at h
  exact .inr h

end LeanOCO.Chapter08.LP

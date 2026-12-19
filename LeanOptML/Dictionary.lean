module

public import LeanOptML.Fourier
public import LeanOptML.Harmonica
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# Size of the dictionary and the search after truncation

For the fit in (11.4), count all monomials of degree at most d, including
the constant term. After truncation, search only the coordinates used by
the retained terms. In the cube representation, omitting a coordinate
from the set of negative signs fixes its value to +1.
-/

@[expose] public section

namespace LeanOptML.Chapter11

open Finset

variable {n d k : ℕ} {K : Finset (Terms n d)}

theorem terms_card (n d : ℕ) :
    Fintype.card (Terms n d) = ∑ j ∈ range (d+1), n.choose j := by
  let B (j : ℕ) := powersetCard j (univ : Finset (Fin n))
  have partition : (univ.filter (fun S : Cube n => S.card ≤ d)) =
      (range (d+1)).biUnion B := by
    ext S
    constructor
    · intro h
      exact mem_biUnion.mpr ⟨S.card, mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp h).2),
        mem_powersetCard.mpr ⟨subset_univ S, rfl⟩⟩
    · intro h
      obtain ⟨j, hj, hS⟩ := mem_biUnion.mp h
      exact mem_filter.mpr ⟨mem_univ S,
        (mem_powersetCard.mp hS).2.le.trans (Nat.le_of_lt_succ (mem_range.mp hj))⟩
  have disj : (↑(range (d+1)) : Set ℕ).PairwiseDisjoint B := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro S hi hj
    exact hij ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)
  unfold Terms
  rw [Fintype.card_subtype, partition, card_biUnion disj]
  simp only [B, card_powersetCard, card_univ, Fintype.card_fin]

theorem terms_card_le (hn : 0 < n) (d : ℕ) :
    Fintype.card (Terms n d) ≤ (d+1) * n^d := by
  rw [terms_card]
  calc
    _ ≤ ∑ _j ∈ range (d+1), n^d := by
      apply sum_le_sum
      intro j hj
      exact (Nat.choose_le_pow n j).trans
        (Nat.pow_le_pow_right hn (Nat.le_of_lt_succ (mem_range.mp hj)))
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]

def activeCoordinates (K : Finset (Terms n d)) : Cube n := K.biUnion fun S => S.val

theorem active_card (hK : K.card ≤ k) : (activeCoordinates K).card ≤ k*d := by
  calc
    _ ≤ ∑ S ∈ K, S.val.card := card_biUnion_le
    _ ≤ ∑ _S ∈ K, d := sum_le_sum fun S _ => S.property
    _ ≤ k*d := by
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right d hK

theorem search_card (hK : K.card ≤ k) :
    (activeCoordinates K).powerset.card ≤ 2^(k*d) := by
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (active_card hK)

/-- Changing the unused coordinates cannot change the fitted objective. -/
theorem truncated_invariant (z : Terms n d → ℝ) {x y : Cube n}
    (h : ∀ i ∈ activeCoordinates K, i ∈ x ↔ i ∈ y) :
    predict (fun S : Terms n d => walsh x S.val) (truncate K z) =
      predict (fun S : Terms n d => walsh y S.val) (truncate K z) := by
  unfold predict
  apply sum_congr rfl
  intro S _
  by_cases hs : S ∈ K
  · have hw : walsh x S.val = walsh y S.val := by
      apply prod_congr rfl
      intro i hi
      have hh := h i (mem_biUnion.mpr ⟨S, hs, hi⟩)
      simp only [signAt, hh]
    exact congrArg (fun c : ℝ => c * truncate K z S) hw
  · simp [truncate, hs]

/-- A minimizer found by exhaustive search on the active coordinates is a
global minimizer of the truncated polynomial over the whole cube. -/
theorem restricted_minimizer {x : Cube n} {z : Terms n d → ℝ}
    (h : ∀ y ∈ (activeCoordinates K).powerset,
      predict (fun S : Terms n d => walsh x S.val) (truncate K z) ≤
        predict (fun S : Terms n d => walsh y S.val) (truncate K z)) (y : Cube n) :
    predict (fun S : Terms n d => walsh x S.val) (truncate K z) ≤
      predict (fun S : Terms n d => walsh y S.val) (truncate K z) := by
  refine (h (y ∩ activeCoordinates K) (mem_powerset.mpr inter_subset_right)).trans_eq ?_
  apply truncated_invariant
  intro i hi
  simp only [mem_inter, hi, and_true]

end LeanOptML.Chapter11

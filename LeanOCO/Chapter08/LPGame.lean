module

public import LeanOCO.Chapter08.Duality
public import LeanOCO.Chapter08.Minimax

/-!
# Chapter 8, Exercise 3. Encoding an LP and its dual as a game

The strategy blocks are (y,x,s). The expected losses of the pure rows
are Ax − sb, sc − Aᵀy, and bᵀy − cᵀx. Positive s permits division by s.
When s = 0, the first two blocks give only homogeneous inequalities.
An arbitrary equilibrium therefore need not decode to an LP solution.
-/

@[expose] public section

namespace LeanOCO.Chapter08

open Finset LeanOCO.Chapter05

variable {I J : Type*} {A : I → J → ℝ} {b : I → ℝ} {c : J → ℝ}

/-- The skew-symmetric game, with one extra action for the scale. -/
def lpGame (A : I → J → ℝ) (b : I → ℝ) (c : J → ℝ) :
    (I ⊕ J ⊕ Unit) → (I ⊕ J ⊕ Unit) → ℝ
  | .inl _, .inl _ => 0
  | .inl i, .inr (.inl j) => A i j
  | .inl i, .inr (.inr _) => -b i
  | .inr (.inl j), .inl i => -A i j
  | .inr (.inl _), .inr (.inl _) => 0
  | .inr (.inl j), .inr (.inr _) => c j
  | .inr (.inr _), .inl i => b i
  | .inr (.inr _), .inr (.inl j) => -c j
  | .inr (.inr _), .inr (.inr _) => 0

theorem lpGame_skew (A : I → J → ℝ) (b : I → ℝ) (c : J → ℝ)
    (i j : I ⊕ J ⊕ Unit) : lpGame A b c i j = -lpGame A b c j i := by
  rcases i with i | j' | u <;> rcases j with i' | j | u' <;> simp [lpGame]

variable [Fintype I] [Fintype J]

private theorem lpGame_rows (w : I ⊕ J ⊕ Unit → ℝ) (hw : w (.inr (.inr ())) = 1) :
    (∀ i, 0 ≤ rowCost (lpGame A b c) w i) ↔
      (∀ i, b i ≤ ∑ j, A i j * w (.inr (.inl j))) ∧
      (∀ j, (∑ i, w (.inl i) * A i j) ≤ c j) ∧
      (∑ j, c j * w (.inr (.inl j))) ≤ ∑ i, w (.inl i) * b i := by
  have hp (i : I) : rowCost (lpGame A b c) w (.inl i) =
      (∑ j, A i j * w (.inr (.inl j))) - b i := by
    simp [rowCost, Fintype.sum_sum_type, lpGame, hw, sub_eq_add_neg, mul_comm]
  have hd (j : J) : rowCost (lpGame A b c) w (.inr (.inl j)) =
      c j - ∑ i, w (.inl i) * A i j := by
    simp [rowCost, Fintype.sum_sum_type, lpGame, hw, mul_neg, sum_neg_distrib, sub_eq_add_neg, add_comm]
  have hg : rowCost (lpGame A b c) w (.inr (.inr ())) =
      (∑ i, w (.inl i) * b i) - ∑ j, c j * w (.inr (.inl j)) := by
    simp [rowCost, Fintype.sum_sum_type, lpGame, sum_neg_distrib, sub_eq_add_neg, mul_comm]
  constructor
  · intro h
    exact ⟨fun i => sub_nonneg.mp ((h _).trans_eq (hp i)),
      fun j => sub_nonneg.mp ((h _).trans_eq (hd j)), sub_nonneg.mp ((h _).trans_eq hg)⟩
  · rintro ⟨h₁,h₂,h₃⟩ (i | j | ⟨⟩)
    · rw [hp, sub_nonneg]; exact h₁ i
    · rw [hd, sub_nonneg]; exact h₂ j
    · rw [hg, sub_nonneg]; exact h₃

private theorem scale_rowCost {K : Type*} [Fintype K] (M : K → K → ℝ)
    (w : K → ℝ) (s : ℝ) (i : K) :
    rowCost M (fun j => w j / s) i = rowCost M w i / s := by
  simp only [rowCost, div_mul_eq_mul_div, sum_div]

/-- A positive-scale saddle point exists exactly when there are feasible
primal and dual witnesses with matching objective values. The proof uses
only weak duality, not strong duality. -/
theorem lpGame_iff_optimal (A : I → J → ℝ) (b : I → ℝ) (c : J → ℝ) :
    (∃ z, Saddle (lpGame A b c) z z 0 ∧ 0 < z (.inr (.inr ()))) ↔
    ∃ x y, LP.Primal A b x ∧ LP.Dual A c y ∧
      (∑ j, c j * x j) = ∑ i, y i * b i := by
  constructor
  · rintro ⟨z,hz,hs⟩
    let s := z (.inr (.inr ()))
    let w := fun i => z i / s
    have hw : w (.inr (.inr ())) = 1 := div_self hs.ne'
    have h : ∀ i, 0 ≤ rowCost (lpGame A b c) w i := by
      intro i
      unfold w
      rw [scale_rowCost]
      exact div_nonneg (against_rows.mpr hz.2.2.2 i) hs.le
    obtain ⟨hp,hd,hg⟩ := (lpGame_rows (A := A) (b := b) (c := c) w hw).mp h
    have hx : LP.Primal A b (fun j => w (.inr (.inl j))) :=
      ⟨fun j => div_nonneg (hz.1.1 _) hs.le, hp⟩
    have hy : LP.Dual A c (fun i => w (.inl i)) :=
      ⟨fun i => div_nonneg (hz.1.1 _) hs.le, hd⟩
    exact ⟨_,_,hx,hy,le_antisymm hg (LP.weak_duality hx hy)⟩
  · rintro ⟨x,y,hx,hy,he⟩
    let w : I ⊕ J ⊕ Unit → ℝ := Sum.elim y (Sum.elim x (fun _ => 1))
    have hw : ∀ i, 0 ≤ w i := by
      rintro (i | j | ⟨⟩)
      · exact hy.1 i
      · exact hx.1 j
      · exact zero_le_one
    let s := ∑ i, w i
    have hs : 0 < s := lt_of_lt_of_le (show 0 < w (.inr (.inr ())) from zero_lt_one)
      (single_le_sum (fun i _ => hw i) (mem_univ _))
    let z := fun i => w i / s
    have hz : InSimplex z := by
      refine ⟨fun i => div_nonneg (hw i) hs.le, ?_⟩
      unfold z
      rw [← sum_div]
      exact div_self hs.ne'
    have hr : ∀ i, 0 ≤ rowCost (lpGame A b c) z i := by
      intro i
      unfold z
      rw [scale_rowCost]
      exact div_nonneg (((lpGame_rows (A := A) (b := b) (c := c) w rfl).mpr ⟨hx.2,hy.2,he.le⟩) i) hs.le
    refine ⟨z, ⟨hz,hz,against_columns.mp ?_,against_rows.mp hr⟩, div_pos zero_lt_one hs⟩
    intro j
    have hh : colCost (lpGame A b c) z j = -rowCost (lpGame A b c) z j := by
      rw [colCost, rowCost, ← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by rw [lpGame_skew A b c i j, mul_neg]
    rw [hh]
    exact neg_nonpos.mpr (hr j)

end LeanOCO.Chapter08

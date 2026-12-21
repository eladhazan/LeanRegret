module

public import LeanOCO.OracleRegret.FTPL

/-!
# Implementing a linear perturbation with coordinate examples
-/

@[expose] public section

namespace LeanOCO.OracleRegret

open Finset
open scoped RealInnerProductSpace

variable {d t : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Keep the past examples and select one of the two available costs per coordinate. -/
noncomputable def augmentedCost (f : ℕ → E → ℝ) (z : E) : Fin t ⊕ Fin d → E → ℝ :=
  Sum.elim (fun i => f i.val) (fun k x => if 0 ≤ z k then 1 - x k else x k)

theorem augmentedCost_mem {f : ℕ → E → ℝ} {x : E} (hx : x ∈ cube d)
    (hf : ∀ i < t, f i x ∈ Set.Icc (0 : ℝ) 1) (z : E) (i : Fin t ⊕ Fin d) :
    augmentedCost f z i x ∈ Set.Icc (0 : ℝ) 1 := by
  cases i with
  | inl i => exact hf i.val i.isLt
  | inr k =>
    obtain ⟨b, rfl⟩ := hx
    cases hb : b k <;> by_cases h : 0 ≤ z k <;> simp [augmentedCost, vertex, hb, h]

private theorem coordinate_shift (z x : E) :
    (∑ k, |z k| * (if 0 ≤ z k then 1 - x k else x k)) =
      (∑ k, max (z k) 0) - ⟪z, x⟫ := by
  rw [PiLp.inner_apply, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [Real.inner_apply]
  by_cases h : 0 ≤ z k
  · rw [ite_eq_left h, abs_of_nonneg h, max_eq_left h]
    ring
  · rw [ite_eq_right h, abs_of_neg (not_le.mp h), max_eq_right (not_le.mp h).le]
    ring

/-- Exercise 14.1. Either all choices tie or a single probability distribution
over the t past examples and at most d extra examples preserves every comparison. -/
theorem coordinate_query (f : ℕ → E → ℝ) (t : ℕ) (z : E) :
    (∀ x y, past f t x - ⟪z, x⟫ = past f t y - ⟪z, y⟫) ∨
      ∃ q : Fin t ⊕ Fin d → ℝ, (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = 1 ∧
        ∀ x y, (∑ i, q i * augmentedCost f z i x) ≤ (∑ i, q i * augmentedCost f z i y) ↔
          past f t x - ⟪z, x⟫ ≤ past f t y - ⟪z, y⟫ := by
  let w : Fin t ⊕ Fin d → ℝ := Sum.elim (fun _ => 1) (fun k => |z k|)
  have hw (i) : 0 ≤ w i := by cases i <;> simp [w]
  have shift (x : E) : (∑ i, w i * augmentedCost f z i x) =
      past f t x - ⟪z, x⟫ + ∑ k, max (z k) 0 := by
    simp only [Fintype.sum_sum_type, w, augmentedCost, Sum.elim_inl, Sum.elim_inr, one_mul,
      coordinate_shift, past, ← Fin.sum_univ_eq_sum_range]
    ring
  rcases (sum_nonneg (s := univ) fun i _ => hw i).eq_or_lt with h | h
  · left
    have hz (i) : w i = 0 := (sum_eq_zero_iff_of_nonneg fun j _ => hw j).mp h.symm i (mem_univ i)
    intro x y
    apply add_right_cancel (b := ∑ k, max (z k) 0)
    rw [← shift, ← shift]
    simp [hz]
  · right
    refine ⟨fun i => w i / ∑ j, w j, fun i => div_nonneg (hw i) h.le, ?_, ?_⟩
    · rw [← sum_div, div_self h.ne']
    · intro x y
      simp only [div_mul_eq_mul_div, ← sum_div, div_le_div_iff_of_pos_right h, shift,
        add_le_add_iff_right]

end LeanOCO.OracleRegret

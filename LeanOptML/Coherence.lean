module

public import LeanOptML.Azuma
public import Mathlib.Data.Fintype.EquivFin

/-!
# Uniform Fourier sampling in Theorem 11.6

Apply the finite Hoeffding estimate of Chapter 7 to products of distinct
columns. The sample space can be any nonempty finite set. Every word of
length T has equal probability, so samples are independent with replacement.
-/

@[expose] public section

namespace LeanOptML.Chapter11

open Finset
open scoped Classical

variable {Ω : Type*} {ι : Type*} [Fintype Ω] [Nonempty Ω] [Fintype ι] [Nonempty ι]
    {T k : ℕ}

private theorem dictionary_size (ι : Type*) [Fintype ι] [Nonempty ι] :
    1 < 20 * (Fintype.card ι : ℝ)^2 := by
  have hn : 1 ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card ι from Fintype.card_pos)
  nlinarith only [hn]

theorem sample_count_pos (hk : 0 < k)
    (hT : 128 * (k : ℝ)^2 * Real.log (20 * (Fintype.card ι : ℝ)^2) ≤ (T : ℝ)) :
    0 < T := by
  have hl := Real.log_pos (dictionary_size ι)
  have ht : 0 < (T : ℝ) := lt_of_lt_of_le (by positivity) hT
  exact_mod_cast ht

private theorem upper_tail (f : Ω → ℝ) (hz : ∑ a, f a = 0)
    (hb : ∀ a, |f a| ≤ 1) (ht : 0 < T) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hs : Real.sqrt (2 * Real.log (1 / p) / T) ≤ 1 / (8 * (k : ℝ))) :
    ((univ.filter (fun w : Fin T → Ω =>
      (T : ℝ) / (8 * (k : ℝ)) < ∑ t, f (w t))).card : ℝ) ≤
      p * Fintype.card (Fin T → Ω) := by
  let e := Fintype.equivFin Ω
  let E : (Fin T → Ω) ≃ (Fin T → Fin (Fintype.card Ω)) :=
    ⟨fun w t => e (w t), fun w t => e.symm (w t),
      fun w => funext fun t => e.symm_apply_apply (w t),
      fun w => funext fun t => e.apply_symm_apply (w t)⟩
  let _ : NeZero (Fintype.card Ω) := ⟨Fintype.card_pos.ne'⟩
  let bad (w : Fin T → Fin (Fintype.card Ω)) :=
    (T : ℝ) / (8 * (k : ℝ)) < ∑ t, f (e.symm (w t))
  have hz' : ∑ i, f (e.symm i) = 0 := (e.symm.sum_comp f).trans hz
  have hbad : ((univ.filter bad).card : ℝ) ≤
      p * Fintype.card (Fin T → Fin (Fintype.card Ω)) := by
    refine Chapter07.azuma (fun _ _ i => f (e.symm i)) (B := 1) ht (by norm_num)
      hp hp1 (fun _ _ _ _ _ => rfl) (fun _ _ _ => hz') (fun _ _ _ i => hb (e.symm i)) bad ?_
    intro w hw
    rw [one_mul]
    refine hs.trans ((le_div_iff₀ (by positivity : 0 < (T : ℝ))).mpr ?_)
    rw [div_mul_eq_mul_div, one_mul]
    exact le_of_lt hw
  rw [Fintype.card_congr E]
  refine le_trans ?_ hbad
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn E ?_ E.injective.injOn
  intro w hw
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  change (T : ℝ) / (8 * (k : ℝ)) < ∑ t, f (e.symm (e (w t)))
  simpa only [Equiv.symm_apply_apply] using (mem_filter.mp hw).2

/-- All sample Gram entries off the diagonal are at most T/(8k) in
absolute value, except on at most one tenth of the uniform sample space. -/
theorem coherence_probability [DecidableEq ι] (X : Ω → ι → ℝ)
    (hb : ∀ a i, |X a i| ≤ 1)
    (hz : ∀ i j, i ≠ j → ∑ a, X a i * X a j = 0)
    (hk : 0 < k)
    (hT : 128 * (k : ℝ)^2 * Real.log (20 * (Fintype.card ι : ℝ)^2) ≤ (T : ℝ)) :
    ((univ.filter (fun w : Fin T → Ω => ¬ ∀ i j : ι, i ≠ j →
      |∑ t : Fin T, X (w t) i * X (w t) j| ≤ (T : ℝ) / (8 * (k : ℝ)))).card : ℝ) ≤
        (1/10 : ℝ) * Fintype.card (Fin T → Ω) := by
  let p := 1 / (20 * (Fintype.card ι : ℝ)^2)
  have hn := dictionary_size ι
  have hn' : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hp : 0 < p := by unfold p; positivity
  have hp1 : p < 1 := (div_lt_one (by positivity)).mpr hn
  have ht := sample_count_pos (ι := ι) hk hT
  have hs : Real.sqrt (2 * Real.log (1 / p) / T) ≤ 1 / (8 * (k : ℝ)) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    unfold p
    simp only [one_div, inv_inv]
    field_simp
    linarith only [hT]
  let F (ij : ι × ι) (a : Ω) :=
    if ij.1 = ij.2 then (0 : ℝ) else X a ij.1 * X a ij.2
  let bad (f : Ω → ℝ) := univ.filter (fun w : Fin T → Ω =>
    (T : ℝ) / (8 * (k : ℝ)) < ∑ t, f (w t))
  let S (ij : ι × ι) := bad (F ij) ∪ bad (fun a => -F ij a)
  have pair (ij : ι × ι) : ((S ij).card : ℝ) ≤ 2 * p * Fintype.card (Fin T → Ω) := by
    have hz' : ∑ a, F ij a = 0 := by
      by_cases h : ij.1 = ij.2
      · simp [F, h]
      · simpa only [F, ite_eq_right h] using hz ij.1 ij.2 h
    have hb' (a) : |F ij a| ≤ 1 := by
      unfold F
      split
      · simp
      · rw [abs_mul]
        exact (mul_le_mul (hb a _) (hb a _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hu := upper_tail (F ij) hz' hb' ht hp hp1 hs
    have hd := upper_tail (fun a => -F ij a) (by rw [sum_neg_distrib, hz', neg_zero])
      (fun a => by rw [abs_neg]; exact hb' a) ht hp hp1 hs
    have hc : ((S ij).card : ℝ) ≤
        (((bad (F ij)).card + (bad (fun a => -F ij a)).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr (card_union_le _ _)
    rw [Nat.cast_add] at hc
    exact hc.trans ((add_le_add hu hd).trans_eq (by ring))
  have cover : (univ.filter (fun w : Fin T → Ω => ¬ ∀ i j : ι, i ≠ j →
      |∑ t : Fin T, X (w t) i * X (w t) j| ≤ (T : ℝ) / (8 * (k : ℝ)))) ⊆
        univ.biUnion S := by
    intro w hw
    by_contra h
    apply (mem_filter.mp hw).2
    intro i j hij
    have out : w ∉ S (i,j) := fun hmem => h (mem_biUnion.mpr ⟨(i,j), mem_univ _, hmem⟩)
    simp only [S, bad, F, ite_eq_right hij, mem_union, mem_filter, mem_univ, true_and,
      sum_neg_distrib, not_or, not_lt] at out
    exact abs_le.mpr ⟨by linarith only [out.2], out.1⟩
  refine (Nat.cast_le.mpr ((card_le_card cover).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum (fun ij _ => pair ij)).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod, Nat.cast_mul]
  unfold p
  field_simp
  ring

end LeanOptML.Chapter11

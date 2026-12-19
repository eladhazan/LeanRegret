module

public import LeanOCO.Chapter09.Law
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Generalization by sample compression

Hazan, *Introduction to Online Convex Optimization*, §9.3.
The decoder may use an ordered tuple of indices with repetitions.
We test the hypothesis only on indices outside the image of the tuple.
-/

@[expose] public section

namespace LeanOCO.Chapter09

open Finset Real
open scoped Classical

variable {Z H : Type*} [Fintype Z] {m k : ℕ}

/-- Definition 9.8 at one sample size. Every sample can be compressed
to k examples from which the decoder recovers a consistent predictor. -/
def Compresses (m : ℕ) (decode : (Fin k → Z) → H) (ok : H → Z → Prop) : Prop :=
  ∀ s : Fin m → Z, ∃ j : Fin k → Fin m, ∀ i, ok (decode (s ∘ j)) (s i)

private theorem atom_prob (p : Law Z) (z : Z) :
    p.prob (fun y => y = z) = p.mass z := by
  simp [Law.prob, Law.avg, ind]

private theorem pattern_prob (p : Law Z) (J : Fin m → Prop) [DecidablePred J]
    (b : Subtype J → Z) (test : Z → Prop) :
    (iid p m).prob (fun s => ∀ i, if h : J i then s i = b ⟨i,h⟩ else test (s i)) =
      (∏ i, p.mass (b i)) * p.prob test ^ Fintype.card {i // ¬ J i} := by
  let P := fun i z => if h : J i then z = b ⟨i,h⟩ else test z
  rw [iid_prob_all p P, ← Fintype.prod_subtype_mul_prod_subtype J]
  congr 1
  · apply prod_congr rfl
    intro i _
    simp [P, i.property, atom_prob]
  · rw [← card_univ, ← prod_const]
    apply prod_congr rfl
    intro i _
    simp [P, i.property]

private theorem compression_fixed_indices (p : Law Z)
    (decode : (Fin k → Z) → H) (ok : H → Z → Prop)
    {ε : ℝ} (hε : 0 ≤ ε) (j : Fin k → Fin m) :
    (iid p m).prob (fun s => (∀ i, ok (decode (s ∘ j)) (s i)) ∧
        ε < p.prob (fun z => ¬ ok (decode (s ∘ j)) z)) ≤
      exp (-(ε * (m-k : ℕ))) := by
  let J : Fin m → Prop := fun i => i ∈ Set.range j
  let : DecidablePred J := fun _ => Classical.propDecidable _
  let w := fun (b : Subtype J → Z) => decode (fun r => b ⟨j r, ⟨r,rfl⟩⟩)
  let P (b : Subtype J → Z) (s : Fin m → Z) :=
    (∀ i, if h : J i then s i = b ⟨i,h⟩ else ok (w b) (s i)) ∧
    ε < p.prob (fun z => ¬ ok (w b) z)
  have hc : m-k ≤ Fintype.card {i // ¬ J i} := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    exact Nat.sub_le_sub_left (by simpa only [Fintype.card_fin] using Fintype.card_range_le j) _
  let : Fintype (Subtype J) := Subtype.fintype J
  refine le_trans ((iid p m).prob_mono (Q := fun s => ∃ b, P b s) ?_)
    (((iid p m).union_bound P).trans ?_)
  · rintro s ⟨hs,hb⟩
    refine ⟨fun i => s i, ?_, hb⟩
    intro i
    split
    · rfl
    · exact hs i
  have hn : (∑ b : Subtype J → Z, ∏ i, p.mass (b i)) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Subtype J) z => p.mass z)]
    simp [p.total]
  suffices ∀ b, (iid p m).prob (P b) ≤
      (∏ i, p.mass (b i)) * exp (-(ε * (m-k : ℕ))) by
    refine (sum_le_sum (s := univ) (fun b _ => this b)).trans_eq ?_
    rw [← sum_mul, hn, one_mul]
  intro b
  have hp : 0 ≤ ∏ i, p.mass (b i) := prod_nonneg fun _ _ => p.nonneg _
  by_cases hb : ε < p.prob (fun z => ¬ ok (w b) z)
  · refine (Law.prob_mono _ (fun s hs => (show P b s from hs).1)).trans ?_
    refine (pattern_prob p J b (ok (w b))).le.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hp
    rw [Law.prob_not] at hb
    have h : p.prob (ok (w b)) ≤ exp (-ε) := by
      linarith only [hb, add_one_le_exp (-ε)]
    refine (pow_le_pow_left₀ (p.prob_nonneg _) h _).trans ?_
    rw [← exp_nat_mul, exp_le_exp, mul_neg, mul_comm, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) hε
  · have hz : (iid p m).prob (P b) = 0 := by
      simp only [P, hb, and_false]
      simp [Law.prob, ind]
    rw [hz]
    exact mul_nonneg hp (exp_pos _).le

/-- Uniformly over every consistent choice of indices, including
adaptive tuples and repeated examples. -/
theorem compression_tail (p : Law Z) (decode : (Fin k → Z) → H)
    (ok : H → Z → Prop) {ε : ℝ} (hε : 0 ≤ ε) :
    (iid p m).prob (fun s => ∃ j : Fin k → Fin m,
      (∀ i, ok (decode (s ∘ j)) (s i)) ∧
        ε < p.prob (fun z => ¬ ok (decode (s ∘ j)) z)) ≤
      (m : ℝ)^k * exp (-(ε * (m-k : ℕ))) := by
  refine ((iid p m).union_bound (fun (j : Fin k → Fin m) s =>
    (∀ i, ok (decode (s ∘ j)) (s i)) ∧
      ε < p.prob (fun z => ¬ ok (decode (s ∘ j)) z))).trans ?_
  refine (sum_le_sum (fun j _ => compression_fixed_indices p decode ok hε j)).trans_eq ?_
  simp [sum_const, nsmul_eq_mul]

/-- Solving the tail inequality explicitly. -/
theorem compression_confidence (p : Law Z) (decode : (Fin k → Z) → H)
    (ok : H → Z → Prop) (hm : k < m) {δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 ≤ ε) (he : k * log m + log (1/δ) ≤ ε * (m-k : ℕ)) :
    (iid p m).prob (fun s => ∃ j : Fin k → Fin m,
      (∀ i, ok (decode (s ∘ j)) (s i)) ∧
        ε < p.prob (fun z => ¬ ok (decode (s ∘ j)) z)) ≤ δ := by
  refine (compression_tail p decode ok hε).trans ?_
  have hmp : 0 < m := Nat.zero_lt_of_lt hm
  rw [← exp_log (by positivity : 0 < (m : ℝ)^k), log_pow, ← exp_add,
    ← exp_log hδ, exp_le_exp]
  rw [one_div, log_inv] at he
  linarith

/-- Theorem 9.9 with its stated constant, for positive compression
size. The guarantee holds simultaneously for all consistent decodings. -/
theorem compression_book (p : Law Z) (decode : (Fin k → Z) → H)
    (ok : H → Z → Prop) (hk : 0 < k) (hm : k < m)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    (iid p m).prob (fun s => ∃ j : Fin k → Fin m,
      (∀ i, ok (decode (s ∘ j)) (s i)) ∧
        8 * k * log (m / δ) / m < p.prob (fun z => ¬ ok (decode (s ∘ j)) z)) ≤ δ := by
  have hmp : 0 < m := Nat.zero_lt_of_lt hm
  have h2 : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hl : 1/2 ≤ log (m / δ) := by
    have ha := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [log_inv] at ha
    have hb : (2 : ℝ) ≤ m / δ := (le_div_iff₀ hδ).2 (by linarith)
    linarith only [ha, log_le_log (by norm_num : (0 : ℝ) < 2) hb]
  let ε := 8 * k * log (m / δ) / m
  have he : ε * m = 8 * k * log (m / δ) := div_mul_cancel₀ _ (by positivity)
  by_cases hl' : 1 ≤ ε
  · have hz : ∀ s : Fin m → Z, ¬∃ j : Fin k → Fin m,
        (∀ i, ok (decode (s ∘ j)) (s i)) ∧
        ε < p.prob (fun z => ¬ ok (decode (s ∘ j)) z) := by
      rintro s ⟨j,_,hj⟩
      exact (not_lt.mpr ((p.prob_le_one _).trans hl')) hj
    have h := (iid p m).prob_mono (P := fun s => ∃ j : Fin k → Fin m,
        (∀ i, ok (decode (s ∘ j)) (s i)) ∧
        ε < p.prob (fun z => ¬ ok (decode (s ∘ j)) z))
      (Q := fun _ => False) (fun s => hz s)
    refine h.trans ?_
    simpa [Law.prob, ind] using hδ.le
  have hn : 0 ≤ log (m / δ) := by linarith
  have hε : 0 ≤ ε := by unfold ε; positivity
  apply compression_confidence p decode ok hm hδ hε
  have h4 : 4 * (k : ℝ) ≤ m := by
    linarith only [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (8 : ℝ)*k), he,
      mul_le_mul_of_nonneg_right (le_of_not_ge hl') (by positivity : (0 : ℝ) ≤ m)]
  have he' : ε * k ≤ ε * m / 2 := by
    have hm' : (k : ℝ) ≤ m / 2 := by linarith
    linarith only [mul_le_mul_of_nonneg_left hm' hε]
  have hlog : k * log m + log (1/δ) ≤ k * log (m / δ) := by
    rw [one_div, log_inv, log_div (by positivity) hδ.ne']
    linarith only [mul_le_mul_of_nonpos_right hk' (log_nonpos hδ.le hδ')]
  rw [Nat.cast_sub hm.le]
  linarith only [he, he', hlog, mul_nonneg (by positivity : (0 : ℝ) ≤ k) hn]

end LeanOCO.Chapter09

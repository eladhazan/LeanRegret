module

public import LeanOCO.Chapter10.FixedShare

/-!
# Tracking a comparator on k segments

Exercises 1 and 4 of Chapter 10. The cuts need not be equally spaced.
An expert may be used on successive segments, so there are at most
k − 1 switches. Only Fixed Share's choice of δ requires k in advance.
-/

@[expose] public section

namespace LeanOCO.Chapter10

open Finset Real LeanOCO.Chapter04

variable {T k : ℕ} {E ι : Type*} {K : Set E} {f : ℕ → E → ℝ}

/-- The first k successive half-open intervals partition rounds 1 through T. -/
structure Segments (T k : ℕ) where
  cut : ℕ → ℕ
  mono : StrictMono cut
  first : cut 0 = 1
  last : cut k = T+1

theorem Segments.bounds (P : Segments T k) {j : ℕ} (hj : j ∈ range k) :
    1 ≤ P.cut j ∧ P.cut j < P.cut (j+1) ∧ P.cut (j+1) ≤ T+1 :=
  ⟨P.first.ge.trans (P.mono.monotone (Nat.zero_le j)), P.mono (Nat.lt_succ_self j),
    (P.mono.monotone (show j+1 ≤ k from mem_range.mp hj)).trans P.last.le⟩

theorem Segments.total (P : Segments T k) (g : ℕ → ℝ) :
    (∑ j ∈ range k, ∑ t ∈ Ico (P.cut j) (P.cut (j+1)), g t) =
      ∑ t ∈ Ico 1 (T+1), g t := by
  have h (n : ℕ) : (∑ j ∈ range n, ∑ t ∈ Ico (P.cut j) (P.cut (j+1)), g t) =
      ∑ t ∈ Ico (P.cut 0) (P.cut n), g t := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, sum_Ico_consecutive g (P.mono.monotone (Nat.zero_le n))
        (P.mono (Nat.lt_succ_self n)).le]
  rw [h, P.first, P.last]

theorem Segments.lengths (P : Segments T k) :
    ∑ j ∈ range k, ((P.cut (j+1) - P.cut j : ℕ) : ℝ) = T := by
  simpa only [sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    using P.total (fun _ => 1)

/-- Exercise 1. Any adaptive regret bound B costs at most kB against
a comparator that is constant on each segment. -/
theorem AdaptiveLE.tracking {x : ℕ → E} {B : ℝ} (h : AdaptiveLE K f x T B)
    (P : Segments T k) (u : ℕ → E) (hu : ∀ j ∈ range k, u j ∈ K) :
    (∑ t ∈ Ico 1 (T+1), f t (x t)) -
      (∑ j ∈ range k, ∑ t ∈ Ico (P.cut j) (P.cut (j+1)), f t (u j)) ≤ k * B := by
  have bound (j : ℕ) (hj : j ∈ range k) :
      (∑ t ∈ Ico (P.cut j) (P.cut (j+1)), f t (x t)) -
        (∑ t ∈ Ico (P.cut j) (P.cut (j+1)), f t (u j)) ≤ B := by
    obtain ⟨hr,hrs,hs⟩ := P.bounds hj
    have hb := h (P.cut j) (P.cut (j+1)-1) hr (by omega) (by omega) (u j) (hu j hj)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ P.cut (j+1)), sum_sub_distrib] at hb
    exact hb
  have hb := sum_le_sum bound
  rw [sum_sub_distrib, P.total (fun t => f t (x t)), sum_const, card_range,
    nsmul_eq_mul] at hb
  exact hb

/-- Exercise 4. For δ = k/(2T) the switching penalty sums to k/α
over the entire horizon. The bound holds for every choice of cuts and experts. -/
theorem fixed_tracking [AddCommGroup E] [Module ℝ E] {S : Finset ι} {α : ℝ}
    {a : ℕ → ι → E} (hα : 0 < α) (hk : 1 ≤ k) (hkT : k ≤ T)
    (hf : ∀ t, 1 ≤ t → t ≤ T → ExpConcaveOn K α (f t))
    (ha : ∀ t, 1 ≤ t → t ≤ T → ∀ i ∈ S, a t i ∈ K)
    (P : Segments T k) (i : ℕ → ι) (hi : ∀ j ∈ range k, i j ∈ S) :
    (∑ t ∈ Ico 1 (T+1), f t (fixedPlay S ((k : ℝ) / (2*T)) α f a t)) -
      (∑ j ∈ range k, ∑ t ∈ Ico (P.cut j) (P.cut (j+1)), f t (a t (i j))) ≤
      ((k : ℝ) / α) * (log (2 * (S.card : ℝ) * T / k) + 1) := by
  let δ := (k : ℝ) / (2*T)
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k from hk)
  have hle : (k : ℝ) ≤ T := by exact_mod_cast hkT
  have ht : (0 : ℝ) < T := hk'.trans_le hle
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1/2 := by
    unfold δ
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hle]
  have bound (j : ℕ) (hj : j ∈ range k) :
      (∑ t ∈ Ico (P.cut j) (P.cut (j+1)), f t (fixedPlay S δ α f a t)) -
        (∑ t ∈ Ico (P.cut j) (P.cut (j+1)), f t (a t (i j))) ≤
        (log (S.card / δ) + 2 * δ * (P.cut (j+1) - P.cut j : ℕ)) / α := by
    obtain ⟨hr,hrs,hs⟩ := P.bounds hj
    have hb := fixed_interval (K := K) (a := a) (f := f) hα hδ hδ' hr (s := P.cut (j+1)-1) (by omega)
      (fun t ht => hf t (hr.trans (mem_Ico.mp ht).1) (by have := (mem_Ico.mp ht).2; omega))
      (fun t ht => ha t (hr.trans (mem_Ico.mp ht).1) (by have := (mem_Ico.mp ht).2; omega))
      (hi j hj)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ P.cut (j+1)), sum_sub_distrib] at hb
    exact hb
  have hb := sum_le_sum bound
  rw [sum_sub_distrib, P.total (fun t => f t (fixedPlay S δ α f a t)), ← sum_div,
    sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, P.lengths] at hb
  have hratio : (S.card : ℝ) / δ = 2 * (S.card : ℝ) * T / k := by
    unfold δ
    rw [div_div_eq_mul_div]
    ring
  have hcost : 2 * δ * T = k := by
    rw [mul_comm 2 δ, mul_assoc]
    exact div_mul_cancel₀ _ (by positivity : (2 : ℝ) * T ≠ 0)
  refine hb.trans_eq ?_
  rw [hratio, hcost]
  ring

end LeanOCO.Chapter10

module

public import LeanOCO.Chapter10.FixedShare

/-!
# Exercise 5. Fixed Share with no advance horizon

After round t mix the posterior with a uniform distribution at rate 1/(t+1).
Multiplying each mixed weight by its round number makes the new uniform
contribution exactly 1/N. The logarithm of this scaled weight telescopes.
-/

@[expose] public section

namespace LeanOCO.Chapter10

open Finset Real LeanOCO.Chapter04

variable {ι E : Type*} {S : Finset ι} {α : ℝ} {r s t : ℕ}

/-- Round one is uniform. Round zero is unused. -/
noncomputable def anytime (S : Finset ι) (α : ℝ) (l : ℕ → ι → ℝ) : ℕ → ι → ℝ
  | 0 => fun _ => 1 / S.card
  | 1 => fun _ => 1 / S.card
  | t+2 => share S (1 / (((t+1 : ℕ) : ℝ)+1))
      (posterior S α (anytime S α l (t+1)) (l (t+1)))

theorem anytime_succ (S : Finset ι) (α : ℝ) (l : ℕ → ι → ℝ) (ht : 1 ≤ t) :
    anytime S α l (t+1) =
      share S (1 / ((t:ℝ)+1)) (posterior S α (anytime S α l t) (l t)) := by
  cases t with
  | zero => omega
  | succ t => rw [anytime]

theorem anytime_weights (hne : S.Nonempty) (α : ℝ) (l : ℕ → ι → ℝ)
    (ht : 1 ≤ t) : Weights S (anytime S α l t) := by
  induction t, ht using Nat.le_induction with
  | base =>
    have hn : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hne
    rw [anytime]
    exact ⟨fun _ _ => by positivity, by rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hn.ne']⟩
  | succ t ht ih =>
    rw [anytime_succ _ _ _ ht]
    refine share_weights (ih.posterior _ _) (by positivity) ?_
    rw [div_le_iff₀ (by positivity)]
    rw [one_mul]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)

/-- The scaled mixed weight dominates both the scaled posterior and 1/N. -/
theorem anytime_scaled (S : Finset ι) (α : ℝ) (l : ℕ → ι → ℝ) (ht : 1 ≤ t) (i : ι) :
    ((t+1 : ℕ) : ℝ) * anytime S α l (t+1) i =
      t * posterior S α (anytime S α l t) (l t) i + 1 / S.card := by
  have h : ((t:ℝ)+1) * (1/((t:ℝ)+1)) = 1 := mul_div_cancel₀ _ (by positivity)
  rw [anytime_succ _ _ _ ht, share, Nat.cast_succ, mul_add, ← mul_assoc, mul_sub,
    mul_one, h, add_sub_cancel_right, ← mul_div_assoc, h]

theorem anytime_floor (α : ℝ) (l : ℕ → ι → ℝ) (ht : 1 ≤ t) {i : ι} (hi : i ∈ S) :
    1 / (S.card:ℝ) ≤ t * anytime S α l t i := by
  by_cases he : t = 1
  · subst t
    simp [anytime]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  have hk : 1 ≤ k := by omega
  rw [anytime_scaled _ _ _ hk]
  have hq := (anytime_weights ⟨i,hi⟩ α l hk).posterior α (l k)
  exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (hq.pos i hi).le)

variable [AddCommGroup E] [Module ℝ E] {K : Set E} {f : ℕ → E → ℝ} {a : ℕ → ι → E}

noncomputable def anytimePlay (S : Finset ι) (α : ℝ) (f : ℕ → E → ℝ)
    (a : ℕ → ι → E) (t : ℕ) : E :=
  mix S (anytime S α (fun t i => f t (a t i)) t) (a t)

theorem anytimePlay_mem (hne : S.Nonempty) (ht : 1 ≤ t) (hK : Convex ℝ K)
    (ha : ∀ i ∈ S, a t i ∈ K) : anytimePlay S α f a t ∈ K :=
  (anytime_weights hne α (fun t i => f t (a t i)) ht).mix_mem hK ha

/-- Exercise 5. The interval cost is at most log(N s)/α, where s is
the last round in the interval. The updates do not depend on s. -/
theorem anytime_interval (hα : 0 < α) (hr : 1 ≤ r) (hrs : r ≤ s)
    (hf : ∀ t, r ≤ t → t ≤ s → ExpConcaveOn K α (f t))
    (ha : ∀ t, r ≤ t → t ≤ s → ∀ i ∈ S, a t i ∈ K) {i : ι} (hi : i ∈ S) :
    ∑ t ∈ Ico r (s+1), (f t (anytimePlay S α f a t) - f t (a t i)) ≤
      log ((S.card:ℝ) * s) / α := by
  let l := fun t i => f t (a t i)
  let p := anytime S α l
  let P := fun t : ℕ => log ((t:ℝ) * p t i)
  let gap := fun t => f t (anytimePlay S α f a t) - f t (a t i)
  have hp (t : ℕ) (ht : 1 ≤ t) : Weights S (p t) := anytime_weights ⟨i,hi⟩ α l ht
  have hc (t : ℕ) (ht : t ∈ Ico r s) : α * gap t ≤ P (t+1) - P t := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp ht
    have h := hr.trans hl
    have ht' : (0 : ℝ) < t := by exact_mod_cast h
    let q := posterior S α (p t) (l t)
    have hq : Weights S q := (hp t h).posterior α (l t)
    have hh : log ((t:ℝ)*q i) ≤ P (t+1) := by
      apply log_le_log (mul_pos ht' (hq.pos i hi))
      change _ ≤ ((t+1 : ℕ) : ℝ) * anytime S α l (t+1) i
      rw [anytime_scaled _ _ _ h]
      exact le_add_of_nonneg_right (by positivity)
    rw [log_mul ht'.ne' (hq.pos i hi).ne'] at hh
    have he : P t = log t + log (p t i) := log_mul ht'.ne' ((hp t h).pos i hi).ne'
    have hw : α * gap t ≤ log (q i) - log (p t i) :=
      (hp t h).loss_step (hf t hl hu.le) (ha t hl hu.le) hi
    linarith only [hw,he,hh]
  have ht := sum_le_sum hc
  rw [← mul_sum, sum_Ico_sub P hrs] at ht
  have hs : 1 ≤ s := hr.trans hrs
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hn : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr (show S.Nonempty from ⟨i,hi⟩)
  have hb : -log S.card ≤ P r := by
    rw [← log_inv, ← one_div]
    exact log_le_log (by positivity) (anytime_floor α l hr hi)
  let q := posterior S α (p s) (l s)
  have hq : Weights S q := (hp s hs).posterior α (l s)
  have htop : log (q i) ≤ 0 := log_nonpos (hq.pos i hi).le (hq.le_one hi)
  have hlast : α * gap s ≤ log (q i) - log (p s i) :=
    (hp s hs).loss_step (hf _ hrs le_rfl) (ha _ hrs le_rfl) hi
  have he : P s = log s + log (p s i) := log_mul hs'.ne' ((hp s hs).pos i hi).ne'
  change (∑ t ∈ Ico r (s+1), gap t) ≤ _
  rw [le_div_iff₀ hα, mul_comm, sum_Ico_succ_top hrs, log_mul hn.ne' hs'.ne']
  linarith only [ht,htop,hlast,hb,he]

end LeanOCO.Chapter10

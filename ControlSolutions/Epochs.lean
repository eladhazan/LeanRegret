module

public import LeanControl.ChapterEight

/-! Exercise 8.2. Doubling with a random inherited state.
The budget at an epoch need only bound the probability of its *first*
failure. The regret comparison uses the same comparator in every epoch. -/

@[expose] public section
noncomputable section
namespace ControlSolutions.Epochs
open Finset Real
open scoped Classical

/-- The allocated failure probabilities telescope. -/
theorem allocation (δ : ℝ) (m : ℕ) :
    ∑ j ∈ range m, δ/2^(j+1) = δ - δ/2^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, pow_succ]
    field_simp
    ring

def rate (x : ℝ) := x ^ (2/3 : ℝ)

private theorem step (j : ℕ) : 3 * rate (2^j) ≤ 2 * rate (2^(j+1)) := by
  have h : (3:ℝ)/2 ≤ rate 2 := by
    have h₁ : rate 2 ^ 3 = 4 := by
      unfold rate
      rw [← rpow_mul_natCast (by norm_num)]
      norm_num [show (2/3 : ℝ) * (↑(3:ℕ) : ℝ) = ↑(2:ℕ) by norm_num, rpow_natCast]
    by_contra! hl
    have h₂ : 0 ≤ rate 2 := rpow_nonneg (by norm_num) _
    have h₃ := pow_lt_pow_left₀ hl h₂ (by decide : (3 : ℕ) ≠ 0)
    linarith
  unfold rate at *
  rw [pow_succ, mul_rpow (by positivity) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left h
    (rpow_nonneg (by positivity : 0 ≤ (2:ℝ)^j) (2/3:ℝ))]

theorem geometric (m : ℕ) :
    ∑ j ∈ range (m+1), rate (2^j) ≤ 3 * rate (2^m) := by
  induction m with
  | zero => norm_num [rate]
  | succ m ih =>
    rw [sum_range_succ]
    linarith only [ih,step m]

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

def event (P : Ω → Prop) := univ.filter P

omit [Nonempty Ω] in
theorem mem_event {P : Ω → Prop} {ω : Ω} : ω ∈ event P ↔ P ω := by simp [event]

def prob (P : Ω → Prop) : ℝ :=
  (↑(event P).card : ℝ) / Fintype.card Ω

omit [Nonempty Ω] in
theorem prob_mono {P Q : Ω → Prop} (h : ∀ ω, P ω → Q ω) : prob P ≤ prob Q :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card fun ω hw =>
    mem_event.mpr (h ω (mem_event.mp hw)))) (Nat.cast_nonneg _)

omit [Nonempty Ω] in

/-- Count just paths whose first failure occurs at j. No independence
between epochs' success events is needed. -/
theorem prefix_bound (G : ℕ → Ω → Prop) (m : ℕ) {δ : ℝ} (hd : 0 ≤ δ)
    (risk : ∀ j < m, prob (fun ω => (∀ i < j, G i ω) ∧ ¬ G j ω) ≤ δ / 2^(j+1)) :
    prob (fun ω => ¬ ∀ j < m, G j ω) ≤ δ := by
  let s (j : ℕ) := event fun ω => (∀ i < j, G i ω) ∧ ¬ G j ω
  have sub : (event fun ω => ¬ ∀ j < m, G j ω) ⊆ (range m).biUnion s := by
    intro ω hω
    have bad := mem_event.mp hω
    push Not at bad
    have h := Nat.find_spec bad
    exact mem_biUnion.mpr ⟨_, mem_range.mpr h.1, mem_event.mpr
      ⟨ fun i hi => of_not_not fun hn =>
        Nat.find_min bad hi ⟨hi.trans h.1,hn⟩,h.2⟩⟩
  calc
    _ ≤ (↑(∑ j ∈ range m, (s j).card) : ℝ) / Fintype.card Ω :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr
        ((card_le_card sub).trans card_biUnion_le)) (by positivity)
    _ = ∑ j ∈ range m, (↑(s j).card : ℝ) / Fintype.card Ω := by
      rw [Nat.cast_sum, Finset.sum_div]
    _ ≤ ∑ j ∈ range m, δ/2^(j+1) := sum_le_sum fun j hj => risk _ (mem_range.mp hj)
    _ ≤ δ := by rw [allocation]; exact sub_le_self _ (by positivity)

omit [Nonempty Ω] in
/-- A partial final epoch uses its planned length. The constant C can
include the largest log confidence factor through the last epoch. -/
theorem doubling {M : Type*} (G : ℕ → Ω → Prop) (gap : ℕ → Ω → M → ℝ)
    {m T : ℕ} (ht : 2^m ≤ T) {δ C : ℝ} (hd : 0 ≤ δ) (hc : 0 ≤ C)
    (risk : ∀ j < m+1, prob (fun ω => (∀ i < j, G i ω) ∧ ¬ G j ω) ≤ δ / 2^(j+1))
    (epoch : ∀ j < m+1, ∀ ω, (∀ i ≤ j, G i ω) → ∀ q, gap j ω q ≤ C * rate (2^j)) :
    prob (fun ω => ∃ q, 3*C*rate T < ∑ j ∈ range (m+1), gap j ω q) ≤ δ := by
  apply le_trans _ (prefix_bound G (m+1) hd risk)
  apply prob_mono
  rintro ω ⟨q,hq⟩ good
  apply hq.not_ge
  calc
    _ ≤ ∑ j ∈ range (m+1), C * rate (2^j) := by
      apply sum_le_sum
      intro j hj
      have h := mem_range.mp hj
      exact epoch j h ω (fun i hi => good i (hi.trans_lt h)) q
    _ ≤ C * (3 * rate (2^m)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (geometric m) hc
    _ ≤ 3*C*rate T := by
      rw [← mul_assoc, mul_comm C]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity)
        (by exact_mod_cast ht) (by norm_num)) (by positivity)

end ControlSolutions.Epochs

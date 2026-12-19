module

public import LeanOCO.Chapter09.Law
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Bounded martingale differences

Hazan, *Introduction to Online Convex Optimization*, Definition 9.6 and
Theorem 9.7. On a finite probability space, conditioning is expressed
by zero expectation after multiplication by any function of the past.
Both one-sided inequalities are derived, without symmetry of the law.
-/

@[expose] public section

namespace LeanOCO.Chapter09

open Finset Real
open scoped Classical

variable {Ω : Type*} [Fintype Ω] {p : Law Ω} {T : ℕ}

/-- A sequence of conditionally centered increments. -/
def Centered (p : Law Ω) (d : Fin T → Ω → ℝ) : Prop :=
  ∀ t, ∀ b : Ω → ℝ, (∀ ω ω', (∀ s < t, d s ω = d s ω') → b ω = b ω') →
    p.avg (fun ω => b ω * d t ω) = 0

/-- Definition 9.6 in test-function form, including the initial value. -/
def Martingale (p : Law Ω) (X : ℕ → Ω → ℝ) (T : ℕ) : Prop :=
  ∀ t < T, ∀ b : Ω → ℝ, (∀ ω ω', (∀ s ≤ t, X s ω = X s ω') → b ω = b ω') →
    p.avg (fun ω => b ω * (X (t+1) ω - X t ω)) = 0

/-- The chord of the exponential through the endpoints -1, 1. -/
theorem exp_chord (a x : ℝ) (hx : |x| ≤ 1) :
    exp (a*x) ≤ exp (a^2 / 2) + (exp a - exp (-a)) / 2 * x := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have he := convexOn_exp.2 (Set.mem_univ a) (Set.mem_univ (-a))
    (show 0 ≤ (1+x)/2 by linarith) (show 0 ≤ (1-x)/2 by linarith) (by ring)
  simp only [smul_eq_mul] at he
  rw [show (1+x)/2 * a + (1-x)/2 * -a = a*x by ring] at he
  have hc := cosh_le_exp_half_sq a
  rw [cosh_eq] at hc
  linarith only [he,hc]

variable {d : Fin T → Ω → ℝ}

theorem Centered.neg (h : Centered p d) : Centered p (fun t ω => -d t ω) := by
  intro t b hb
  have hz := h t b (fun ω ω' hw => hb ω ω' (fun s hs => congrArg Neg.neg (hw s hs)))
  simp only [mul_neg, Law.avg, sum_neg_distrib] at hz ⊢
  rw [hz, neg_zero]

/-- Exponential moment bound uniform over a subset of the time indices. -/
theorem Centered.mgf (h : Centered p d) (hd : ∀ t ω, |d t ω| ≤ 1) (a : ℝ)
    (I : Finset (Fin T)) :
    p.avg (fun ω => exp (a * ∑ t ∈ I, d t ω)) ≤ exp (I.card * (a^2 / 2)) := by
  induction I using Finset.induction_on_max with
  | empty => simp
  | insert t I ht ih =>
    have hn : t ∉ I := fun hmem => lt_irrefl _ (ht t hmem)
    let b := fun ω => exp (a * ∑ i ∈ I, d i ω)
    have hz : p.avg (fun ω => b ω * d t ω) = 0 := by
      apply h
      intro ω ω' hw
      unfold b
      rw [sum_congr rfl (fun i hi => hw i (ht i hi))]
    let C := (exp a - exp (-a)) / 2
    have hu (ω : Ω) : exp (a * ∑ i ∈ insert t I, d i ω) ≤
        exp (a^2/2) * b ω + C * (b ω * d t ω) := by
      rw [sum_insert hn, mul_add, exp_add]
      exact (mul_le_mul_of_nonneg_right (exp_chord a _ (hd t ω)) (show 0 ≤ b ω from
        (exp_pos _).le)).trans_eq (by unfold C; ring)
    refine (p.avg_mono hu).trans ?_
    rw [Law.avg_add, Law.avg_mul, Law.avg_mul, hz, mul_zero, add_zero,
      card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one, add_mul, one_mul, exp_add, mul_comm]
    exact mul_le_mul_of_nonneg_right ih (exp_pos _).le

/-- One-sided Azuma bound. -/
theorem Centered.upper (h : Centered p d) (hd : ∀ t ω, |d t ω| ≤ 1) (hT : 0 < T)
    {c : ℝ} (hc : 0 ≤ c) :
    p.prob (fun ω => c < ∑ t, d t ω) ≤ exp (-(c^2 / (2*T))) := by
  have ht : 0 < (T : ℝ) := by exact_mod_cast hT
  let a := c / T
  have ha : 0 ≤ a := by unfold a; positivity
  have hmark (ω : Ω) : exp (a*c) * ind (c < ∑ t, d t ω) ≤ exp (a * ∑ t, d t ω) := by
    unfold ind
    split
    · rw [mul_one]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt ‹_›) ha)
    · rw [mul_zero]
      exact (exp_pos _).le
  have hu := (p.avg_mono hmark).trans (h.mgf hd a univ)
  rw [Law.avg_mul, card_univ, Fintype.card_fin] at hu
  apply le_of_mul_le_mul_left _ (exp_pos (a*c))
  rw [← exp_add]
  exact hu.trans_eq (congrArg exp (by unfold a; field_simp; ring))

theorem Centered.lower (h : Centered p d) (hd : ∀ t ω, |d t ω| ≤ 1) (hT : 0 < T)
    {c : ℝ} (hc : 0 ≤ c) :
    p.prob (fun ω => (∑ t, d t ω) < -c) ≤ exp (-(c^2 / (2*T))) := by
  have he (x : ℝ) : c < -x ↔ x < -c := by constructor <;> intro hx <;> linarith
  simpa only [sum_neg_distrib, he] using
    h.neg.upper (fun t ω => by rw [abs_neg]; exact hd t ω) hT hc

theorem Centered.two_sided (h : Centered p d) (hd : ∀ t ω, |d t ω| ≤ 1) (hT : 0 < T)
    {c : ℝ} (hc : 0 ≤ c) :
    p.prob (fun ω => c < |∑ t, d t ω|) ≤ 2 * exp (-(c^2 / (2*T))) := by
  rw [two_mul]
  refine le_trans (p.prob_mono ?_) ((p.prob_or _ _).trans
    (add_le_add (h.upper hd hT hc) (h.lower hd hT hc)))
  intro ω hω
  exact or_iff_not_imp_left.mpr fun hle =>
    lt_of_not_ge fun hge => not_lt_of_ge (abs_le.mpr ⟨hge, le_of_not_gt hle⟩) hω

/-- Theorem 9.7. -/
theorem Martingale.azuma {X : ℕ → Ω → ℝ} (h : Martingale p X T)
    (hd : ∀ t < T, ∀ ω, |X (t+1) ω - X t ω| ≤ 1)
    (hT : 0 < T) {c : ℝ} (hc : 0 ≤ c) :
    p.prob (fun ω => c < |X T ω - X 0 ω|) ≤ 2 * exp (-(c^2 / (2*T))) := by
  let d := fun (t : Fin T) ω => X (t.val+1) ω - X t.val ω
  have hh : Centered p d := by
    intro t b hb
    refine h t.val t.isLt b (fun ω ω' hw => hb ω ω' ?_)
    intro i hi
    exact congrArg₂ (· - ·) (hw _ (show i.val + 1 ≤ t.val from hi))
      (hw _ (show i.val ≤ t.val from le_of_lt hi))
  have he (ω : Ω) : ∑ t, d t ω = X T ω - X 0 ω := by
    unfold d
    rw [Fin.sum_univ_eq_sum_range (fun i => X (i+1) ω - X i ω), sum_range_sub (fun i => X i ω)]
  simp_rw [← he]
  exact hh.two_sided (fun t => hd t.val t.isLt) hT hc

/-- Equation (9.2) needs two inequalities. The claim that the tail
probabilities are equal does not follow from the martingale property. -/
theorem tails_differ :
    ∃ (q : Law Bool) (X : ℕ → Bool → ℝ), Martingale q X 1 ∧
      (∀ ω, |X 1 ω - X 0 ω| ≤ 1) ∧
      q.prob (fun ω => 3/4 < X 1 ω - X 0 ω) = 1/3 ∧
      q.prob (fun ω => 3/4 < X 0 ω - X 1 ω) = 0 := by
  let q : Law Bool := {
    mass := fun b => if b then 1/3 else 2/3
    nonneg := fun b => by cases b <;> norm_num
    total := by norm_num [Fintype.sum_bool] }
  let X := fun t : ℕ => fun b : Bool => if t = 0 then (0 : ℝ) else if b then 1 else -1/2
  refine ⟨q, X, ?_, ?_, ?_, ?_⟩
  · intro t ht b hb
    have he := hb true false (fun s hs => by
      have : s = 0 := by omega
      simp [X, this])
    have : t = 0 := by omega
    norm_num [q, X, Law.avg, Fintype.sum_bool, this, he]
    ring
  · intro b
    cases b <;> norm_num [X]
  · norm_num [q, X, Law.prob, Law.avg, ind, Fintype.sum_bool]
  · norm_num [q, X, Law.prob, Law.avg, ind, Fintype.sum_bool]

end LeanOCO.Chapter09

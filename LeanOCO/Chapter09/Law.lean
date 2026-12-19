module

public import LeanOCO.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Supervised learning with a finite data law

The support of the labeled data is any finite type. Zero mass points
are allowed. A sample is an ordered tuple of independent draws with
replacement. The classes of predictors used below may be infinite.
-/

@[expose] public section

namespace LeanOCO.Chapter09

open Finset
open scoped Classical

variable {Z : Type*} [Fintype Z] {m : ℕ}

/-- A probability mass function. -/
structure Law (Z : Type*) [Fintype Z] where
  mass : Z → ℝ
  nonneg : ∀ z, 0 ≤ mass z
  total : ∑ z, mass z = 1

noncomputable def Law.avg (p : Law Z) (f : Z → ℝ) : ℝ := ∑ z, p.mass z * f z

noncomputable def ind (P : Prop) : ℝ := if P then 1 else 0

noncomputable def Law.prob (p : Law Z) (P : Z → Prop) : ℝ :=
  p.avg (fun z => ind (P z))

/-- The probability of a tuple is the product of its coordinate masses. -/
noncomputable def iid (p : Law Z) (m : ℕ) : Law (Fin m → Z) where
  mass s := ∏ i, p.mass (s i)
  nonneg s := prod_nonneg (fun _ _ => p.nonneg _)
  total := by
    rw [← Fintype.prod_sum (fun (_ : Fin m) z => p.mass z)]
    simp [p.total]

namespace Law

variable (p : Law Z)

theorem avg_mono {f g : Z → ℝ} (h : ∀ z, f z ≤ g z) : p.avg f ≤ p.avg g :=
  sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (h z) (p.nonneg _))

@[simp] theorem avg_const (c : ℝ) : p.avg (fun _ => c) = c := by
  rw [avg, ← sum_mul, p.total, one_mul]

theorem avg_add (f g : Z → ℝ) :
    p.avg (fun z => f z + g z) = p.avg f + p.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem avg_sub (f g : Z → ℝ) :
    p.avg (fun z => f z - g z) = p.avg f - p.avg g := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem avg_mul (a : ℝ) (f : Z → ℝ) :
    p.avg (fun z => a * f z) = a * p.avg f := by
  rw [avg, avg, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_sum {ι : Type*} (s : Finset ι) (f : ι → Z → ℝ) :
    p.avg (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, p.avg (f i) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

theorem avg_comm {Y : Type*} [Fintype Y] (q : Law Y) (f : Z → Y → ℝ) :
    p.avg (fun z => q.avg (f z)) = q.avg (fun y => p.avg (fun z => f z y)) := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem prob_nonneg (P : Z → Prop) : 0 ≤ p.prob P :=
  sum_nonneg fun z _ => mul_nonneg (p.nonneg _) (by simp only [ind]; split <;> norm_num)

theorem prob_le_one (P : Z → Prop) : p.prob P ≤ 1 :=
  (p.avg_mono (g := fun _ => 1) (fun _ => by unfold ind; split <;> norm_num)).trans_eq
    (p.avg_const 1)

theorem prob_mono {P Q : Z → Prop} (h : ∀ z, P z → Q z) :
    p.prob P ≤ p.prob Q := by
  unfold prob
  apply p.avg_mono
  intro z
  by_cases hz : P z
  · simp [ind, hz, h z hz]
  · simp only [ind, ite_eq_right hz]
    split <;> norm_num

theorem prob_not (P : Z → Prop) : p.prob (fun z => ¬ P z) = 1 - p.prob P := by
  have he : (fun z => ind (¬ P z)) = fun z => 1 - ind (P z) := by
    funext z
    by_cases h : P z <;> simp [ind, h]
  rw [prob, he, avg_sub, avg_const, prob]

theorem prob_or (P Q : Z → Prop) :
    p.prob (fun z => P z ∨ Q z) ≤ p.prob P + p.prob Q := by
  simp only [prob, ← avg_add]
  apply p.avg_mono
  intro z
  by_cases h : P z <;> by_cases k : Q z <;> norm_num [ind, h, k]

theorem union_bound {ι : Type*} [Fintype ι] (P : ι → Z → Prop) :
    p.prob (fun z => ∃ i, P i z) ≤ ∑ i, p.prob (P i) := by
  unfold prob
  rw [← avg_sum p univ (fun i z => ind (P i z))]
  apply p.avg_mono
  intro z
  have hn : ∀ i ∈ (univ : Finset ι), 0 ≤ ind (P i z) :=
    fun i _ => by unfold ind; split <;> norm_num
  by_cases h : ∃ i, P i z
  · rw [show ind (∃ i, P i z) = 1 from ite_eq_left h]
    obtain ⟨i,hi⟩ := h
    simpa only [ind, ite_eq_left hi] using (single_le_sum hn (mem_univ i))
  · rw [show ind (∃ i, P i z) = 0 from ite_eq_right h]
    exact sum_nonneg hn

end Law

/-- Independence for coordinate events. -/
theorem iid_prob_all (p : Law Z) (P : Fin m → Z → Prop) :
    (iid p m).prob (fun s => ∀ i, P i (s i)) = ∏ i, p.prob (P i) := by
  simp only [Law.prob, Law.avg, iid]
  rw [Fintype.prod_sum (fun i z => p.mass z * ind (P i z))]
  apply sum_congr rfl
  intro s _
  rw [prod_mul_distrib]
  by_cases h : ∀ i, P i (s i)
  · simp [ind, h]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    rw [show ind (∀ j, P j (s j)) = 0 from ite_eq_right h,
      prod_eq_zero (f := fun i => ind (P i (s i))) (mem_univ i) (show ind (P i (s i)) = 0 from ite_eq_right hi)]

end LeanOCO.Chapter09

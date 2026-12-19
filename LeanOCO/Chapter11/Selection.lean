module

public import LeanOCO.Chapter11.Reduction
public import Mathlib.Data.Finset.Max

/-!
# Amplifying the weak learner on a fixed weighted sample

Run the weak learner on r independent draws of k examples each and
retain a draw minimizing the weighted error on the full sample.
-/

@[expose] public section

namespace LeanOCO.Chapter11

open Finset LeanOCO.Chapter09
open scoped Classical

section Push

variable {X : Type*} [Fintype X] {Z : Type*} [Fintype Z]

/-- The probability of an input is the sum of the weights at every
sample index carrying that input. Duplicates are allowed. -/
noncomputable def push (p : Law Z) (x : Z → X) : Law X where
  mass a := p.prob (fun i => x i = a)
  nonneg _ := p.prob_nonneg _
  total := by
    simp only [Law.prob, Law.avg]
    rw [sum_comm]
    simp [ind, p.total]

theorem push_prob (p : Law Z) (x : Z → X) (P : X → Prop) :
    (push p x).prob P = p.prob (fun i => P (x i)) := by
  simp only [Law.prob, Law.avg, push, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (x i)]
  · simp [ind]
  · intro j _ hj
    simp [ind, Ne.symm hj]
  · simp

end Push

variable {X : Type*} {m k r : ℕ} {γ : ℝ}

noncomputable def weightedError (W : Learner X k) (x : Fin m → X) (y : X → Bool)
    (p : Law (Fin m)) (q : Draw m k) : ℝ :=
  p.prob (fun i => call W x y q (x i) ≠ y (x i))

/-- Select a minimizer among the r candidate draws. -/
noncomputable def bestIndex [NeZero r] (W : Learner X k) (x : Fin m → X) (y : X → Bool)
    (p : Law (Fin m)) (qs : Fin r → Draw m k) : Fin r :=
  (exists_min_image univ (fun i => weightedError W x y p (qs i)) univ_nonempty).choose

theorem bestIndex_le [NeZero r] (W : Learner X k) (x : Fin m → X) (y : X → Bool)
    (p : Law (Fin m)) (qs : Fin r → Draw m k) (j : Fin r) :
    weightedError W x y p (qs (bestIndex W x y p qs)) ≤ weightedError W x y p (qs j) :=
  (exists_min_image univ (fun i => weightedError W x y p (qs i))
    univ_nonempty).choose_spec.2 j (mem_univ _)

/-- The law of the retained k-tuple after r independent trials. -/
noncomputable def bestLaw (W : Learner X k) (x : Fin m → X) (y : X → Bool)
    (r : ℕ) [NeZero r] (p : Law (Fin m)) : Law (Draw m k) :=
  push (iid (iid p k) r) (fun qs => qs (bestIndex W x y p qs))

/-- The selected draw can fail only if every trial fails. -/
theorem bestLaw_failure (W : Learner X k) (x : Fin m → X) (y : X → Bool)
    (r : ℕ) [NeZero r] (hw : WeakOn W x y γ (1 / 2)) (p : Law (Fin m)) :
    (bestLaw W x y r p).prob (fun q =>
      1 / 2 - γ < p.prob (fun i => call W x y q (x i) ≠ y (x i))) ≤ (1 / 2 : ℝ) ^ r := by
  let bad := fun q : Draw m k => 1 / 2 - γ < weightedError W x y p q
  rw [bestLaw, push_prob]
  refine le_trans (b := (iid (iid p k) r).prob (fun qs => ∀ i, bad (qs i))) ?_ ?_
  · apply Law.prob_mono
    intro qs h i
    exact lt_of_lt_of_le h (bestIndex_le W x y p qs i)
  · rw [iid_prob_all (iid p k) (fun _ : Fin r => bad), prod_const, card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ ((iid p k).prob_nonneg bad) (hw p) r

end LeanOCO.Chapter11

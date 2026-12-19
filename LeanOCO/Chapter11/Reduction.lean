module

public import LeanOCO.Chapter09.Law
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Boosting by regret minimization

Hazan, *Introduction to Online Convex Optimization*, Definition 11.1
and Algorithm 34, Theorem 11.2. A finite input sample is labeled by a
realizable target. The weak algorithm receives k independent draws with
replacement from the current distribution on sample indices. We evaluate
the full adaptive sampling tree by iterated finite expectations.
-/

@[expose] public section

namespace LeanOCO.Chapter11

open Finset LeanOCO.Chapter09
open scoped Classical

variable {X S : Type*} {m k T : ℕ} {γ β δ B : ℝ}

/-- Bits are interpreted as signed labels. Tied votes predict false. -/
noncomputable def signBit (b : Bool) : ℝ := if b then 1 else -1

noncomputable def predict (z : ℝ) : Bool := decide (0 < z)

theorem predict_of_margin {b : Bool} {z : ℝ} (h : 0 < signBit b * z) :
    predict z = b := by
  cases b <;> simp [signBit, predict] at h ⊢ <;> linarith

/-- Algorithm 34 minimizes the indicator of correctness so that it
concentrates weight on examples the current classifier misses. -/
noncomputable def correct (x : Fin m → X) (y h : X → Bool) (i : Fin m) : ℝ :=
  if h (x i) = y (x i) then 1 else 0

theorem correct_binary (x : Fin m → X) (y h : X → Bool) (i : Fin m) :
    correct x y h i = 0 ∨ correct x y h i = 1 := by
  unfold correct
  split <;> simp

theorem correct_sign (x : Fin m → X) (y h : X → Bool) (i : Fin m) :
    signBit (y (x i)) * signBit (h (x i)) = 2 * correct x y h i - 1 := by
  unfold correct
  cases y (x i) <;> cases h (x i) <;> norm_num [signBit]

theorem accuracy_eq (x : Fin m → X) (y h : X → Bool) (p : Law (Fin m)) :
    p.avg (correct x y h) = 1 - p.prob (fun i => h (x i) ≠ y (x i)) := by
  have he : correct x y h = fun i => 1 - ind (h (x i) ≠ y (x i)) := by
    funext i
    by_cases hi : h (x i) = y (x i) <;> simp [hi, correct, ind]
  rw [he, Law.avg_sub, Law.avg_const, Law.prob]

/-- The state stores the OCO algorithm's history. -/
structure Policy (m : ℕ) (S : Type*) where
  start : S
  play : S → Law (Fin m)
  uniform : ∀ i, (play start).mass i = 1 / m
  update : S → (Fin m → ℝ) → S

abbrev Learner (X : Type*) (k : ℕ) := (Fin k → X × Bool) → X → Bool
abbrev Draw (m k : ℕ) := Fin k → Fin m

/-- k labeled examples with repetitions, in sampling order. -/
def call (W : Learner X k) (x : Fin m → X) (y : X → Bool) (q : Draw m k) : X → Bool :=
  W (fun j => (x (q j), y (x (q j))))

/-- The output law of a round may also select the best of several draws. -/
def WeakUnder (W : Learner X k) (x : Fin m → X) (y : X → Bool)
    (draw : Law (Fin m) → Law (Draw m k)) (γ β : ℝ) : Prop :=
  ∀ p : Law (Fin m), (draw p).prob (fun q =>
    1 / 2 - γ < p.prob (fun i => call W x y q (x i) ≠ y (x i))) ≤ β

/-- The weak oracle at a fixed sample size and failure probability. We
quantify over all reweightings, including distributions with zero masses. -/
def WeakOn (W : Learner X k) (x : Fin m → X) (y : X → Bool) (γ β : ℝ) : Prop :=
  WeakUnder W x y (fun p => iid p k) γ β

/-- Definition 11.1 on finitely supported distributions of realizable
examples. The size k may depend on the failure probability. -/
def WeaklyLearnable (H : Set (X → Bool)) (γ : ℝ) : Prop :=
  ∀ β : ℝ, 0 < β → ∃ (k : ℕ) (W : Learner X k),
    (∀ s, W s ∈ H) ∧ ∀ (m : ℕ) (x : Fin m → X) (y : X → Bool), y ∈ H → WeakOn W x y γ β

noncomputable def majority (h : Fin T → X → Bool) (a : X) : Bool :=
  predict (∑ t, signBit (h t a))

namespace Policy

variable (A : Policy m S)

/-- Total linear cost for a fixed sequence of loss vectors. -/
noncomputable def total : (T : ℕ) → S → (Fin T → Fin m → ℝ) → ℝ
  | 0, _, _ => 0
  | T + 1, s, r => (A.play s).avg (r 0) +
      total T (A.update s (r 0)) (fun t => r t.succ)

/-- Regret against each individual example is sufficient. -/
def Regret (T : ℕ) (B : ℝ) : Prop :=
  ∀ r : Fin T → Fin m → ℝ, (∀ t i, r t i = 0 ∨ r t i = 1) →
    ∀ i : Fin m, A.total T A.start r ≤ (∑ t, r t i) + B

/-- Every weak call achieved the requested accuracy on the distribution
at that node of the sampling tree. -/
def Good (γ : ℝ) : (T : ℕ) → S → (Fin T → Fin m → ℝ) → Prop
  | 0, _, _ => True
  | T + 1, s, r => 1 / 2 + γ ≤ (A.play s).avg (r 0) ∧
      Good γ T (A.update s (r 0)) (fun t => r t.succ)

theorem good_total {r : Fin T → Fin m → ℝ} {s : S} (h : A.Good γ T s r) :
    T * (1/2 + γ) ≤ A.total T s r := by
  induction T generalizing s with
  | zero => simp [total]
  | succ T ih =>
    rw [Good] at h
    rw [total, Nat.cast_succ, add_mul, one_mul, add_comm]
    exact add_le_add h.1 (ih h.2)

/-- A point comparator gives a positive margin on each example directly. -/
theorem margin (x : Fin m → X) (y : X → Bool) (h : Fin T → X → Bool)
    (hr : A.Regret T B) (hg : A.Good γ T A.start (fun t => correct x y (h t)))
    (i : Fin m) :
    2 * ((T : ℝ) * γ - B) ≤ signBit (y (x i)) * ∑ t, signBit (h t (x i)) := by
  have h₁ := A.good_total hg
  have h₂ := hr (fun t => correct x y (h t)) (fun t => correct_binary x y (h t)) i
  rw [mul_sum]
  simp_rw [correct_sign x y]
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

theorem majority_correct (x : Fin m → X) (y : X → Bool) (h : Fin T → X → Bool)
    (hr : A.Regret T B) (hB : B < T * γ)
    (hg : A.Good γ T A.start (fun t => correct x y (h t))) :
    ∀ i, majority h (x i) = y (x i) := by
  intro i
  exact predict_of_margin (lt_of_lt_of_le (by linarith) (A.margin x y h hr hg i))

variable (W : Learner X k) (x : Fin m → X) (y : X → Bool)

section Sampling

variable (draw : Law (Fin m) → Law (Draw m k))

/-- Expected value of a functional of the ordered draws. Each weak call
uses the current policy distribution and updates it with its own output. -/
noncomputable def sampleTree : (T : ℕ) → S → ((Fin T → Draw m k) → ℝ) → ℝ
  | 0, _, F => F Fin.elim0
  | T + 1, s, F => (draw (A.play s)).avg fun q =>
      sampleTree T (A.update s (correct x y (call W x y q))) (fun qs => F (Fin.cons q qs))

theorem sampleTree_const (T : ℕ) (s : S) (c : ℝ) :
    A.sampleTree W x y draw T s (fun _ => c) = c := by
  induction T generalizing s with
  | zero => rfl
  | succ T ih => simp only [sampleTree, ih, Law.avg_const]

theorem sampleTree_mono (T : ℕ) (s : S) {F G : (Fin T → Draw m k) → ℝ}
    (h : ∀ a, F a ≤ G a) :
    A.sampleTree W x y draw T s F ≤ A.sampleTree W x y draw T s G := by
  induction T generalizing s with
  | zero => exact h _
  | succ T ih =>
    rw [sampleTree, sampleTree]
    exact Law.avg_mono _ (fun q => ih _ (fun qs => h _))

/-- The union bound is applied conditionally at every node. The same
weak oracle guarantee therefore suffices under adaptive reweighting. -/
theorem sample_failure_le (hw : WeakUnder W x y draw γ β) (T : ℕ) (s : S) :
    A.sampleTree W x y draw T s (fun qs =>
      ind (¬ A.Good γ T s (fun t => correct x y (call W x y (qs t))))) ≤ T * β := by
  induction T generalizing s with
  | zero => simp [sampleTree, Good, ind]
  | succ T ih =>
    let p := A.play s
    let bad := fun q : Draw m k => 1 / 2 - γ < p.prob (fun i => call W x y q (x i) ≠ y (x i))
    rw [sampleTree]
    refine le_trans (b := (draw p).avg (fun q => ind (bad q) + T * β))
      (Law.avg_mono _ (fun q => ?_)) ?_
    · let s' := A.update s (correct x y (call W x y q))
      by_cases h : bad q
      · have hb := (Law.prob_nonneg _ _).trans (hw p)
        refine le_trans (b := A.sampleTree W x y draw T s' (fun _ => 1))
          (A.sampleTree_mono W x y draw T s' (fun _ => by unfold ind; split <;> norm_num)) ?_
        rw [sampleTree_const, show ind (bad q) = 1 from ite_eq_left h]
        exact le_add_of_nonneg_right (by positivity)
      · have ha : 1 / 2 + γ ≤ (A.play s).avg (correct x y (call W x y q)) := by
          rw [accuracy_eq]
          change ¬ (1 / 2 - γ < (A.play s).prob _) at h
          linarith
        rw [show ind (bad q) = 0 from ite_eq_right h, zero_add]
        simp only [Good, Fin.cons_zero, Fin.cons_succ, ha, true_and]
        exact ih s'
    · rw [Law.avg_add, Law.avg_const, Nat.cast_succ, add_mul, one_mul, add_comm ((T : ℝ) * β) β]
      exact add_le_add (hw p) le_rfl

/-- All sample points are classified correctly except with probability
at most Tβ. This also applies to the weighted output in Algorithm 35. -/
theorem sample_training_error_bound
    (hw : WeakUnder W x y draw γ β) (out : (Fin T → X → Bool) → X → Bool)
    (hs : ∀ h : Fin T → X → Bool, A.Good γ T A.start (fun t => correct x y (h t)) →
      ∀ i, out h (x i) = y (x i)) :
    A.sampleTree W x y draw T A.start (fun qs =>
      ind (∃ i, out (fun t => call W x y (qs t)) (x i) ≠ y (x i))) ≤ T * β := by
  refine (A.sampleTree_mono W x y draw T A.start ?_).trans (A.sample_failure_le W x y draw hw T A.start)
  intro qs
  by_cases hg : A.Good γ T A.start (fun t => correct x y (call W x y (qs t)))
  · have hh := hs (fun t => call W x y (qs t)) hg
    simp [ind, hh, hg]
  · rw [show ind (¬ A.Good γ T A.start _) = 1 from ite_eq_left hg]
    unfold ind
    split <;> norm_num

end Sampling

/-- The original algorithm makes a single independent k-draw at each node. -/
noncomputable abbrev tree (T : ℕ) (s : S) (F : (Fin T → Draw m k) → ℝ) : ℝ :=
  A.sampleTree W x y (fun p => iid p k) T s F

theorem tree_const (T : ℕ) (s : S) (c : ℝ) :
    A.tree W x y T s (fun _ => c) = c :=
  A.sampleTree_const W x y (fun p => iid p k) T s c

theorem tree_mono (T : ℕ) (s : S) {F G : (Fin T → Draw m k) → ℝ}
    (h : ∀ a, F a ≤ G a) :
    A.tree W x y T s F ≤ A.tree W x y T s G :=
  A.sampleTree_mono W x y (fun p => iid p k) T s h

theorem failure_le (hw : WeakOn W x y γ β) (T : ℕ) (s : S) :
    A.tree W x y T s (fun qs =>
      ind (¬ A.Good γ T s (fun t => correct x y (call W x y (qs t))))) ≤ T * β :=
  A.sample_failure_le W x y (fun p => iid p k) hw T s

theorem training_error_bound
    (hw : WeakOn W x y γ β) (out : (Fin T → X → Bool) → X → Bool)
    (hs : ∀ h : Fin T → X → Bool, A.Good γ T A.start (fun t => correct x y (h t)) →
      ∀ i, out h (x i) = y (x i)) :
    A.tree W x y T A.start (fun qs =>
      ind (∃ i, out (fun t => call W x y (qs t)) (x i) ≠ y (x i))) ≤ T * β :=
  A.sample_training_error_bound W x y (fun p => iid p k) hw out hs

/-- Theorem 11.2 at the confidence and regret budget of Algorithm 34.
The probability of any training error is at most δ. -/
theorem algorithm34 (hT : 0 < T) (hg : 0 < γ) (hr : A.Regret T B)
    (hb : B ≤ T * γ / 2) (hw : WeakOn W x y γ (δ / T)) :
    A.tree W x y T A.start (fun qs =>
      ind (∃ i, majority (fun t => call W x y (qs t)) (x i) ≠ y (x i))) ≤ δ := by
  have h : B < T * γ := by linarith [show 0 < (T : ℝ) * γ by positivity]
  refine (A.training_error_bound W x y hw majority
    (fun h' hh => A.majority_correct x y h' hr h hh)).trans_eq ?_
  exact mul_div_cancel₀ _ (by positivity)

end Policy

end LeanOCO.Chapter11

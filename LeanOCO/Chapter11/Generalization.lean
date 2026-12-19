module

public import LeanOCO.Chapter11.EG
public import LeanOCO.Chapter09.Compression
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Generalization of the majority vote by sample compression

Hazan, *Introduction to Online Convex Optimization*, §11.2.4.
The learner is deterministic once its k labeled examples are given.
Every transcript can be encoded by Tk indices. A union bound in Chapter 9
applies simultaneously to the consistent transcripts, regardless of how
the examples for a weak call were selected.
-/

@[expose] public section

namespace LeanOCO.Chapter11

open LeanOCO.Chapter09 Finset Real
open scoped Classical

variable {X S : Type*} {m k T : ℕ} {γ β δ ε B : ℝ}

/-- Positions include the order, repetition and the boundaries of calls. -/
def flatten (qs : Fin T → Draw m k) (a : Fin (T*k)) : Fin m :=
  qs (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2

/-- Only the Tk labeled examples are needed to reconstruct the vote.
The sample law over X uses the fixed realizable label function y. -/
noncomputable def decode (W : Learner X k) (y : X → Bool) (T : ℕ)
    (z : Fin (T*k) → X) : X → Bool :=
  majority fun t : Fin T => W fun j => (z (finProdFinEquiv (t,j)), y (z (finProdFinEquiv (t,j))))

theorem reconstruct (W : Learner X k) (x : Fin m → X) (y : X → Bool)
    (qs : Fin T → Draw m k) :
    decode W y T (x ∘ flatten qs) = majority (fun t => call W x y (qs t)) := by
  simp [decode, flatten, call]

variable [Fintype X]

/-- Joint probability over the training sample and all resampled
indices that the returned majority has population error above ε. -/
noncomputable def sampleFailure (p : Law X) (y : X → Bool) (A : Policy m S)
    (W : Learner X k) (draw : (Fin m → X) → Law (Fin m) → Law (Draw m k))
    (T : ℕ) (ε : ℝ) : ℝ :=
  (iid p m).avg fun x => A.sampleTree W x y (draw x) T A.start fun qs =>
    ind (ε < p.prob (fun z => majority (fun t => call W x y (qs t)) z ≠ y z))

theorem sample_generalization (p : Law X) (y : X → Bool) (A : Policy m S)
    (W : Learner X k) (draw : (Fin m → X) → Law (Fin m) → Law (Draw m k))
    (hr : A.Regret T B)
    (hb : B < T * γ) (hw : ∀ x : Fin m → X, WeakUnder W x y (draw x) γ β)
    (hδ : 0 < δ) (he : 0 ≤ ε) (hm : T * k < m)
    (hs : (↑(T*k) : ℝ) * log m + log (1/δ) ≤ ε * (m-T*k : ℕ)) :
    sampleFailure p y A W draw T ε ≤ T * β + δ := by
  let bad (x : Fin m → X) := ∃ j : Fin (T*k) → Fin m,
    (∀ i, decode W y T (x ∘ j) (x i) = y (x i)) ∧
      ε < p.prob (fun z => decode W y T (x ∘ j) z ≠ y z)
  have hc : (iid p m).prob bad ≤ δ :=
    compression_confidence p (decode W y T) (fun h z => h z = y z) hm hδ he hs
  refine le_trans (b := (iid p m).avg (fun x => T * β + ind (bad x)))
    (Law.avg_mono _ (fun x => ?_)) ?_
  · have hn := (Law.prob_nonneg _ _).trans (hw x (A.play A.start))
    by_cases h : bad x
    · rw [show ind (bad x) = 1 from ite_eq_left h]
      refine le_trans (b := A.sampleTree W x y (draw x) T A.start (fun _ => 1))
        (A.sampleTree_mono W x y (draw x) T A.start (fun _ => by unfold ind; split <;> norm_num)) ?_
      rw [Policy.sampleTree_const]
      exact le_add_of_nonneg_left (by positivity)
    rw [show ind (bad x) = 0 from ite_eq_right h, add_zero]
    refine le_trans (A.sampleTree_mono W x y (draw x) T A.start ?_)
      (A.sample_training_error_bound W x y (draw x) (hw x) majority (fun h => A.majority_correct x y h hr hb))
    intro qs
    let hbar := majority (fun t => call W x y (qs t))
    by_cases ht : ∃ i, hbar (x i) ≠ y (x i)
    · change _ ≤ ind (∃ i, hbar (x i) ≠ y (x i))
      rw [show ind (∃ i, hbar (x i) ≠ y (x i)) = 1 from ite_eq_left ht]
      unfold ind
      split <;> norm_num
    · have hsmall : ¬ ε < p.prob (fun z => hbar z ≠ y z) := by
        intro hi
        apply h
        refine ⟨flatten qs, ?_⟩
        rw [reconstruct]
        exact ⟨fun i => not_ne_iff.mp (fun hne => ht ⟨i,hne⟩), hi⟩
      change ind (ε < p.prob (fun z => hbar z ≠ y z)) ≤ ind (∃ i, hbar (x i) ≠ y (x i))
      simp [ind, hsmall, ht]
  · rw [Law.avg_add, Law.avg_const]
    exact add_le_add le_rfl hc

/-- Joint probability over the training sample and all resampled
indices that the returned majority has population error above ε. -/
noncomputable def populationFailure (p : Law X) (y : X → Bool) (A : Policy m S)
    (W : Learner X k) (T : ℕ) (ε : ℝ) : ℝ :=
  sampleFailure p y A W (fun _ p => iid p k) T ε

theorem generalization (p : Law X) (y : X → Bool) (A : Policy m S)
    (W : Learner X k) (hr : A.Regret T B)
    (hb : B < T * γ) (hw : ∀ x : Fin m → X, WeakOn W x y γ β)
    (hδ : 0 < δ) (he : 0 ≤ ε) (hm : T * k < m)
    (hs : (↑(T*k) : ℝ) * log m + log (1/δ) ≤ ε * (m-T*k : ℕ)) :
    populationFailure p y A W T ε ≤ T * β + δ :=
  sample_generalization p y A W (fun _ p => iid p k) hr hb hw hδ he hm hs

/-- A sufficient sample size for the fixed-rate exponential-weights
booster. The weak calls and compression each cost at most δ. -/
theorem eg_generalization [NeZero m] (p : Law X) (y : X → Bool) (W : Learner X k)
    (hT : 0 < T) (hg : 0 < γ) (ht : log m < 2 * γ^2 * T)
    (hw : ∀ x : Fin m → X, WeakOn W x y γ (δ / T))
    (hδ : 0 < δ) (he : 0 ≤ ε) (hm : T * k < m)
    (hs : (↑(T*k) : ℝ) * log m + log (1/δ) ≤ ε * (m-T*k : ℕ)) :
    populationFailure p y (fixed m (2*γ)) W T ε ≤ 2 * δ := by
  have hB : log m / (2 * (2 * γ)) + T * (2 * γ) / 4 < T * γ := by
    rw [← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity)]
    linarith only [ht]
  refine (generalization p y (fixed m (2*γ)) W (fixed_regret (by positivity)) hB
    hw hδ he hm hs).trans_eq ?_
  rw [mul_div_cancel₀ _ (by positivity : (T : ℝ) ≠ 0), two_mul]

end LeanOCO.Chapter11

module

public import LeanOCO.Chapter11.Generalization
public import LeanOCO.Chapter11.Selection

/-!
# From weak to strong learnability

The fixed-confidence weak learner suffices for existence of a strong
learner. For each reweighting, some ordered k-tuple has the required
edge. A consistent majority can therefore be selected from a finite
list of candidates. This argument makes no growth assumption on k as
the weak learner's failure probability tends to zero.
-/

@[expose] public section

namespace LeanOCO.Chapter11

open LeanOCO.Chapter09 Real
open scoped Classical

variable {X S : Type*} {m k T : ℕ} {γ β δ ε : ℝ}

/-- Positive success probability ensures existence of a successful
transcript even if a union bound at confidence β would be vacuous. -/
theorem Policy.exists_good (A : Policy m S) (W : Learner X k) (x : Fin m → X)
    (y : X → Bool) (hw : WeakOn W x y γ β) (hb : β < 1) (T : ℕ) (s : S) :
    ∃ qs : Fin T → Draw m k, A.Good γ T s (fun t => correct x y (call W x y (qs t))) := by
  induction T generalizing s with
  | zero => exact ⟨Fin.elim0, trivial⟩
  | succ T ih =>
    have h : ∃ q : Draw m k, 1/2 + γ ≤ (A.play s).avg (correct x y (call W x y q)) := by
      by_contra! h
      have he (q : Draw m k) : 1/2 - γ <
          (A.play s).prob (fun i => call W x y q (x i) ≠ y (x i)) := by
        have hq := h q
        rw [accuracy_eq] at hq
        linarith
      have hh' (q : Draw m k) : ind (1/2 - γ <
          (A.play s).prob (fun i => call W x y q (x i) ≠ y (x i))) = 1 := ite_eq_left (he q)
      have := hw (A.play s)
      rw [Law.prob] at this
      simp only [hh', Law.avg_const] at this
      exact hb.not_ge this
    obtain ⟨q,hq⟩ := h
    obtain ⟨qs,hqs⟩ := ih (A.update s (correct x y (call W x y q)))
    refine ⟨Fin.cons q qs, ?_⟩
    simp only [Policy.Good, Fin.cons_zero, Fin.cons_succ]
    exact ⟨hq,hqs⟩

/-- A candidate majority vote depends only on the supplied labeled
data, the tuple of indices and the fixed weak algorithm. -/
noncomputable def candidate (W : Learner X k) (s : Fin m → X × Bool)
    (qs : Fin T → Draw m k) : X → Bool :=
  majority fun t => W (fun j => s (qs t j))

/-- Select any candidate consistent on all examples, if one exists.
This existence proof does not give a polynomial running time. -/
noncomputable def fit (W : Learner X k) (T : ℕ) (s : Fin m → X × Bool) : X → Bool :=
  if h : ∃ qs : Fin T → Draw m k, ∀ i, candidate W s qs (s i).1 = (s i).2
  then candidate W s h.choose else fun _ => false

theorem fit_compressed [NeZero m] (W : Learner X k) (x : Fin m → X) (y : X → Bool)
    (hg : 0 < γ) (ht : log m < 2 * γ^2 * T)
    (hw : WeakOn W x y γ β) (hb : β < 1) :
    ∃ j : Fin (T*k) → Fin m,
      fit W T (fun i => (x i, y (x i))) = decode W y T (x ∘ j) ∧
      ∀ i, decode W y T (x ∘ j) (x i) = y (x i) := by
  obtain ⟨qs,hqs⟩ := (fixed m (2*γ)).exists_good W x y hw hb T (uniform m)
  have he := eg_majority x y (fun t => call W x y (qs t)) hg ht hqs
  unfold fit
  split
  · next h =>
      refine ⟨flatten h.choose, ?_⟩
      rw [reconstruct]
      exact ⟨rfl,h.choose_spec⟩
  · next h => exact (h ⟨qs,he⟩).elim

/-- A fourth-power sample size and a square horizon suffice. This
deliberately coarse choice avoids implicit sample-size inequalities. -/
theorem sample_size (k : ℕ) (hg : 0 < γ) (he : 0 < ε) (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∃ m T : ℕ, 0 < m ∧ T*k < m ∧ log m < 2 * γ^2 * T ∧
      (↑(T*k) : ℝ) * log m + log (1/δ) ≤ ε * (m-T*k : ℕ) := by
  let L := log (1/δ)
  have hL : 0 ≤ L := log_nonneg ((le_div_iff₀ hd).mpr (by simpa))
  obtain ⟨N,hN⟩ := exists_nat_gt
    (max (1 : ℝ) (max (2/γ^2) (k + (4 * k + L)/ε)))
  rw [max_lt_iff, max_lt_iff] at hN
  obtain ⟨h1,h2,h3⟩ := hN
  have hNp : 0 < N := by exact_mod_cast (show (0 : ℝ) < N by linarith)
  have hn : (0 : ℝ) < N := by positivity
  have hk : (k : ℝ) < N := lt_of_le_of_lt (by
    exact le_add_of_nonneg_right (by positivity)) h3
  have hkk : N^2*k < N^4 := by
    have hu : (k : ℝ) < (N : ℝ)^2 := hk.trans (by nlinarith)
    have h := mul_lt_mul_of_pos_left hu (by positivity : 0 < (N : ℝ)^2)
    rw [← pow_add] at h
    exact_mod_cast h
  have hlog : log ((N : ℝ)^4) ≤ 4 * N := by
    rw [log_pow]
    norm_num
    linarith only [log_le_sub_one_of_pos hn]
  refine ⟨N^4, N^2, by positivity, hkk, ?_, ?_⟩
  · rw [Nat.cast_pow, Nat.cast_pow]
    rw [div_lt_iff₀ (by positivity)] at h2
    linarith only [hlog, mul_lt_mul_of_pos_right h2 hn]
  · rw [Nat.cast_sub hkk.le, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    have hN3 := one_le_pow₀ h1.le (n := 3)
    have h32 : (N : ℝ)^2 ≤ (N : ℝ)^3 := by
      rw [pow_succ (N : ℝ) 2]
      exact le_mul_of_one_le_right (by positivity) h1.le
    rw [← lt_sub_iff_add_lt', div_lt_iff₀ he] at h3
    change _ + L ≤ _
    linarith only [mul_le_mul_of_nonneg_left hlog
      (show 0 ≤ (N : ℝ)^2 * k by positivity),
      mul_le_mul_of_nonneg_left hN3 hL,
      mul_lt_mul_of_pos_left h3 (show 0 < (N : ℝ)^3 by positivity),
      mul_le_mul_of_nonneg_left h32 (show 0 ≤ ε * k by positivity)]

variable [Fintype X]

/-- Improper PAC learnability. The output need not be a member of H. -/
def StronglyLearnable (H : Set (X → Bool)) : Prop :=
  ∀ ε δ : ℝ, 0 < ε → 0 < δ → δ ≤ 1 →
    ∃ (m : ℕ) (A : Learner X m), ∀ (p : Law X) (y : X → Bool), y ∈ H →
      (iid p m).prob (fun x =>
        ε < p.prob (fun z => A (fun i => (x i, y (x i))) z ≠ y z)) ≤ δ

/-- The weak-to-strong implication of §11.2.4 on finite domains. -/
theorem weak_to_strong {H : Set (X → Bool)} (hg : 0 < γ)
    (hw : WeaklyLearnable H γ) : StronglyLearnable H := by
  intro ε δ he hd hd'
  obtain ⟨k,W,_,hW⟩ := hw (1/2) (by norm_num)
  obtain ⟨m,T,hm,hk,ht,hs⟩ := sample_size k hg he hd hd'
  let : NeZero m := ⟨hm.ne'⟩
  refine ⟨m,fit W T,?_⟩
  intro p y hy
  refine le_trans ((iid p m).prob_mono ?_)
    (compression_confidence p (decode W y T) (fun h z => h z = y z) hk hd he.le hs)
  intro x hx
  obtain ⟨j,hj,hfit⟩ := fit_compressed W x y hg ht (hW m x y hy) (by norm_num)
  rw [hj] at hx
  exact ⟨j,hfit,hx⟩

section Reweighting

open Finset

variable {Z : Type*} [Fintype Z]

/-- Drawing k independent indices and reading off their inputs is
exactly i.i.d. sampling from the induced law on X. -/
theorem push_iid_prob (p : Law Z) (x : Z → X) (P : (Fin k → X) → Prop) :
    (iid (push p x) k).prob P = (iid p k).prob (fun q => P (x ∘ q)) := by
  have ha (s : Fin k → X) :
      (iid (push p x) k).mass s = (push (iid p k) (fun q => x ∘ q)).mass s := by
    change (∏ i, p.prob (fun z => x z = s i)) = (iid p k).prob (fun q => x ∘ q = s)
    rw [← iid_prob_all p (fun i z => x z = s i)]
    simp [funext_iff]
  rw [← push_prob (iid p k) (fun q => x ∘ q) P]
  simp only [Law.prob, Law.avg, ha]

/-- Definition 11.1 expressed directly with a distribution on inputs. -/
def WeakPAC (H : Set (X → Bool)) (γ : ℝ) : Prop :=
  ∀ β : ℝ, 0 < β → ∃ (k : ℕ) (W : Learner X k),
    (∀ s, W s ∈ H) ∧ ∀ (p : Law X) (y : X → Bool), y ∈ H →
      (iid p k).prob (fun x =>
        1/2 - γ < p.prob (fun z => W (fun i => (x i, y (x i))) z ≠ y z)) ≤ β

theorem WeakPAC.reweight {H : Set (X → Bool)} (hw : WeakPAC H γ) :
    WeaklyLearnable H γ := by
  intro β hb
  obtain ⟨k,W,hH,hW⟩ := hw β hb
  refine ⟨k,W,hH,?_⟩
  intro m x y hy p
  have h := hW (push p x) y hy
  simp only [push_iid_prob, push_prob] at h
  exact h

end Reweighting

/-- The finite-domain PAC implication starting from Definition 11.1. -/
theorem weak_pac_to_strong {H : Set (X → Bool)} (hg : 0 < γ)
    (hw : WeakPAC H γ) : StronglyLearnable H :=
  weak_to_strong hg hw.reweight

end LeanOCO.Chapter11

module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Finite uniform samples in the shrinking-ball algorithm

Each word of length T has the same probability. Swapping one letter with
a fresh sample proves the conditional-expectation step by finite sums.
The increments may depend on all preceding samples.
-/

@[expose] public section

namespace LeanOptML.Chapter07

open Finset Real

/-- If the sum over a fresh coordinate is bounded at every history,
the same bound holds after averaging over entire words. -/
private theorem resample_le {T : ℕ} {W : Type*} [Fintype W] [Nonempty W]
    (j : Fin T) (F G : (Fin T → W) → ℝ)
    (h : ∀ w, (∑ i, F (Function.update w j i)) ≤ Fintype.card W * G w) :
    (∑ w, F w) ≤ ∑ w, G w := by
  let swap : ((Fin T → W) × W) → ((Fin T → W) × W) :=
    fun p => (Function.update p.1 j p.2, p.1 j)
  have inv : Function.Involutive swap := by
    rintro ⟨w, i⟩
    simp only [swap, Function.update_self, Function.update_idem, Function.update_eq_self]
  let e : ((Fin T → W) × W) ≃ ((Fin T → W) × W) := ⟨swap, swap, inv, inv⟩
  have he := e.sum_comp (fun p => F p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  change (∑ w, ∑ i, F (Function.update w j i)) = ∑ w, ∑ _i : W, F w at he
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at he
  have hw : 0 < (Fintype.card W : ℝ) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hw
  rw [← he, mul_sum]
  exact sum_le_sum fun w _ => h w

/-- Conditional Hoeffding lemma for a centered, bounded finite sample.
The secant through ±B bounds the exponential on the interval. -/
private theorem letter_mgf {m : ℕ} (f : Fin m → ℝ) {B : ℝ} (hB : 0 < B)
    (hz : ∑ i, f i = 0) (hb : ∀ i, |f i| ≤ B) (s : ℝ) :
    (∑ i, exp (s * f i)) ≤ Fintype.card (Fin m) * exp ((s * B) ^ 2 / 2) := by
  let a := (exp (s * B) - exp (-(s * B))) / (2 * B)
  calc
    _ ≤ ∑ i, (cosh (s * B) + a * f i) := by
      apply sum_le_sum
      intro i _
      let u := (B + f i) / (2 * B)
      let v := (B - f i) / (2 * B)
      have hu : 0 ≤ u := div_nonneg (by linarith [(abs_le.mp (hb i)).1]) (by positivity)
      have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr (abs_le.mp (hb i)).2) (by positivity)
      have huv : u + v = 1 := by unfold u v; field_simp; ring
      have h := convexOn_exp.2 (Set.mem_univ (s * B)) (Set.mem_univ (-(s * B))) hu hv huv
      simp only [smul_eq_mul] at h
      rw [show u * (s * B) + v * -(s * B) = s * f i by unfold u v; field_simp; ring] at h
      refine h.trans_eq ?_
      unfold u v a
      rw [Real.cosh_eq]
      field_simp
      ring
    _ = Fintype.card (Fin m) * cosh (s * B) := by
      rw [sum_add_distrib, ← mul_sum, hz, mul_zero, add_zero, sum_const, card_univ, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq _) (Nat.cast_nonneg _)

/-- Finite Azuma–Hoeffding. `z t w` depends only on the prefix of length t.
The last argument of z is the fresh letter. The conclusion counts any
event on which the average reaches the stated threshold. -/
theorem azuma {T m : ℕ} [NeZero m] (z : ℕ → (Fin T → Fin m) → Fin m → ℝ)
    {B p : ℝ} (hT : 0 < T) (hB : 0 < B) (hp : 0 < p) (hp1 : p < 1)
    (ha : ∀ t < T, ∀ w v : Fin T → Fin m, (∀ j : Fin T, j.val < t → w j = v j) → z t w = z t v)
    (hz : ∀ t < T, ∀ w, ∑ i, z t w i = 0)
    (hb : ∀ t < T, ∀ w i, |z t w i| ≤ B)
    (bad : (Fin T → Fin m) → Prop) [DecidablePred bad]
    (he : ∀ w, bad w → B * Real.sqrt (2 * Real.log (1 / p) / T) ≤
      (∑ t : Fin T, z t.val w (w t)) / T) :
    ((univ.filter bad).card : ℝ) ≤ p * Fintype.card (Fin T → Fin m) := by
  let X (t : ℕ) (w : Fin T → Fin m) :=
    if h : t < T then z t w (w ⟨t, h⟩) else 0
  let S (n : ℕ) (w : Fin T → Fin m) := ∑ t ∈ range n, X t w
  let r := Real.sqrt (2 * Real.log (1 / p) / T)
  let s := r / B
  let c := (s * B) ^ 2 / 2
  let F (n : ℕ) (w : Fin T → Fin m) := exp (s * S n w - (n : ℝ) * c)
  have step (n : ℕ) (hn : n < T) : (∑ w, F (n+1) w) ≤ ∑ w, F n w := by
    let j : Fin T := ⟨n, hn⟩
    apply resample_le j
    intro w
    have eq (i : Fin m) :
        S (n+1) (Function.update w j i) = S n w + z n w i := by
      unfold S
      rw [sum_range_succ]
      have hpre (k : Fin T) (hk : k.val < n) :
          Function.update w j i k = w k :=
        Function.update_of_ne (show k ≠ j from fun e => (ne_of_lt hk) (congrArg Fin.val e)) i w
      congr 1
      · apply sum_congr rfl
        intro t ht
        have htn := mem_range.mp ht
        have htT := htn.trans hn
        simp only [X, dite_eq_left htT]
        rw [ha t htT (Function.update w j i) w (fun k hk => hpre k (hk.trans htn)), hpre ⟨t, htT⟩ htn]
      · simp only [X, dite_eq_left hn]
        rw [ha n hn (Function.update w j i) w hpre]
        change z n w (Function.update w j i j) = _
        rw [Function.update_self]
    have hmgf := letter_mgf (z n w) hB (hz n hn w) (hb n hn w) s
    let b := s * S n w - ((n : ℝ) + 1) * c
    calc
      _ = ∑ i, exp b * exp (s * z n w i) := by
        apply sum_congr rfl
        intro i _
        rw [← Real.exp_add]
        unfold F b
        rw [eq, Nat.cast_succ]
        congr 1
        ring
      _ ≤ exp b * (Fintype.card (Fin m) * exp c) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hmgf (exp_pos _).le
      _ = _ := by
        rw [mul_left_comm, ← Real.exp_add]
        unfold F
        rw [show b + c = s * S n w - (n : ℝ) * c by unfold b; ring]
  have hs (n : ℕ) (hn : n ≤ T) : (∑ w, F n w) ≤ Fintype.card (Fin T → Fin m) := by
    induction n with
    | zero => simp [F, S]
    | succ n ih => exact (step n hn).trans (ih (Nat.le_of_succ_le hn))
  have ht : 0 < (T : ℝ) := by exact_mod_cast hT
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hlog : 0 < Real.log (1 / p) := Real.log_pos ((one_lt_div hp).mpr hp1)
  have hr2 : r ^ 2 * T = 2 * Real.log (1 / p) := by
    unfold r
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ ht.ne']
  have hu : (∑ _w ∈ univ.filter bad, 1 / p) ≤ (Fintype.card (Fin T → Fin m) : ℝ) := by
    refine le_trans (b := ∑ w ∈ univ.filter bad, F T w) (sum_le_sum ?_) ?_
    · intro w hw
      have hh := he w (mem_filter.mp hw).2
      have heq : S T w = ∑ t : Fin T, z t.val w (w t) := by
        unfold S
        rw [← Fin.sum_univ_eq_sum_range (fun t => X t w)]
        exact sum_congr rfl fun t _ => by simp [X, t.isLt]
      rw [← heq, le_div_iff₀ ht] at hh
      have hmul := mul_le_mul_of_nonneg_left hh (show 0 ≤ s from div_nonneg hr hB.le)
      have hsb : s * B = r := div_mul_cancel₀ _ hB.ne'
      rw [← mul_assoc, ← mul_assoc, hsb] at hmul
      unfold F
      rw [← Real.exp_log (show 0 < 1 / p by positivity)]
      apply Real.exp_le_exp.mpr
      unfold c
      rw [hsb]
      linarith only [hmul, hr2]
    · exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w _ _ =>
        (Real.exp_pos _).le).trans (hs T le_rfl)
  rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, div_le_iff₀ hp] at hu
  exact hu.trans_eq (mul_comm _ _)

/-- Count the first failed epoch on a finite product. The one-epoch
bound is needed only for histories where the invariant still holds. -/
theorem epoch_union {N : ℕ} {W : Type} [Fintype W] [Nonempty W]
    (good : ℕ → (Fin N → W) → Prop) [∀ t, DecidablePred (good t)]
    {p : ℝ} (hp : 0 ≤ p) (h0 : ∀ w, good 0 w)
    (_ha : ∀ t < N, ∀ w v : Fin N → W, (∀ j : Fin N, j.val < t → w j = v j) →
      good t w → good t v)
    (hs : ∀ (t : Fin N) w, good t.val w →
      ((univ.filter (fun i : W => ¬ good (t.val+1) (Function.update w t i))).card : ℝ) ≤
        p * Fintype.card W) :
    ((univ.filter (fun w => ¬ good N w)).card : ℝ) ≤ N * p * Fintype.card (Fin N → W) := by
  have count {Y : Type} [Fintype Y] (q : Y → Prop) [DecidablePred q] :
      (∑ i, if q i then (0 : ℝ) else 1) = ((univ.filter (fun i => ¬ q i)).card : ℝ) := by
    calc
      _ = ∑ i ∈ univ.filter (fun i => ¬ q i), (1 : ℝ) := by
        rw [sum_filter]
        apply sum_congr rfl
        intro i _
        by_cases h : q i <;> simp [h]
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]
  let F (n : ℕ) (w : Fin N → W) : ℝ := if good n w then 0 else 1
  have step (n : ℕ) (hn : n < N) : (∑ w, F (n+1) w) ≤ ∑ w, (F n w + p) := by
    let j : Fin N := ⟨n, hn⟩
    apply resample_le j
    intro w
    by_cases hw : good n w
    · have h := hs j w hw
      have e : (∑ i, F (n+1) (Function.update w j i)) =
          ((univ.filter (fun i : W => ¬ good (n+1) (Function.update w j i))).card : ℝ) := by
        exact count (fun i => good (n+1) (Function.update w j i))
      rw [e, show F n w = 0 by simp [F, hw], zero_add, mul_comm]
      exact h
    · rw [show F n w = 1 by simp [F, hw]]
      apply le_trans (b := ∑ _i : W, (1+p))
      · apply sum_le_sum
        intro i _
        unfold F
        split <;> linarith only [hp]
      · rw [sum_const, card_univ, nsmul_eq_mul]
  have h (n : ℕ) (hn : n ≤ N) : (∑ w, F n w) ≤ n * p * Fintype.card (Fin N → W) := by
    induction n with
    | zero => simp [F, h0]
    | succ n ih =>
      apply (step n hn).trans
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, Nat.cast_succ]
      linarith only [ih (Nat.le_of_succ_le hn)]
  have he : (∑ w, F N w) = ((univ.filter (fun w => ¬ good N w)).card : ℝ) := by
    exact count (good N)
  exact he.symm.le.trans (h N le_rfl)

end LeanOptML.Chapter07

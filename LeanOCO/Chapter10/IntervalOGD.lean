module

public import LeanOCO.Chapter03.OGD
public import LeanOCO.Chapter03.LowerBound
public import LeanOCO.Chapter10.Mixture

/-!
# Adaptive regret of online gradient descent

Chapter 10, Exercise 2. To apply Theorem 3.1 on an interval, pad its
left side with zero losses and start at the actual first play on the
interval. The learning rate keeps its original time index. The entire
horizon is itself an interval, so Theorem 3.2 proves tightness.
-/

@[expose] public section

namespace LeanOCO.Chapter10

open Finset LeanOCO.Chapter02 LeanOCO.Chapter03

private theorem padded_sum (r s : ℕ) (hr : 1 ≤ r) (a : ℕ → ℝ) :
    ∑ t ∈ Ico r (s+1), a t =
      ∑ t ∈ range s, if r ≤ t+1 then a (t+1) else 0 := by
  have empty (n : ℕ) (hn : n ≤ r) : Ico r n = ∅ := by
    ext t
    simp
    omega
  induction s with
  | zero => rw [empty _ hr, sum_empty, range_zero, sum_empty]
  | succ s ih =>
    rw [sum_range_succ, ← ih]
    by_cases h : r ≤ s+1
    · rw [ite_eq_left h, sum_Ico_succ_top h]
    · rw [ite_eq_right h, add_zero, empty (s+1+1) (by omega), empty (s+1) (by omega)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {T : ℕ} {D G : ℝ} {x g : ℕ → E} {f : ℕ → E → ℝ}

/-- Exercise 2. The plays, gradients and losses here are indexed from one.
The step at round t is D / (G √t), irrespective of the interval's start. -/
theorem ogd_adaptive
    (run : IsOGDRun K T (ogdRate D G) (fun t => x (t+1)) (fun t => g (t+1)))
    (hK : Convex ℝ K) (hD : 0 < D) (hG : 0 < G)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D)
    (hg : ∀ t, 1 ≤ t → t ≤ T → ‖g t‖ ≤ G)
    (hsub : ∀ t, 1 ≤ t → t ≤ T → ∀ z ∈ K, f t (x t) + inner ℝ (g t) (z - x t) ≤ f t z) :
    AdaptiveLE K f x T (3 / 2 * G * D * Real.sqrt T) := by
  intro r s hr hrs hs u hu
  let y := fun t : ℕ => x (max r (t+1))
  let d := fun t : ℕ => if r ≤ t+1 then g (t+1) else 0
  let F := fun (t : ℕ) (z : E) => if r ≤ t+1 then f (t+1) z else 0
  have hm : x r ∈ K := by
    have h := run.mem (r-1) (by omega)
    simpa only [Nat.sub_add_cancel hr] using h
  have hrun : IsOGDRun K s (ogdRate D G) y d := by
    constructor
    · simpa only [y, zero_add, max_eq_left hr] using hm
    intro t ht
    by_cases h : r ≤ t+1
    · have h' : r ≤ t+1+1 := by omega
      simpa only [y, d, ite_eq_left h, max_eq_right h, max_eq_right h'] using
        run.step t (ht.trans_le hs)
    · have h' : t+1+1 ≤ r := by omega
      have hp : IsProjection K (x r) (x r) :=
        ⟨hm, fun z _ => by rw [sub_self, norm_zero]; exact norm_nonneg _⟩
      simpa only [y, d, ite_eq_right h, smul_zero, sub_zero, max_eq_left (le_of_not_ge h),
        max_eq_left h'] using hp
  have hd' (t : ℕ) (ht : t < s) : ‖d t‖ ≤ G := by
    by_cases h : r ≤ t+1
    · simpa only [d, ite_eq_left h] using hg (t+1) (by omega) (by omega)
    · simpa only [d, ite_eq_right h, norm_zero] using hG.le
  have hsub' (t : ℕ) (ht : t < s) (z : E) (hz : z ∈ K) :
      F t (y t) + inner ℝ (d t) (z - y t) ≤ F t z := by
    by_cases h : r ≤ t+1
    · simpa only [F, y, d, ite_eq_left h, max_eq_right h] using
        hsub (t+1) (by omega) (by omega) z hz
    · simp [F, d, h]
  rw [padded_sum r s hr]
  refine le_trans (le_of_eq ?_) ((hrun.regret_le hK hD hG hd hd' hsub' hu).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr hs)) (by positivity)))
  refine sum_congr rfl fun t _ => ?_
  by_cases h : r ≤ t+1
  · simp only [F, y, ite_eq_left h, max_eq_right h]
  · simp [F, h]

/-- The current sign together with just the signs revealed before this play.
As in Chapter 3, the most recent sign is at the head of the list. -/
def signRound : List Bool → ℕ → Bool × List Bool
  | [], _ => (false, [])
  | b :: s, t => if t = s.length + 1 then (b,s) else signRound s t

private theorem full_interval_signs (G : ℝ) (A : IntervalPlayer D) (u : ℝ) (s : List Bool) :
    ∑ t ∈ Ico 1 (s.length+1),
      (signCost G (signRound s t).1 (A (signRound s t).2) -
        signCost G (signRound s t).1 u) = playerLoss G A s - fixedLoss G s u := by
  induction s with
  | nil => simp [playerLoss, fixedLoss]
  | cons b s ih =>
    rw [List.length_cons, sum_Ico_succ_top (show 1 ≤ s.length+1 by omega)]
    have he : ∑ t ∈ Ico 1 (s.length+1),
        (signCost G (signRound (b :: s) t).1 (A (signRound (b :: s) t).2) -
          signCost G (signRound (b :: s) t).1 u) = playerLoss G A s - fixedLoss G s u := by
      refine Eq.trans ?_ ih
      apply sum_congr rfl
      intro t ht
      simp only [signRound, ite_eq_right (mem_Ico.mp ht).2.ne]
    have hb : signRound (b :: s) (s.length+1) = (b,s) := by simp [signRound]
    rw [he, hb]
    simp only [playerLoss, fixedLoss, walk, signCost]
    ring

/-- The order √T in Exercise 2 is necessary for every causal player, already
on a one-dimensional interval with linear losses of slopes ±G. -/
theorem adaptive_sign_lower_bound (hD : 0 ≤ D) (hG : 0 ≤ G) (hT : 1 ≤ T)
    (A : IntervalPlayer D) :
    ∃ s : List Bool, s.length = T ∧ ∀ B : ℝ,
      AdaptiveLE (Set.Icc (-(D/2)) (D/2)) (fun t => signCost G (signRound s t).1)
        (fun t => (A (signRound s t).2 : ℝ)) T B →
      D * G / 2 * (Real.sqrt T / Real.sqrt 3) ≤ B := by
  obtain ⟨s,hs,hl⟩ := worst_case_regret_lower_bound hD hG A T
  refine ⟨s,hs,fun B hB => hl.trans ?_⟩
  have hb := hB 1 s.length le_rfl (by omega) hs.le (bestEndpoint D s)
    (bestEndpoint_isMin hD hG s).1
  unfold intervalRegret
  rw [← full_interval_signs]
  exact hb

end LeanOCO.Chapter10

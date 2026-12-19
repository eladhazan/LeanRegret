module

public import LeanOCO.Chapter11.Strong
public import LeanOCO.Chapter11.SampleSize

/-!
# Generalization with a fixed-confidence weak learner

Section 11.2.4. Select the best of r independent calls on each adaptive
distribution. Each round contributes only its retained draw to the vote.
The number of repetitions depends on δ and T, while k remains fixed.
-/

@[expose] public section

namespace LeanOCO.Chapter11

open LeanOCO.Chapter09 Real
open scoped Classical

variable {X S : Type*} {m k T r : ℕ} {γ δ ε B : ℝ}

/-- Round the base-two logarithm up to a whole number of calls. -/
noncomputable def repeats (T : ℕ) (δ : ℝ) : ℕ :=
  ⌈log ((T : ℝ) / δ) / log 2⌉₊

theorem repeats_pos (hT : 0 < T) (hd : 0 < δ) (hd' : δ < 1) : 0 < repeats T δ := by
  have ht : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hp := log_pos ((one_lt_div hd).mpr (hd'.trans_le ht))
  have hh : (0 : ℝ) < repeats T δ :=
    lt_of_lt_of_le (div_pos hp (log_pos (by norm_num : (1 : ℝ) < 2))) (Nat.le_ceil _)
  exact_mod_cast hh

theorem repetition_bound (hT : 0 < T) (hd : 0 < δ) :
    (1 / 2 : ℝ) ^ repeats T δ ≤ δ / T := by
  have hn : log ((T : ℝ) / δ) / log 2 ≤ (repeats T δ : ℝ) := Nat.le_ceil _
  rw [div_le_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2)), ← log_pow] at hn
  have h := (log_le_log_iff (by positivity) (by positivity)).mp hn
  rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm δ]
  exact (div_le_iff₀ hd).mp h

variable [Fintype X]

/-- One δ is spent on achieving a strict majority on the sample and
one δ on generalizing from its Tk retained examples. -/
theorem amplified_generalization (p : Law X) (y : X → Bool) (A : Policy m S)
    (W : Learner X k) (r : ℕ) [NeZero r] (hreps : r = repeats T δ)
    (hT : 0 < T) (hr : A.Regret T B) (hb : B < T * γ)
    (hw : ∀ x : Fin m → X, WeakOn W x y γ (1/2))
    (hd : 0 < δ) (he : 0 ≤ ε) (hm : T*k < m)
    (hs : (↑(T*k) : ℝ) * log m + log (1/δ) ≤ ε * (m-T*k : ℕ)) :
    sampleFailure p y A W (fun x => bestLaw W x y r) T ε ≤ 2 * δ := by
  have h : ∀ x : Fin m → X, WeakUnder W x y (bestLaw W x y r) γ (δ / T) := by
    intro x q
    refine (bestLaw_failure W x y r (hw x) q).trans ?_
    rw [hreps]
    exact repetition_bound hT hd
  refine (sample_generalization p y A W (fun x => bestLaw W x y r) hr hb h hd he hm hs).trans_eq ?_
  rw [mul_div_cancel₀ _ (by positivity : (T : ℝ) ≠ 0), two_mul]

/-- An explicit constant for the population error of the randomized
exponential-weights booster, including the small-sample regime. -/
theorem eg_amplified [NeZero m] (p : Law X) (y : X → Bool) (W : Learner X k)
    (r : ℕ) [NeZero r] (hreps : r = repeats (rounds m γ) δ)
    (hm : 2 ≤ m) (hk : 1 ≤ k) (hg : 0 < γ) (hg' : γ ≤ 1/2)
    (hd : 0 < δ) (hd' : δ < 1) (hw : ∀ x : Fin m → X, WeakOn W x y γ (1/2)) :
    sampleFailure p y (fixed m γ) W (fun x => bestLaw W x y r) (rounds m γ)
      (16 * k * log (m/δ)^2 / (γ^2 * m)) ≤ 2 * δ := by
  obtain ⟨hT, hb, ht⟩ := rounds_spec hm hg hg'
  rcases compression_rate_or_trivial hm hk hg hg' hd hd'.le ht with he | ⟨hs, hsize⟩
  · unfold sampleFailure
    have hz : ∀ h : X → Bool, ¬ 16 * k * log (m/δ)^2 / (γ^2 * m) <
        p.prob (fun z => h z ≠ y z) := fun h => not_lt.mpr ((p.prob_le_one _).trans he)
    simp only [ind, ite_eq_right (hz _), Policy.sampleTree_const, Law.avg_const]
    positivity
  · refine amplified_generalization p y (fixed m γ) W r hreps hT (fixed_regret hg) ?_ hw
      hd (by positivity) hs hsize
    have hp : (0 : ℝ) < rounds m γ * γ := by positivity
    linarith only [hb,hp]

/-- Exercise 4. The sample threshold works for every larger m. The number
of examples in the weak call is chosen at confidence one half. -/
theorem exercise4 [NeZero m] (p : Law X) (y : X → Bool) (W : Learner X k)
    (hm : 2 ≤ m) (hk : 1 ≤ k) (hg : 0 < γ) (hg' : γ ≤ 1/2)
    (hd : 0 < δ) (hd' : δ < 1) (he : 0 < ε) (he' : ε ≤ 1)
    (hw : ∀ x : Fin m → X, WeakOn W x y γ (1/2))
    (hs : 16 * (16 * k / (γ^2 * ε)) * log ((16 * k / (γ^2 * ε)) / δ)^2 ≤ (m : ℝ)) :
    ∃ (r : ℕ) (hr : NeZero r), r = repeats (rounds m γ) δ ∧
      sampleFailure p y (fixed m γ) W (fun x => @bestLaw X m k W x y r hr) (rounds m γ) ε ≤ 2 * δ := by
  let r := repeats (rounds m γ) δ
  let : NeZero r := ⟨(repeats_pos (rounds_spec hm hg hg').1 hd hd').ne'⟩
  refine ⟨r, inferInstance, rfl, le_trans ?_ (eg_amplified p y W r rfl hm hk hg hg' hd hd' hw)⟩
  have h := sufficient_sample_size hm hk hg hg' hd hd'.le he he' hs
  unfold sampleFailure
  apply Law.avg_mono
  intro x
  apply Policy.sampleTree_mono
  intro qs
  unfold ind
  split_ifs <;> linarith

end LeanOCO.Chapter11

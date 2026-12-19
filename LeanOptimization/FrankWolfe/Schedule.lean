module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Clipped Frank–Wolfe steps

The two books use the same open-loop schedule with different choices of
`H`. These finite-horizon estimates require no control of the initial gap.
For the unit schedule we also keep the observed cost of every step.
-/

@[expose] public section

namespace LeanOptimization.FrankWolfe

open Finset

variable {H c a b : ℝ} {h e : ℕ → ℝ} {T : ℕ}

/-- Step from iterate `t` to `t + 1`. -/
noncomputable def weight (H : ℝ) (t : ℕ) : ℝ :=
  min 1 (2 * H / ((t : ℝ) + 1))

theorem weight_mem (hH : 0 ≤ H) (t : ℕ) : weight H t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩

theorem weight_pos (hH : 0 < H) (t : ℕ) : 0 < weight H t :=
  lt_min zero_lt_one (by positivity)

theorem weight_eq_one {t : ℕ} (ht : (t : ℝ) + 1 ≤ 2 * H) : weight H t = 1 :=
  min_eq_left ((one_le_div (by positivity : 0 < (t : ℝ) + 1)).mpr ht)

theorem weight_of_le {t : ℕ} (ht : 2 * H ≤ (t : ℝ) + 1) :
    weight H t = 2 * H / ((t : ℝ) + 1) :=
  min_eq_right ((div_le_one (by positivity : 0 < (t : ℝ) + 1)).mpr ht)

/-- The open-loop coefficient suffices even on the clipped prefix.
Here `A` may be any upper bound on `(2H)² c / (2H - 1)`. -/
theorem rate_of_coefficient {A : ℝ} (hH : 1 / 2 < H) (hc : 0 ≤ c)
    (hA : (2 * H) ^ 2 * c ≤ (2 * H - 1) * A)
    (hr : ∀ t < T, h (t + 1) ≤ (1 - weight H t) * h t + c * weight H t ^ 2)
    (hT : 0 < T) :
    h T ≤ A / ((T : ℝ) + 1) := by
  have hp : 0 < 2 * H - 1 := by linarith only [hH]
  have ha : 0 ≤ A := nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ (2 * H)^2 * c).trans hA) hp
  induction T with
  | zero => omega
  | succ t ih =>
    have hs := hr t (Nat.lt_succ_self t)
    rw [Nat.cast_succ]
    rcases le_total ((t : ℝ) + 1) (2 * H) with ht | ht
    · rw [weight_eq_one ht, sub_self, zero_mul, one_pow, mul_one, zero_add] at hs
      refine hs.trans ((le_div_iff₀ (by positivity)).mpr ?_)
      apply le_of_mul_le_mul_left _ hp
      linarith only [hA, hc, mul_le_mul_of_nonneg_right ht (mul_nonneg hp.le hc)]
    · have ht0 : 0 < t := Nat.pos_of_ne_zero fun he => by
        rw [he, Nat.cast_zero] at ht
        linarith only [ht, hH]
      have prev := ih (fun j hj => hr j (Nat.lt_succ_of_lt hj)) ht0
      have hstep := (weight_mem (by linarith only [hH] : 0 ≤ H) t).2
      refine hs.trans ((add_le_add (mul_le_mul_of_nonneg_left prev (sub_nonneg.mpr hstep))
        le_rfl).trans ?_)
      rw [weight_of_le ht]
      calc
        _ ≤ (1 - 2 * H / ((t : ℝ) + 1)) * (A / ((t : ℝ) + 1)) +
            (2 * H - 1) * A / ((t : ℝ) + 1) ^ 2 := by
          rw [div_pow, ← mul_div_assoc c, mul_comm c]
          exact add_le_add le_rfl (div_le_div_of_nonneg_right hA (by positivity))
        _ ≤ _ := by
          field_simp
          linarith only [ha]

/-- Sharper than the coefficient `4Hc` for `H > 1`, and valid down to
`H > 1/2`. The first step forgets the starting point. -/
theorem clipped_rate_sharp (hH : 1 / 2 < H) (hc : 0 ≤ c)
    (hr : ∀ t < T, h (t + 1) ≤ (1 - weight H t) * h t + c * weight H t ^ 2)
    (hT : 0 < T) :
    h T ≤ (2 * H) ^ 2 * c / (2 * H - 1) / ((T : ℝ) + 1) := by
  have hp : 0 < 2 * H - 1 := by linarith only [hH]
  exact rate_of_coefficient hH hc (by rw [mul_div_cancel₀ _ hp.ne']) hr hT

/-- The textbook coefficient for the entire family of schedules. -/
theorem clipped_rate (hH : 1 ≤ H) (hc : 0 ≤ c)
    (hr : ∀ t < T, h (t + 1) ≤ (1 - weight H t) * h t + c * weight H t ^ 2)
    (hT : 0 < T) : h T ≤ 4 * H * c / ((T : ℝ) + 1) := by
  refine rate_of_coefficient (by linarith only [hH]) hc ?_ hr hT
  linarith only [mul_nonneg (mul_nonneg (zero_le_one.trans hH) hc) (sub_nonneg.mpr hH)]

/-- The persistent error `b` enters once, with no amplification by `H`.
An error proportional to the step is paid as additional curvature. -/
theorem error_rate (hH : 1 / 2 < H) (hc : 0 ≤ c + a)
    (hr : ∀ t < T, h (t + 1) ≤ (1 - weight H t) * h t +
      c * weight H t ^ 2 + weight H t * e t)
    (he : ∀ t < T, e t ≤ a * weight H t + b) (hT : 0 < T) :
    h T ≤ b + (2 * H) ^ 2 * (c + a) / (2 * H - 1) / ((T : ℝ) + 1) := by
  rw [add_comm b, ← sub_le_iff_le_add]
  refine clipped_rate_sharp (h := fun t => h t - b) hH hc ?_ hT
  intro t ht
  have hw := (weight_mem (by linarith only [hH] : 0 ≤ H) t).1
  linarith only [hr t ht, mul_le_mul_of_nonneg_left (he t ht) hw]

/-- Unit schedule. The first two updates are full steps. Beyond them the
weights on observed costs are exactly proportional to `t` (starting at zero). -/
theorem unit_certificate
    (hr : ∀ t < T, h (t + 1) ≤ (1 - weight 1 t) * h t + weight 1 t * e t) :
    (T : ℝ) * (T - 1 : ℝ) * h T ≤ ∑ t ∈ range T, 2 * (t : ℝ) * e t := by
  let p (i : ℕ) : ℝ := (i : ℝ) * (i - 1 : ℝ) * h i
  have hi : ∀ t < T, p (t+1) - p t ≤ 2 * (t : ℝ) * e t := by
    intro t ht
    dsimp only [p]
    rw [Nat.cast_succ]
    rcases Nat.eq_zero_or_pos t with rfl | ht'
    · norm_num
    · have hone : 1 ≤ (t : ℝ) := by exact_mod_cast ht'
      have step := hr t ht
      rw [weight_of_le (by linarith only [hone] : 2 * 1 ≤ (t : ℝ) + 1)] at step
      field_simp at step
      linarith only [mul_le_mul_of_nonneg_left step (Nat.cast_nonneg t : 0 ≤ (t : ℝ))]
  have hs := sum_le_sum (s := range T) fun t ht => hi t (mem_range.mp ht)
  rw [sum_range_sub] at hs
  simpa [p] using hs

end LeanOptimization.FrankWolfe

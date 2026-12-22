module

public import LeanOptimization.OnlineControl.Nonlinear

/-!
# Prediction from an arbitrary linear approximation (Chapter 13)

The observer is run twice, from the same state, on different histories.
A telescoping sum bounds its response using the squared approximation error.
No grid, pointwise approximation schedule, or choice of initial state is required.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.PredictionTransfer

open Finset Nonlinear

/-- Squaring a convex combination and retaining the endpoint term avoids
a factor of the horizon when a perturbation is propagated forward. -/
theorem energy {ρ G : ℝ} (hρ : 0 ≤ ρ) (hlt : ρ < 1)
    (v d : ℕ → ℝ) (start : v 0 = 0) (hv : ∀ t, 0 ≤ v t)
    (step : ∀ t, v (t+1) ≤ ρ * v t + (1 - ρ) * G * d t) (T : ℕ) :
    (∑ t ∈ range T, v t ^ 2) ≤ G ^ 2 * ∑ t ∈ range T, d t ^ 2 := by
  have aux : v T ^ 2 + (1 - ρ) * (∑ t ∈ range T, v t ^ 2) ≤
      (1 - ρ) * (G ^ 2 * ∑ t ∈ range T, d t ^ 2) := by
    induction T with
    | zero => simp [start]
    | succ t ih =>
      have sq : v (t+1) ^ 2 ≤ ρ * v t ^ 2 + (1 - ρ) * G ^ 2 * d t ^ 2 := by
        refine (pow_le_pow_left₀ (hv _) (step t) 2).trans ?_
        linarith only [mul_nonneg (mul_nonneg hρ (sub_nonneg.mpr hlt.le))
          (sq_nonneg (v t - G * d t))]
      rw [sum_range_succ, sum_range_succ]
      linarith only [ih, sq]
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr hlt)).mp
  exact (le_add_of_nonneg_left (sq_nonneg (v T))).trans aux

variable {S Y Z : Type*} [AddCommGroup S] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
variable {A : S →+ S} {C : S →+ Y} {L : Y →+ S} {D : S →+ Z}
variable {ρ b c G R : ℝ}

/-- The same observer, fed any two histories. In diagonal coordinates the
condition on G is the product of the input and output bounds divided by the gap. -/
theorem history_gain (stable : ∀ v, ‖D (A v - L (C v))‖ ≤ ρ * ‖D v‖)
    (output : ∀ v, ‖C v‖ ≤ c * ‖D v‖) (inject : ∀ d, ‖D (L d)‖ ≤ b * ‖d‖)
    (hρ : 0 ≤ ρ) (hlt : ρ < 1) (hc : 0 ≤ c) (gain : c * b ≤ (1 - ρ) * G)
    (u : ℕ → S) (a : S) (y w : ℕ → Y) (T : ℕ) :
    (∑ t ∈ range T, ‖C (observer A C L u a y t) - C (observer A C L u a w t)‖ ^ 2) ≤
      G ^ 2 * ∑ t ∈ range T, ‖y t - w t‖ ^ 2 := by
  let e := fun t => observer A C L u a y t - observer A C L u a w t
  have next (t : ℕ) : e (t+1) = (A (e t) - L (C (e t))) + L (y t - w t) := by
    simp only [e, observer, map_sub]
    abel
  have step (t : ℕ) :
      c * ‖D (e (t+1))‖ ≤ ρ * (c * ‖D (e t)‖) + (1 - ρ) * G * ‖y t - w t‖ := by
    rw [next, map_add]
    have bound := (norm_add_le _ _).trans (add_le_add (stable (e t)) (inject (y t - w t)))
    refine (mul_le_mul_of_nonneg_left bound hc).trans ?_
    linarith only [mul_le_mul_of_nonneg_right gain (norm_nonneg (y t - w t))]
  refine le_trans ?_ (energy (G := G) hρ hlt (fun t => c * ‖D (e t)‖)
    (fun t => ‖y t - w t‖) (by simp [e, observer])
    (fun _ => mul_nonneg hc (norm_nonneg _)) step T)
  apply sum_le_sum
  intro t _
  rw [← map_sub]
  exact pow_le_pow_left₀ (norm_nonneg _) (output (e t)) 2

private theorem three_terms (p q r s : Y) :
    ‖p - s‖ ^ 2 ≤ 4 * ‖p - q‖ ^ 2 + 4 * ‖s - r‖ ^ 2 + 2 * ‖q - r‖ ^ 2 := by
  have h := (dist_triangle p q s).trans (add_le_add le_rfl (dist_triangle q r s))
  simp only [dist_eq_norm] at h
  rw [norm_sub_rev r s] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  linarith only [sq_nonneg (‖p - q‖ - ‖s - r‖),
    sq_nonneg (‖p - q‖ + ‖s - r‖ - ‖q - r‖)]

/-- The improper learning guarantee for any linear trajectory. The regret
hypothesis compares predictions on the actual observed history. The last
term bounds the observer's loss on its own model, including time zero. -/
theorem prediction_transfer {x u : ℕ → S} (dyn : ∀ t, x (t+1) = A (x t) + u t)
    (stable : ∀ v, ‖D (A v - L (C v))‖ ≤ ρ * ‖D v‖)
    (output : ∀ v, ‖C v‖ ≤ c * ‖D v‖) (inject : ∀ d, ‖D (L d)‖ ≤ b * ‖d‖)
    (hρ : 0 ≤ ρ) (hlt : ρ < 1) (hc : 0 ≤ c) (one : 1 ≤ G)
    (gain : c * b ≤ (1 - ρ) * G)
    (a : S) (y pred : ℕ → Y) (T : ℕ)
    (regret : (∑ t ∈ range T, ‖y t - pred t‖ ^ 2) ≤ R +
      ∑ t ∈ range T, ‖y t - C (observer A C L u a y t)‖ ^ 2) :
    (∑ t ∈ range T, ‖y t - pred t‖ ^ 2) ≤
      R + 8 * G ^ 2 * (∑ t ∈ range T, ‖y t - C (x t)‖ ^ 2) +
        2 * ((c * ‖D (x 0 - a)‖) ^ 2 / (1 - ρ ^ 2)) := by
  let w := fun t => C (x t)
  let z := observer A C L u a y
  let z' := observer A C L u a w
  have hist : (∑ t ∈ range T, ‖C (z t) - C (z' t)‖ ^ 2) ≤
      G ^ 2 * ∑ t ∈ range T, ‖y t - w t‖ ^ 2 :=
    history_gain stable output inject hρ hlt hc gain u a y w T
  have burn : (∑ t ∈ range T, ‖w t - C (z' t)‖ ^ 2) ≤
      (c * ‖D (x 0 - a)‖) ^ 2 / (1 - ρ ^ 2) := by
    refine le_trans ?_ (geometric_transient hρ hlt (c * ‖D (x 0 - a)‖) T)
    apply sum_le_sum
    intro t _
    dsimp only [w]
    rw [← map_sub]
    apply pow_le_pow_left₀ (norm_nonneg _)
    refine ((output _).trans (mul_le_mul_of_nonneg_left
      (observer_decay dyn stable hρ a t) hc)).trans (le_of_eq ?_)
    ring
  have total := sum_le_sum (s := range T) fun t _ =>
    three_terms (y t) (w t) (C (z' t)) (C (z t))
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at total
  have scale : (∑ t ∈ range T, ‖y t - w t‖ ^ 2) ≤ G ^ 2 * ∑ t ∈ range T, ‖y t - w t‖ ^ 2 :=
    le_mul_of_one_le_left (sum_nonneg fun _ _ => sq_nonneg _) (by linarith only [one, sq_nonneg (G - 1)])
  refine (regret.trans (add_le_add le_rfl total)).trans ?_
  change R + (4 * (∑ t ∈ range T, ‖y t - w t‖ ^ 2) +
    4 * (∑ t ∈ range T, ‖C (z t) - C (z' t)‖ ^ 2) +
    2 * (∑ t ∈ range T, ‖w t - C (z' t)‖ ^ 2)) ≤
      R + 8 * G ^ 2 * (∑ t ∈ range T, ‖y t - w t‖ ^ 2) +
      2 * ((c * ‖D (x 0 - a)‖) ^ 2 / (1 - ρ ^ 2))
  linarith only [hist, burn, scale]

end LeanOptimization.OnlineControl.PredictionTransfer

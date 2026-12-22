module

public import LeanOptimization.FirstOrder.Fixed

/-!
# Online control via fixed-parameter replay

Hazan and Singh, *Introduction to Online Control*, Chapters 7 and 15.
This is the deterministic comparison common to the two chapters.

Fix the signals and costs on one realized history. The state below is the
response *relative to a baseline*. At round t, the controller uses x t and
incurs c t (x t) (response F b x t). Only the next state sees b t (x t).
For a linear policy on features z t, take b t m = B t (m (z t)).
The feature must be invariant under replay. Establishing this from each
observation protocol is a separate step.

The state transition is additive. No one-step contraction is required.
Only the projected gradient result needs an inner product on parameters.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl

open Finset

variable {S E : Type*} [NormedAddCommGroup S]
variable {T : ℕ} {F : ℕ → S →+ S} {b : ℕ → E → S} {x : ℕ → E}
variable {γ B L δ : ℝ}

/-- Uniform zero-start gain on every prefix through T. The defect of a path
is its additive input. For horizon-independent bounds use the same γ for all T. -/
def HasGain (F : ℕ → S →+ S) (T : ℕ) (γ : ℝ) : Prop :=
  ∀ n ≤ T, ∀ ε : ℝ, 0 ≤ ε → ∀ y : ℕ → S, y 0 = 0 →
    (∀ t < n, ‖y (t+1) - F t (y t)‖ ≤ ε) → ‖y n‖ ≤ γ * ε

/-- A sufficient condition for gain γ, for example γ = 1 / (1 - ρ)
when each step contracts by ρ < 1. The tracking theorems below only use HasGain. -/
theorem gain_of_contraction {ρ : ℝ} (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ)
    (budget : ρ * γ + 1 ≤ γ)
    (contract : ∀ t < T, ∀ s, ‖F t s‖ ≤ ρ * ‖s‖) : HasGain F T γ := by
  intro n hn ε hε y hy hstep
  induction n with
  | zero =>
    rw [hy, norm_zero]
    exact mul_nonneg hγ hε
  | succ n ih =>
    have ht : n < T := hn
    have prev := ih ht.le (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    calc
      ‖y (n+1)‖ ≤ ‖y (n+1) - F n (y n)‖ + ‖F n (y n)‖ := by
        simpa only [sub_add_cancel] using norm_add_le (y (n+1) - F n (y n)) (F n (y n))
      _ ≤ ε + ρ * (γ * ε) :=
        add_le_add (hstep n (Nat.lt_succ_self n))
          ((contract n ht (y n)).trans (mul_le_mul_of_nonneg_left prev hρ))
      _ = (ρ * γ + 1) * ε := by ring
      _ ≤ γ * ε := mul_le_mul_of_nonneg_right budget hε

/-- The zero-start response to a sequence of parameters. -/
def response (F : ℕ → S →+ S) (b : ℕ → E → S) (x : ℕ → E) : ℕ → S
  | 0 => 0
  | t+1 => F t (response F b x t) + b t (x t)

/-- State at time t had the same parameter been used since the start. -/
def replay (F : ℕ → S →+ S) (b : ℕ → E → S) (m : E) : ℕ → S :=
  response F b (fun _ => m)

/-- The observed signal with all control inputs removed. It can be
computed from the measured output and the known forced response. Neither
the latent state nor the observation noise is needed in the correction. -/
theorem remove_inputs {Y : Type*} [AddCommGroup Y] (C : ℕ → S →+ Y)
    (noise : ℕ → Y) (actual baseline : ℕ → S) (w : ℕ → S)
    (init : actual 0 = baseline 0)
    (ha : ∀ t < T, actual (t+1) = F t (actual t) + b t (x t) + w t)
    (hz : ∀ t < T, baseline (t+1) = F t (baseline t) + w t)
    {n : ℕ} (hn : n ≤ T) :
    (C n (actual n) + noise n) - C n (response F b x n) = C n (baseline n) + noise n := by
  have split : actual n = baseline n + response F b x n := by
    induction n with
    | zero => simp only [response, add_zero, init]
    | succ t ih =>
      have ht : t < T := hn
      rw [ha t ht, hz t ht, ih ht.le, map_add, response]
      abel
  rw [split, map_add]
  abel

/-- Full observations recover the disturbance only after the next state
arrives. The index on the left is the last completed transition. -/
theorem recover_disturbance (actual : ℕ → S) (w : ℕ → S)
    (ha : ∀ t < T, actual (t+1) = F t (actual t) + b t (x t) + w t)
    {t : ℕ} (ht : t < T) :
    actual (t+1) - (F t (actual t) + b t (x t)) = w t := by
  rw [ha t ht]
  abel

variable [NormedAddCommGroup E]

/-- First use of stability. Two fixed parameters give nearby responses. -/
theorem replay_le (gain : HasGain F T γ) (hB : 0 ≤ B)
    (hb : ∀ t < T, ∀ a d, ‖b t a - b t d‖ ≤ B * ‖a - d‖)
    (a d : E) {n : ℕ} (hn : n ≤ T) :
    ‖replay F b a n - replay F b d n‖ ≤ γ * (B * ‖a - d‖) := by
  refine gain n hn (B * ‖a - d‖) (mul_nonneg hB (norm_nonneg (a - d)))
    (fun t => replay F b a t - replay F b d t) (sub_self (0 : S)) ?_
  intro t ht
  have eq :
      replay F b a (t+1) - replay F b d (t+1) -
        F t (replay F b a t - replay F b d t) = b t a - b t d := by
    simp only [replay, response, map_sub]
    abel
  simp only [eq]
  exact hb t (lt_of_lt_of_le ht hn) a d

/-- Second use of stability. The current input cancels. All that remains
is the difference between two runs with adjacent frozen parameters. -/
theorem tracking_le (gain : HasGain F T γ) (hγ : 0 ≤ γ) (hB : 0 ≤ B)
    (hb : ∀ t < T, ∀ a d, ‖b t a - b t d‖ ≤ B * ‖a - d‖)
    (hδ : 0 ≤ δ) (move : ∀ t, t+1 < T → ‖x (t+1) - x t‖ ≤ δ)
    {n : ℕ} (hn : n < T) :
    ‖response F b x n - replay F b (x n) n‖ ≤ γ * (γ * (B * δ)) := by
  refine gain n hn.le (γ * (B * δ)) (by positivity)
    (fun t => response F b x t - replay F b (x t) t) (sub_self (0 : S)) ?_
  intro t ht
  have hstep : t+1 < T := lt_of_le_of_lt (Nat.succ_le_of_lt ht) hn
  have eq :
      response F b x (t+1) - replay F b (x (t+1)) (t+1) -
        F t (response F b x t - replay F b (x t) t) =
      replay F b (x t) (t+1) - replay F b (x (t+1)) (t+1) := by
    simp only [replay, response, map_sub]
    abel
  simp only [eq]
  refine (replay_le gain hB hb (x t) (x (t+1)) hstep.le).trans ?_
  rw [norm_sub_rev (x t)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (move t hstep) hB) hγ

variable {c : ℕ → E → S → ℝ} {u : E}

/-- Cost of replaying m from the start on the same signals and costs. -/
noncomputable def loss (F : ℕ → S →+ S) (b : ℕ → E → S)
    (c : ℕ → E → S → ℝ) (t : ℕ) (m : E) : ℝ :=
  c t m (replay F b m t)

/-- Transfer any regret bound on the replay losses to actual costs.
The state Lipschitz estimate is used only on the two states being compared. -/
theorem control_regret (gain : HasGain F T γ) (hγ : 0 ≤ γ) (hB : 0 ≤ B)
    (hb : ∀ t < T, ∀ a d, ‖b t a - b t d‖ ≤ B * ‖a - d‖)
    (hL : 0 ≤ L)
    (hc : ∀ t < T, c t (x t) (response F b x t) - loss F b c t (x t) ≤
      L * ‖response F b x t - replay F b (x t) t‖)
    (hδ : 0 ≤ δ) (move : ∀ t, t+1 < T → ‖x (t+1) - x t‖ ≤ δ)
    {R : ℝ} (reg : (∑ t ∈ range T, (loss F b c t (x t) - loss F b c t u)) ≤ R) :
    (∑ t ∈ range T, (c t (x t) (response F b x t) - loss F b c t u)) ≤
      R + T * (L * γ ^ 2 * B * δ) := by
  calc
    _ ≤ ∑ t ∈ range T, ((loss F b c t (x t) - loss F b c t u) +
          L * γ ^ 2 * B * δ) := by
      apply sum_le_sum
      intro t ht
      have h := mem_range.mp ht
      have e := tracking_le gain hγ hB hb hδ move h
      have gap := (hc t h).trans (mul_le_mul_of_nonneg_left e hL)
      rw [show L * (γ * (γ * (B * δ))) = L * γ ^ 2 * B * δ by ring] at gap
      linarith only [gap]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      exact add_le_add reg le_rfl

variable [InnerProductSpace ℝ E] {K : Set E} {η G : ℝ} {g : ℕ → E}

export LeanOptimization.IsProjectedRun (projected_move fixed_regret)

/-- The shared online control bound before tuning. For bounded initial
distance and gains, a step proportional to 1 / √T gives square-root regret. -/
theorem projected_control_regret (gain : HasGain F T γ) (hγ : 0 ≤ γ) (hB : 0 ≤ B)
    (hb : ∀ t < T, ∀ a d, ‖b t a - b t d‖ ≤ B * ‖a - d‖)
    (hL : 0 ≤ L)
    (hc : ∀ t < T, c t (x t) (response F b x t) - loss F b c t (x t) ≤
      L * ‖response F b x t - replay F b (x t) t‖)
    (run : IsProjectedRun K T (fun _ => η) x g)
    (hK : Convex ℝ K) (hη : 0 < η) (hu : u ∈ K)
    (hG : 0 ≤ G) (hg : ∀ t < T, ‖g t‖ ≤ G)
    (hs : ∀ t < T, loss F b c t (x t) + inner ℝ (g t) (u - x t) ≤ loss F b c t u) :
    (∑ t ∈ range T, (c t (x t) (response F b x t) - loss F b c t u)) ≤
      ‖x 0 - u‖ ^ 2 / (2 * η) + T * (η / 2 * G ^ 2) +
        T * (L * γ ^ 2 * B * (η * G)) :=
  control_regret gain hγ hB hb hL hc (mul_nonneg hη.le hG)
    (fun _ ht => projected_move run hK hη hg (Nat.lt_trans (Nat.lt_succ_self _) ht))
    (fixed_regret (f := loss F b c) run hK hη hu hg hs)

end LeanOptimization.OnlineControl
